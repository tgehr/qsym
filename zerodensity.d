module qsym.zerodensity;

import qsym.binding : Bindings, BoundOp, BoundTerm;
import qsym.collected : Collected, checkedCollected, collected, outcomeType;
import qsym.cylinder : cylinderFinite;
import qsym.functional : FunctionResult;
import qsym.gaussianreport : square;
import qsym.ir : Arena, Builtin, Number, Op, Rational, Sort;
import qsym.product : productCollected;
import qsym.types : TypeId;

@safe:

// The finite law of a draw, or of a sum over natural indices.
private auto finitePart(Arena a, Bindings b, uint id, bool marks) {
    import qsym.indexprogram : finiteSum;
    import qsym.partitionreport : FiniteDraw, finiteDraw;
    auto sum = b.node(b.at(id)).op == BoundOp.distributionSum;
    if (!(sum ? b.integrateDiscrete() : b.integrateContinuous())) return FiniteDraw.init;
    return sum ? finiteSum(a,b,id,marks) : finiteDraw(a,b,id,marks);
}

/// Collect a finite remainder when continuous summands integrate to zero
/// against every total score, or have finitely many points as their image. The
/// input presentation must remain intact. A partial score could still fail at
/// a point of zero density.
package Collected zeroDensityCollected(Arena a, FunctionResult result, bool checked, bool normalize, out BoundTerm kept) {
    auto b = result.bindings;
    if (outcomeType(result,checked) == TypeId.init || !b.integrateContinuous() && !b.integrateDiscrete())
        return Collected.init;

    // Account separately for scalar arguments inside a null row. The
    // finite remainder still has the ordinary finite collector's limit.
    uint budget = 2048;

    // Bound variables are real integration parameters or integer indices.
    // Never assume that a payload or a checked marker is defined merely
    // because it will be multiplied by zero.
    bool value(uint id) {
        if (!budget) return false;
        --budget;
        auto n = b.node(b.at(id));
        switch (n.op) {
            case BoundOp.unit, BoundOp.vectorNil, BoundOp.variable: return true;
            case BoundOp.pair, BoundOp.vectorCons: return value(n.a) && value(n.b);
            case BoundOp.primitive:
                // No reciprocal or variable exponent may slip through a
                // zero-weight path. Polynomials and exponentials are total.
                auto op = a.view(a.at(n.data));
                if (op.op == Op.lt || op.op == Op.le || op.op == Op.and_)
                    return value(n.a) && value(n.b);
                if (op.op == Op.builtin) {
                    if (op.value == Builtin.castQR || op.value == Builtin.castZQ ||
                        op.value == Builtin.castNZ) return value(n.a);
                    if (op.value == Builtin.mulQ || op.value == Builtin.mulZ || op.value == Builtin.addZ)
                        return value(n.a) && value(n.b);
                }
                if (op.sort != Sort.real_) return false;
                if (op.op == Op.builtin && op.value == Builtin.expR) return value(n.a);
                if (op.op == Op.pow) return op.value >= 0 && value(n.a);
                return (op.op == Op.add || op.op == Op.mul) && value(n.a) && value(n.b);
            case BoundOp.scalar:
                auto t = a.at(n.data);
                Number q;
                return a.view(t).op == Op.boolLit ||
                    a.sort(t) != Sort.complex && b.literalNumber(t,q) && q.words <= 512;
            default: return false;
        }
    }

    // A defined nonnegative factor need not be constant. The independent
    // monomial check also covers denominators containing roots and pi.
    bool weight(uint id, ref bool zero) {
        if (!budget) return false;
        --budget;
        auto n = b.node(b.at(id));
        if (n.op == BoundOp.scalar) {
            Number q;
            if (b.literalNumber(a.at(n.data),q)) {
                if (q.words > 512 || q.re < Rational(0)) return false;
                zero |= q.zero;
                return true;
            }
            Rational r;
            int k;
            return square(a,n.data,r,k,budget);
        }
        if (n.op != BoundOp.primitive) return false;
        auto op = a.view(a.at(n.data));
        if (op.sort != Sort.real_) return false;
        if (op.op == Op.mul) return weight(n.a,zero) && weight(n.b,zero);
        if (op.op == Op.add) {
            bool left, right;
            if (!weight(n.a,left) || !weight(n.b,right)) return false;
            zero |= left && right;
            return true;
        }
        return (op.op == Op.builtin && op.value == Builtin.expR ||
            op.op == Op.pow && op.value >= 0 && op.value % 2 == 0) && value(n.a);
    }

    // A scalar equality to zero is encoded as ¬nonzero(x + c).
    // It must constrain this integral's own variable, not an outer one.
    bool singleton(uint id, uint depth = 0) {
        auto n = b.node(b.at(id));
        if (n.op != BoundOp.primitive || a.view(a.at(n.data)).op != Op.not_) return false;
        n = b.node(b.at(n.a));
        if (n.op != BoundOp.primitive || a.view(a.at(n.data)).op != Op.nonzero) return false;
        n = b.node(b.at(n.a));
        if (n.op == BoundOp.primitive && a.view(a.at(n.data)).op == Op.add) {
            if (b.depends(b.at(n.b),depth) || !value(n.b)) return false;
            n = b.node(b.at(n.a));
        }
        return n.op == BoundOp.variable && n.data == depth;
    }

    // A row may carry a total weight even on the exceptional point.
    // Never discard a partial weight, including under an outer zero.
    uint pointRow(uint id) {
        auto point = b.node(b.at(id));
        while (point.op == BoundOp.distributionScale) {
            bool ignored;
            if (!weight(point.a,ignored)) return uint.max;
            point = b.node(b.at(point.b));
        }
        if (point.op != BoundOp.conditional || !singleton(point.a,1) ||
            b.node(b.at(point.c)).op != BoundOp.distributionZero) return uint.max;
        return point.b;
    }

    // Restrict the index to a finite integer interval before using the
    // nullity of its image. The index need not map injectively to points.
    uint gridRow(uint fn) {
        auto lambda = b.node(b.at(fn));
        if (lambda.op != BoundOp.lambda) return uint.max;
        auto row = b.node(b.at(lambda.a));
        if (row.op != BoundOp.conditional || b.node(b.at(row.c)).op != BoundOp.distributionZero)
            return uint.max;
        auto guards = b.node(b.at(row.a));
        if (guards.op != BoundOp.primitive || a.view(a.at(guards.data)).op != Op.and_) return uint.max;
        bool limit(uint id, bool lower) {
            auto cmp = b.node(b.at(id));
            if (cmp.op != BoundOp.primitive) return false;
            auto op = a.view(a.at(cmp.data));
            if (op.op != Op.builtin || op.value != Builtin.leZ) return false;
            auto index = b.node(b.at(lower ? cmp.b : cmp.a));
            auto edge = lower ? cmp.a : cmp.b;
            return index.op == BoundOp.variable && !index.data &&
                b.node(b.at(edge)).op == BoundOp.scalar && value(edge);
        }
        if (!limit(guards.a,true) || !limit(guards.b,false)) return uint.max;
        return pointRow(row.b);
    }

    // A comparison x ≤ y supplies a nonnegative weight y-x in its
    // positive arm. Preserve the comparisons only across operations in
    // the same binder context. Both arguments were checked by value().
    bool gap(uint test, uint id) {
        if (test == uint.max || !budget) return false;
        --budget;
        auto cmp = b.node(b.at(test));
        if (cmp.op != BoundOp.primitive) return false;
        auto op = a.view(a.at(cmp.data)).op;
        if (op == Op.and_) return gap(cmp.a,id) || gap(cmp.b,id);
        if (op != Op.lt && op != Op.le) return false;
        bool literal(uint x, int k) {
            auto n = b.node(b.at(x));
            Number q;
            return n.op == BoundOp.scalar && b.literalNumber(a.at(n.data),q) &&
                q.im.zero && q.re == Rational(k);
        }
        if (cmp.b == id && literal(cmp.a,0)) return true;
        auto sum = b.node(b.at(id));
        if (sum.op != BoundOp.primitive || a.view(a.at(sum.data)).op != Op.add) return false;
        auto rest = sum.a == cmp.b ? sum.b : sum.b == cmp.b ? sum.a : uint.max;
        if (rest == uint.max) return false;
        auto neg = b.node(b.at(rest));
        return neg.op == BoundOp.primitive && a.view(a.at(neg.data)).op == Op.mul &&
            (neg.a == cmp.a && literal(neg.b,-1) || neg.b == cmp.a && literal(neg.a,-1));
    }

    // Check all paths, including those below a zero scale. At the root
    // of each integral a singleton guard can supply almost-everywhere
    // vanishing, provided even the exceptional row is a total finite law.
    bool row(uint id, bool zero, bool integrand = false, uint test = uint.max) {
        if (!budget) return false;
        --budget;
        auto n = b.node(b.at(id));
        switch (n.op) {
            case BoundOp.distributionZero: return true;
            case BoundOp.conditional:
                if (integrand && singleton(n.a) && b.node(b.at(n.c)).op == BoundOp.distributionZero)
                    return row(n.b,true);
                // Inside an already vanishing factor, a comparison need
                // not be a singleton. Check the test and both arms.
                return zero && value(n.a) && row(n.b,true,false,n.a) && row(n.c,true);
            case BoundOp.distributionAdd: return row(n.a,zero,false,test) && row(n.b,zero,false,test);
            case BoundOp.distributionScale:
                bool vanishes;
                if (!weight(n.a,vanishes) && !(zero && gap(test,n.a) && value(n.a))) return false;
                return row(n.b,zero || vanishes,integrand,test);
            case BoundOp.distributionRange: {
                // An image of a fixed finite range is null even with
                // repeated points. Keep it behind the summation binder.
                if (!integrand || !b.integrateDiscrete() || b.depends(b.at(n.a),0) || !value(n.a))
                    return false;
                auto fn = b.node(b.at(n.b));
                if (fn.op != BoundOp.lambda) return false;
                auto body = pointRow(fn.a);
                return body != uint.max && row(body,true);
            }
            case BoundOp.distributionSum:
                if (!integrand || !b.integrateDiscrete()) return false;
                auto body = gridRow(n.a);
                return body != uint.max && row(body,true);
            case BoundOp.distributionDirac:
                if (!zero) return false;
                if (!checked) return value(n.a);
                auto marker = b.node(b.at(n.a));
                return marker.op == BoundOp.distributionZero ||
                    marker.op == BoundOp.distributionDirac && value(marker.a);
            // Every nested integral must itself exist, even under an
            // outer factor of zero. Start the pointwise check anew.
            case BoundOp.distributionIntegral:
                auto fn = b.node(b.at(n.a));
                return fn.op == BoundOp.lambda && row(fn.a,false,true);
            case BoundOp.distributionBind, BoundOp.distributionWeight:
                bool densityZero;
                auto bind = n.op == BoundOp.distributionBind;
                auto src = bind ? b.node(b.at(n.a)) : n;
                while (src.op == BoundOp.distributionWeight) {
                    if (!budget) return false;
                    --budget;
                    auto fn = b.node(b.at(src.a));
                    if (fn.op != BoundOp.lambda || !weight(fn.a,densityZero)) return false;
                    src = b.node(b.at(src.b));
                }
                if (src.op != BoundOp.distributionLebesgue) return false;
                if (!bind) return !checked && densityZero;
                auto fn = b.node(b.at(n.b));
                return fn.op == BoundOp.lambda && row(fn.a,densityZero,true);
            default: return false;
        }
    }

    bool changed;
    BoundTerm remainder(uint id) {
        if (!budget) return BoundTerm.init;
        --budget;
        auto t = b.at(id), n = b.node(t);
        switch (n.op) {
            case BoundOp.distributionZero, BoundOp.distributionDirac: return t;
            case BoundOp.distributionScale, BoundOp.distributionAdd:
                auto l = n.op == BoundOp.distributionScale ? b.at(n.a) : remainder(n.a);
                auto r = remainder(n.b);
                if (l == BoundTerm.init || r == BoundTerm.init) return BoundTerm.init;
                return b.distribution(b.empty(),n.op,[l,r]);
            default:
                auto drawn = finitePart(a,b,id,checked).law;
                changed |= drawn != BoundTerm.init;
                if (drawn != BoundTerm.init) return drawn;
                if (!b.integrateContinuous() || !row(id,false)) return BoundTerm.init;
                changed = true;
                return b.distribution(b.empty(),BoundOp.distributionZero,[],b.typePool.view(b.type(t)).fields[0]);
        }
    }

    auto tree = remainder(result.reduction.output.id);
    if (tree == BoundTerm.init && b.integrateContinuous()) {
        tree = cylinderFinite(a,b,result.reduction.output.id,checked).law;
        changed = true;
    }
    if (!changed || tree == BoundTerm.init) return Collected.init;
    kept = tree;
    result.reduction.output = tree;
    auto law = checked ? checkedCollected(a,result,normalize) : collected(a,result,normalize);
    return law.literal.length ? law : productCollected(a,result,checked,normalize);
}

/// Construct a term witnessing agreement on all total tests with the finite
/// remainder. Every scalar subexpression has a domain witness. Binders may
/// introduce new variables, but a singleton's offset is independent of the
/// continuous coordinate it restricts. With markers the tests of the values
/// behind them agree as well, and these see the successful projection.
package string nullPruning(Arena a, FunctionResult result, bool checked) {
    import qsym.evaluation : Evaluation;
    import qsym.ir : builtinInfo;
    import qsym.realterm : RealTerms;
    import std.conv : text;
    import std.exception : enforce;

    enum ns = "Distribution.NullRows.";
    auto b = result.bindings;
    auto ev = Evaluation(a,b,new RealTerms);
    uint budget = 8192;
    string[] variables;
    string push() {
        auto name = text("u",variables.length);
        variables ~= name;
        return name;
    }
    void pop() { variables.length--; }
    string variable(uint i) {
        enforce(i < variables.length && variables[$-1-i].length,"unexpected dependency in null support");
        return variables[$-1-i];
    }
    void visit() { enforce(budget,"large support proof"); --budget; }
    string value(uint id) {
        visit();
        auto n = b.node(b.at(id));
        switch (n.op) {
            case BoundOp.variable:
                auto x = variable(cast(uint)n.data);
                return "(rfl : some " ~ x ~ " = some " ~ x ~ ")";
            case BoundOp.unit, BoundOp.vectorNil, BoundOp.scalar:
                auto e = ev.term(id);
                enforce(e.known,"unsupported literal");
                return e.proof;
            case BoundOp.distributionDirac: return "(Known.dirac " ~ value(n.a) ~ ")";
            case BoundOp.distributionZero:
                return "(rfl : (Distribution.zeroValue : Option (" ~ b.leanType(b.type(b.at(id))) ~ " : Binding.Ty).denote) = some .zero)";
            case BoundOp.pair, BoundOp.vectorCons:
                return "(Known." ~ (n.op == BoundOp.pair ? "pair " : "cons ") ~ value(n.a) ~ " " ~ value(n.b) ~ ")";
            case BoundOp.primitive:
                auto op = a.view(a.at(n.data)); auto x = value(n.a);
                if (op.op == Op.lt || op.op == Op.le || op.op == Op.and_) {
                    auto name = op.op == Op.lt ? "less" : op.op == Op.le ? "atMost" : "both";
                    return "(" ~ ns ~ name ~ " " ~ x ~ " " ~ value(n.b) ~ ")";
                }
                if (op.op == Op.pow) return text("(Known.pow ",x," ",op.value,")");
                if (op.op == Op.add || op.op == Op.mul)
                    return "(Known." ~ (op.op == Op.add ? "add " : "mul ") ~ x ~ " " ~ value(n.b) ~ ")";
                enforce(op.op == Op.builtin,"unsupported weight");
                auto f = "Functions." ~ builtinInfo(cast(Builtin)op.value).code;
                return n.b == uint.max ? "(Known.apply " ~ f ~ " " ~ x ~ " True.intro)" :
                    "(Known.apply₂ " ~ f ~ " " ~ x ~ " " ~ value(n.b) ~ " True.intro)";
            default: throw new Exception("unknown support argument");
        }
    }
    string known(uint id) { return "(" ~ ns ~ "known " ~ value(id) ~ ")"; }
    // Mirror the vanishing part of weight(). A product needs one zero
    // witness and a defined operand, a sum needs two zero witnesses.
    string vanishing(uint id) {
        visit();
        auto n = b.node(b.at(id));
        Number q;
        if (n.op == BoundOp.scalar && b.literalNumber(a.at(n.data),q) && q.zero)
            return "(" ~ ns ~ "identically " ~ value(id) ~ ")";
        if (n.op != BoundOp.primitive) return null;
        auto op = a.view(a.at(n.data)).op;
        if (op != Op.mul && op != Op.add) return null;
        auto l = vanishing(n.a);
        if (op == Op.mul && l.length) return "(" ~ ns ~ "mulLeft " ~ l ~ " " ~ known(n.b) ~ ")";
        auto r = vanishing(n.b);
        if (!r.length) return null;
        if (op == Op.mul) return "(" ~ ns ~ "mulRight " ~ known(n.a) ~ " " ~ r ~ ")";
        return l.length ? "(" ~ ns ~ "addZero " ~ l ~ " " ~ r ~ ")" : null;
    }
    string factor(string op, uint id, string rest) {
        auto proof = vanishing(id);
        if (proof.length) op = op == "weight" ? "zeroWeight" : "zeroScale";
        else proof = known(id);
        return "(" ~ ns ~ op ~ " (fun " ~ variable(0) ~ " => " ~ proof ~ ") " ~ rest ~ ")";
    }
    string density(uint id) {
        visit();
        auto n = b.node(b.at(id));
        if (n.op == BoundOp.distributionLebesgue) return ns ~ "volume";
        enforce(n.op == BoundOp.distributionWeight,"expected a density");
        auto source = density(n.b);
        push();
        scope(exit) pop();
        return factor("weight",b.node(b.at(n.a)).a,source);
    }
    // Sum indices are bound outside the row proof. Do not let the integral's
    // variable leak into the length of a range or its exceptional offset.
    string delegate(uint) @safe remove;
    string rows(uint id, string x) {
        visit();
        auto n = b.node(b.at(id));
        switch (n.op) {
            case BoundOp.distributionZero: return ns ~ "empty";
            case BoundOp.distributionDirac: {
                if (!checked) return "(" ~ ns ~ "point (fun " ~ x ~ " => " ~ known(n.a) ~ "))";
                auto marker = b.node(b.at(n.a));
                if (marker.op == BoundOp.distributionZero) return ns ~ "failure";
                enforce(marker.op == BoundOp.distributionDirac,"expected a marker");
                return "(" ~ ns ~ "success (fun " ~ x ~ " => " ~ known(marker.a) ~ "))";
            }
            case BoundOp.distributionAdd:
                return "(" ~ ns ~ "plus " ~ rows(n.a,x) ~ " " ~ rows(n.b,x) ~ ")";
            case BoundOp.distributionScale: {
                auto body = rows(n.b,x);
                auto v = variables.length-1;
                if (variables[v] == x) return factor("scale",n.a,body);
                return "(" ~ ns ~ "scale (fun " ~ x ~ " => " ~ known(n.a) ~ ") " ~ body ~ ")";
            }
            case BoundOp.conditional: {
                auto pred = b.node(b.at(n.a));
                if (pred.op != BoundOp.primitive || a.view(a.at(pred.data)).op != Op.not_)
                    return "(" ~ ns ~ "branch (fun " ~ x ~ " => " ~ known(n.a) ~ ") " ~
                        rows(n.b,x) ~ " " ~ rows(n.c,x) ~ ")";
                auto test = b.node(b.at(pred.a));
                auto lhs = b.node(b.at(test.a));
                auto body = rows(n.b,x);
                if (lhs.op == BoundOp.variable) return "(" ~ ns ~ "origin " ~ body ~ ")";
                enforce(lhs.op == BoundOp.primitive,"expected an affine singleton");
                return "(" ~ ns ~ "shifted " ~ value(lhs.b) ~ " " ~ body ~ ")";
            }
            case BoundOp.distributionRange:
                auto length = value(n.a);
                auto i = push();
                scope(exit) pop();
                return "(" ~ ns ~ "range " ~ length ~ " (fun " ~ i ~ " => " ~ rows(b.node(b.at(n.b)).a,x) ~ "))";
            case BoundOp.distributionSum: {
                // The integers between two bounds, which are literals.
                auto row = b.node(b.at(b.node(b.at(n.a)).a)), limits = b.node(b.at(row.a));
                auto lower = value(b.node(b.at(limits.a)).a), upper = value(b.node(b.at(limits.b)).b);
                auto i = push();
                scope(exit) pop();
                return "(" ~ ns ~ "grid (fun _ => " ~ lower ~ ") (fun _ => " ~ upper ~ ") (fun " ~ i ~ " => " ~ rows(row.b,x) ~ "))";
            }
            default: return "(" ~ ns ~ "nested (fun " ~ x ~ " => " ~ remove(id) ~ "))";
        }
    }
    remove = (uint id) {
        visit();
        auto n = b.node(b.at(id));
        if (n.op == BoundOp.distributionWeight) return "(" ~ ns ~ "vanish " ~ density(id) ~ ")";
        auto draw = n.op == BoundOp.distributionBind;
        enforce(draw || n.op == BoundOp.distributionIntegral,"unsupported integral");
        auto realOutput = b.typePool.view(b.type(b.at(id))).fields[0] == b.scalarType(Sort.real_);
        auto chart = draw ? density(n.a) : "";
        auto x = push();
        scope(exit) pop();
        auto k = rows(b.node(b.at(draw ? n.b : n.a)).a,x);
        return "(" ~ ns ~ (draw ? (realOutput ? "realDraw " : "draw ") ~ chart ~ " " ~ k ~ " rfl" :
            (realOutput ? "realIntegral " : "integral ") ~ k) ~ ")";
    };
    string tree(uint id) {
        visit();
        auto n = b.node(b.at(id));
        switch (n.op) {
            case BoundOp.distributionDirac: return "(" ~ ns ~ "keep " ~ known(id) ~ ")";
            case BoundOp.distributionZero: return "(" ~ ns ~ "drop " ~ ns ~ "nothing)";
            case BoundOp.distributionScale: return "(" ~ ns ~ "times " ~ known(n.a) ~ " " ~ tree(n.b) ~ ")";
            case BoundOp.distributionAdd: return "(" ~ ns ~ "sum " ~ tree(n.a) ~ " " ~ tree(n.b) ~ ")";
            default:
                auto drawn = finitePart(a,b,id,checked).proof;
                return drawn.length ? drawn : "(" ~ ns ~ "drop " ~ remove(id) ~ ")";
        }
    }
    try return tree(result.reduction.output.id);
    catch (Exception) return cylinderFinite(a,b,result.reduction.output.id,checked).proof;
}
