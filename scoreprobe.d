module qsym.scoreprobe;

import qsym.functional : FunctionSyntax;
import qsym.binding : Bindings, BoundOp, BoundTerm, BindingResult, Scope;
import qsym.finite : WeightedAtom, linearWeights;
import qsym.ir : Arena, Rational, Sort;
import qsym.product : ProductPrinter;

@safe:

/// The first proof is an equality for partial scores. An optional second
/// proof specializes its residual integrals to values of a total score.
/// The latter only proves a terminal observation, never a rewrite.
package struct ObservationProbe {
    BindingResult trace, coefficients;
    string[] arguments;
    string replay; // the probe at a total test `f` is an expression over the arguments
    bool flatInput;
    ScoreDensity* continuous;
    CheckedChoice* choice;
    string polynomial;
    AffineReturn* image;
}

/// The two reductions observe an unmarked image and the projected marked
/// result. The point map and null summands are certified separately.
package struct AffineReturn {
    BoundTerm prior, map;
    string slope, shift, affine, tagged, projected, average;
}

/// Polynomials over scalar parameters are defined at every assignment.
/// A bound variable (including an integration coordinate) is not a scalar
/// parameter. Reject it and partial operations before abstracting the score.
package string parameterPoint(Arena a, Bindings b, uint id) {
    import qsym.ir : Builtin, Number, Op, Term;
    import std.conv : text;
    auto point = b.node(b.at(id));
    if (point.op != BoundOp.scalar) return null;
    auto root = a.at(point.data);
    string field;
    switch (a.sort(root)) {
        case Sort.natural: field = "natural"; break;
        case Sort.integer: field = "integer"; break;
        case Sort.rational: field = "rational"; break;
        case Sort.real_: field = "real"; break;
        default: return null;
    }
    uint fuel = 256;
    string read(Term t) {
        if (!fuel || a.sort(t) != a.sort(root)) return null;
        --fuel;
        auto n = a.view(t);
        if (n.op == Op.variable) return text("(ξ.",field," ",n.value,")");
        Number x;
        if (b.literalNumber(t,x) && x.re.words <= 64)
            return "(" ~ x.re.toString ~ ")";
        if (n.op == Op.pow) {
            auto base = read(a.at(n.a));
            return base.length ? text("(",base," ^ ",n.value,")") : null;
        }
        string op;
        if (n.op == Op.add) op = " + ";
        else if (n.op == Op.mul) op = " * ";
        else if (n.op == Op.builtin) {
            switch (cast(Builtin)n.value) {
                case Builtin.addN, Builtin.addZ, Builtin.addQ: op = " + "; break;
                case Builtin.mulN, Builtin.mulZ, Builtin.mulQ: op = " * "; break;
                default: return null;
            }
        } else return null;
        auto left = read(a.at(n.a)), right = read(a.at(n.b));
        return left.length && right.length ? "(" ~ left ~ op ~ right ~ ")" : null;
    }
    return read(root);
}

/// Present the same points used by the linear proof. Equal values at a
/// particular parameter assignment simply contribute to the same atom.
package auto parameterPoints(Arena a, Bindings b, WeightedAtom[] atoms,
                             ref FunctionSyntax syntax, bool normalize) {
    import qsym.collected : Collected, Points, scalarCarrier;
    if (!atoms.length || !syntax.scalar.variables.length) return Collected.init;
    Points points;
    Rational total;
    foreach (atom; atoms) {
        auto value = b.node(atom.dirac).a;
        auto literal = parameterPoint(a,b,value);
        if (!literal.length) return Collected.init;
        auto shown = syntax.scalar.format(a,a.at(b.node(b.at(value)).data));
        points.add("(" ~ shown ~ ")",literal,atom.weight);
        total = total + atom.weight;
        if (total.words > 512) return Collected.init;
    }
    auto ty = b.type(b.at(b.node(atoms[0].dirac).a));
    return points.render(scalarCarrier(b.typePool.view(ty).kind),total,Rational(0),normalize);
}

/// A null chart or a continuous mixture can keep a large finite
/// continuation alive for a partial test. Allow the finite-sum budget
/// for the score, without doing an expensive scalar expansion if the
/// extended probe does not admit a factored polynomial evaluation.
private bool chartProbe(Arena a, Bindings b, BoundTerm law, ObservationProbe* probe,
                        out bool polynomialOnly) {
    import qsym.ir : Number;
    import qsym.finite : scoreQuery;
    if (probe.trace.output != BoundTerm.init) return true;
    uint fuel = 2048;
    bool[uint] seen;
    bool continuous, sum;
    bool nullChart(uint id, uint depth) {
        if (!fuel || depth > 128 || id in seen) return false;
        --fuel;
        seen[id] = true;
        auto n = b.node(b.at(id));
        if (n.op == BoundOp.distributionAdd) sum = true;
        if (n.op == BoundOp.distributionWeight && b.node(b.at(n.b)).op == BoundOp.distributionLebesgue) {
            continuous = true;
            auto fn = b.node(b.at(n.a));
            if (fn.op == BoundOp.lambda) {
                auto term = b.node(b.at(fn.a));
                Number x;
                if (term.op == BoundOp.scalar && b.literalNumber(a.at(term.data),x) && x.zero)
                    return true;
            }
        }
        foreach (child; [n.a,n.b,n.c]) if (child != uint.max && nullChart(child,depth+1)) return true;
        return false;
    }
    if (!nullChart(law.id,0)) {
        if (!continuous || !sum) return false;
        polynomialOnly = true;
    }
    if (b.containsFixed(law.id)) return false;
    auto trace = b.normalize(b.lambda(scoreQuery(b,law)),4096,true);
    if (trace.exhausted) return false;
    probe.trace = trace;
    return true;
}

/// Keep the direct abstraction when it succeeds. If a local point prevents
/// this, specialize the domain of the residual rows to a total test.
package bool totalSupport(Arena a, Bindings b, bool markers, ObservationProbe* probe,
                          out WeightedAtom[] atoms, BoundTerm law = BoundTerm.init) {
    if (collectSupport(a,b,markers,probe,atoms,false)) return true;
    // If all test points were already closed, the obstruction lies in
    // coefficient integration. Do not repeat that potentially costly work.
    bool polynomialOnly;
    if (probe.coefficients.input != BoundTerm.init || probe.flatInput ||
        law == BoundTerm.init || !chartProbe(a,b,law,probe,polynomialOnly)) return false;
    probe.arguments = null;
    return collectSupport(a,b,markers,probe,atoms,true,polynomialOnly);
}

/// Abstract applications of the score to values independent of local binders while retaining
/// every integral, mask and arithmetic operation. Independent real binders
/// make the existing scalar integration rules applicable. In the certificate
/// they are instantiated at the actual score values, including markers that
/// occur only on paths of zero mass.
private bool collectSupport(Arena a, Bindings b, bool markers, ObservationProbe* probe,
                            out WeightedAtom[] atoms, bool removeZeros, bool polynomialOnly = false) {
    auto root = probe.trace.output;
    bool flat = probe.flatInput;
    if (root == BoundTerm.init || !b.integrateContinuous() || b.node(root).op != BoundOp.lambda)
        return false;
    auto ctx = b.empty(), realType = b.scalarType(Sort.real_);
    uint budget = 8192;
    uint[uint] applications, positions;
    BoundTerm[] points;
    Rational[][uint] coordinates;
    // Under a total score, guards asserting membership of a closed,
    // defined point in its domain are true. They cannot be removed
    // while reducing a distribution for an arbitrary partial score.
    import qsym.collected : closedRealPoint;
    bool closedPoint(uint id, out string literal, out Rational[] values) {
        auto printer = ProductPrinter(a,b);
        string shown;
        if (printer.point(id,shown,literal,values) ||
            closedRealPoint(a,b,id,shown,literal)) return true;
        if (markers) return false;
        literal = parameterPoint(a,b,id);
        return literal.length != 0;
    }
    bool scoreDomain(uint id, uint depth, uint nest = 0) {
        import qsym.ir : Op;
        if (!budget || nest > 64) return false;
        --budget;
        auto n = b.node(b.at(id));
        if (n.op == BoundOp.primitive && a.view(a.at(n.data)).op == Op.and_)
            return scoreDomain(n.a,depth,nest+1) && scoreDomain(n.b,depth,nest+1);
        if (n.op != BoundOp.member) return false;
        auto dom = b.node(b.at(n.a));
        if (dom.op != BoundOp.domain) return false;
        auto f = b.node(b.at(dom.a));
        if (f.op != BoundOp.variable || f.data != depth) return false;
        auto arg = b.node(b.at(n.b));
        if (markers && arg.op == BoundOp.distributionZero) return true;
        if (markers && arg.op != BoundOp.distributionDirac) return false;
        string literal;
        Rational[] values;
        return closedPoint(markers ? arg.a : n.b,literal,values);
    }

    // Once a test is total, its argument may involve any defined local
    // coordinate. A zero row can then disappear even if the tested value
    // depends on that coordinate. Do not erase a partial inner integral.
    enum State { unknown, defined, zero }
    uint domainBudget = 8192;
    State[uint] known;
    State classify(uint id, uint depth) {
        import qsym.ir : Number, Op;
        if (!domainBudget || depth > 64) return State.unknown;
        --domainBudget;
        if (auto cached = id in known) return *cached;
        auto n = b.node(b.at(id));
        auto outcome = State.unknown;
        switch (n.op) {
            case BoundOp.scalar:
                Number q;
                if (b.literalNumber(a.at(n.data),q)) outcome = q.zero ? State.zero : State.defined;
                else if (a.view(a.at(n.data)).op == Op.boolLit) outcome = State.defined;
                break;
            case BoundOp.variable:
                if (n.data < depth) outcome = State.defined;
                break;
            case BoundOp.unit, BoundOp.vectorNil, BoundOp.distributionZero:
                outcome = State.defined;
                break;
            case BoundOp.apply:
                auto fn = b.node(b.at(n.a));
                if (fn.op == BoundOp.variable && fn.data == depth && classify(n.b,depth) != State.unknown)
                    outcome = State.defined;
                break;
            case BoundOp.distributionDirac:
                if (classify(n.a,depth) != State.unknown) outcome = State.defined;
                break;
            case BoundOp.pair, BoundOp.vectorCons:
                if (classify(n.a,depth) != State.unknown && classify(n.b,depth) != State.unknown)
                    outcome = State.defined;
                break;
            case BoundOp.primitive:
                auto op = a.view(a.at(n.data)).op;
                if (op != Op.mul && op != Op.add && op != Op.mask && op != Op.and_ &&
                    op != Op.or_ && op != Op.lt && op != Op.le) break;
                auto x = classify(n.a,depth), y = classify(n.b,depth);
                if (x == State.unknown || y == State.unknown) break;
                outcome = State.defined;
                if ((op == Op.mul && (x == State.zero || y == State.zero)) ||
                    (op == Op.add && x == State.zero && y == State.zero) ||
                    (op == Op.mask && y == State.zero)) outcome = State.zero;
                break;
            case BoundOp.distributionMass:
                auto weight = b.node(b.at(n.a));
                if (weight.op != BoundOp.distributionWeight ||
                    b.node(b.at(weight.b)).op != BoundOp.distributionLebesgue) break;
                auto fn = b.node(b.at(weight.a));
                if (fn.op == BoundOp.lambda && classify(fn.a,depth+1) == State.zero)
                    outcome = State.zero;
                break;
            default: break;
        }
        known[id] = outcome;
        return outcome;
    }
    bool[uint] erased;
    // Even after integration is complete, masks can still refer to a
    // score. Normalize them on independent total-score variables before
    // testing linearity. Partial scores keep the original reduction.
    bool integral, guarded, arithmetic;
    bool discover(uint id, uint depth) {
        if (!budget || depth > 64) return false;
        --budget;
        auto n = b.node(b.at(id));
        if (n.op == BoundOp.apply) {
            auto f = b.node(b.at(n.a));
            if (f.op != BoundOp.variable || f.data != depth) return false;
            auto arg = b.at(n.b), value = b.node(arg);
            bool failure = markers && value.op == BoundOp.distributionZero;
            string literal;
            Rational[] values;
            if (failure) literal = flat ? "0" : "f .zero";
            else {
                if (markers && value.op != BoundOp.distributionDirac) return false;
                // Scalar parameters live in ξ, but no local or integration
                // variable may escape through a score application.
                if (!closedPoint(markers ? value.a : n.b,literal,values)) return false;
                literal = markers && !flat ? "f (.dirac (" ~ literal ~ "))" : "f (" ~ literal ~ ")";
            }
            BoundTerm[] env;
            foreach (i; 0 .. b.depth(b.context(arg)))
                env ~= b.bottom(ctx,b.type(b.variable(b.context(arg),i)));
            auto closed = b.substitute(arg,ctx,env);
            if (auto index = closed.id in positions) applications[id] = *index;
            else {
                if (points.length == 32) return false;
                applications[id] = positions[closed.id] = cast(uint)points.length;
                points ~= flat ? closed : b.distribution(ctx,BoundOp.distributionDirac,[closed]);
                coordinates[points[$-1].id] = values;
                probe.arguments ~= literal;
            }
            return true;
        }
        switch (n.op) {
            case BoundOp.guard:
                guarded = true;
                return scoreDomain(n.a,depth) && discover(n.b,depth);
            case BoundOp.variable: return n.data < depth;
            case BoundOp.scalar, BoundOp.distributionLebesgue: return true;
            case BoundOp.lambda: return discover(n.a,depth+1);
            case BoundOp.distributionMass:
                integral = true;
                if (removeZeros && classify(id,depth) == State.zero) {
                    erased[id] = true;
                    return true;
                }
                break;
            case BoundOp.primitive:
                arithmetic = true;
                if (removeZeros && b.type(b.at(id)) == realType && classify(id,depth) == State.zero) {
                    erased[id] = true;
                    return true;
                }
                break;
            case BoundOp.summation, BoundOp.finiteSum: integral = true; break;
            case BoundOp.distributionWeight: break;
            default: return false;
        }
        foreach (child; [n.a,n.b,n.c]) if (child != uint.max && !discover(child,depth)) return false;
        return true;
    }
    auto body = b.node(root).a;
    if (!discover(body,0) || (!integral && !guarded && !arithmetic) || !points.length) return false;
    auto count = cast(uint)points.length;
    auto scope_ = ctx;
    foreach (_; 0 .. count) scope_ = b.push(scope_,realType);
    BoundTerm abstractScore(uint id, Scope target, uint depth) {
        auto n = b.node(b.at(id));
        if (id in erased) return b.scalar(target,a.real_(0));
        if (n.op == BoundOp.guard) return abstractScore(n.b,target,depth);
        if (n.op == BoundOp.apply)
            return b.variable(target,depth+count-1-applications[id]);
        if (n.op == BoundOp.scalar) return b.scalar(target,a.at(n.data));
        if (n.op == BoundOp.variable) return b.variable(target,n.data);
        if (n.op == BoundOp.lambda) {
            auto inner = b.push(target,b.type(b.variable(b.context(b.at(n.a)),0)));
            return b.lambda(abstractScore(n.a,inner,depth+1));
        }
        BoundTerm[] args;
        foreach (child; [n.a,n.b,n.c]) if (child != uint.max)
            args ~= abstractScore(child,target,depth);
        if (n.op == BoundOp.primitive) return b.primitive(a.at(n.data),args);
        if (n.op == BoundOp.summation) return b.summation(args[0]);
        if (n.op == BoundOp.finiteSum) return b.finiteSum(args[0],args[1]);
        return b.distribution(target,n.op,args);
    }
    auto term = abstractScore(body,scope_,0);
    import std.algorithm : sort, cmp;
    if (polynomialOnly) {
        import qsym.bernstein : bernstein;
        import std.range : retro;
        Rational[] weights;
        if (guarded || flat || !bernstein(a,b,term.id,probe.arguments,weights,probe.polynomial))
            return false;
        foreach (i, w; weights) if (!w.zero) atoms ~= WeightedAtom(points[i], w);
        // Enumerate products with the first component varying fastest.
        sort!((x,y) => cmp(coordinates[x.dirac.id].retro,coordinates[y.dirac.id].retro) < 0)(atoms);
        return atoms.length != 0;
    }
    probe.replay = Replay(a,b,markers,flat,applications,erased,probe.arguments).same(body);
    if (!probe.replay.length) return false;
    foreach (_; 0 .. count) term = b.lambda(term);
    probe.coefficients = b.normalize(term,4096,true);
    if (probe.coefficients.exhausted) return false;
    auto reduced = probe.coefficients.output;
    foreach (_; 0 .. count) {
        auto n = b.node(reduced);
        if (n.op != BoundOp.lambda) return false;
        reduced = b.at(n.a);
    }
    if (!linearWeights(a,b,reduced.id,(id,w) {
        auto n = b.node(b.at(id));
        if (n.op != BoundOp.variable || n.data >= count || w < Rational(0)) return false;
        auto point = points[count-1-n.data];
        if (!flat || b.node(point).op != BoundOp.distributionZero)
            atoms ~= WeightedAtom(point,w);
        return true;
    }) || atoms.length > 512) return false;
    // The order in which the scalar simplifier arranges products should
    // not affect the order of the displayed outcomes.
    sort!((x,y) => cmp(coordinates[x.dirac.id],coordinates[y.dirac.id]) < 0)(atoms);
    return true;
}

/// Proofs, with the lemmas of `Known` and `Distribution.ScoreValue`, that a probe at
/// a total test `f` has the value of the expression with the numbers
/// `arguments` in place of the applications of the test. There the domain
/// tests of these applications are gone, and so are parts that vanish.
private struct Replay {
    Arena a;
    Bindings b;
    bool markers, flat;
    uint[uint] applications;
    bool[uint] erased;
    string[] arguments;
    private string[] names; // of the local variables, the innermost last

    private static string lemma(string name, const(string)[] proofs...) {
        string t = "(" ~ name;
        foreach (p; proofs) {
            if (!p.length) return null;
            t ~= " " ~ p;
        }
        return t ~ ")";
    }
    private string within(scope string delegate(string) @safe body) {
        import std.conv : text;
        names ~= text("x",names.length);
        scope(exit) names.length--;
        return body(names[$-1]);
    }

    /// The proof for a part of the probe, `rfl` where nothing changes.
    string same(uint id) {
        auto n = b.node(b.at(id));
        if (id in erased) return lemma("Eq.trans",zero(id),"(congrArg some Int.cast_zero.symm)");
        switch (n.op) {
            case BoundOp.guard: return lemma("Known.guarded",domain(n.a),same(n.b));
            case BoundOp.apply:
                auto known = argument(id);
                if (!known.length) return null;
                if (!flat) return lemma("Known.test","f",known);
                return arguments[applications[id]] == "0" ? lemma("Known.outcome_empty","f",known) : lemma("Known.outcome","f",known);
            case BoundOp.scalar, BoundOp.variable, BoundOp.distributionLebesgue: return "rfl";
            case BoundOp.lambda:
                auto p = within((x) { auto p = same(n.a); return p.length && p != "rfl" ? "(fun " ~ x ~ " => " ~ p ~ ")" : p; });
                return p == "rfl" ? p : lemma("congrArg","some",lemma("funext",p));
            default: break;
        }
        auto x = same(n.a), y = n.b == uint.max ? "rfl" : same(n.b);
        if (!x.length || !y.length || n.c != uint.max) return null;
        if (x == "rfl" && y == "rfl") return x;
        return n.b == uint.max ? lemma("congrArg",b.valueOperation(n),x) : lemma("congrArg₂",b.valueOperation(n),x,y);
    }

    // The value of the point that the test is applied to, as it is shown.
    private string argument(uint id) { return point(b.node(b.at(id)).b,arguments[applications[id]]); }
    private string point(uint id, string shown) {
        import qsym.evaluation : Evaluation;
        import qsym.realterm : RealTerms;
        import std.algorithm.searching : startsWith;
        auto n = b.node(b.at(id));
        if (markers && n.op == BoundOp.distributionZero)
            return "(rfl : (Distribution.zeroValue : " ~ type(id) ~ ") = some .zero)";
        if (markers) id = n.a;
        auto reals = new RealTerms;
        auto x = Evaluation(a,b,reals).term(id);
        if (!x.known) return null;
        if (x.isReal && shown.length) {
            // Of `f (point)` or `f (.dirac (point))`.
            shown = shown["f ".length .. $];
            enum marker = "(.dirac ";
            if (shown.startsWith(marker)) shown = shown[marker.length .. $-1];
            x.proof = Evaluation(a,b,reals).convert(x,reals.read(shown));
        }
        return markers ? lemma("Known.dirac",x.proof) : x.proof;
    }
    private string type(uint id) { return "Option (" ~ b.leanType(b.type(b.at(id))) ~ " : Binding.Ty).denote"; }

    // A domain test of closed points.
    private string domain(uint id) {
        auto n = b.node(b.at(id));
        if (n.op == BoundOp.primitive) return lemma("Known.both",domain(n.a),domain(n.b));
        auto known = point(n.b,null);
        if (!flat) return lemma("Known.member","f",known);
        return b.node(b.at(n.b)).op == BoundOp.distributionZero ? lemma("Known.member_empty","f",known) : lemma("Known.member_flat","f",known);
    }

    // That a part is zero for all values of the local variables, and nothing
    // where that is not seen.
    private string zero(uint id) {
        import qsym.ir : Number, Op;
        enum ns = "Distribution.ScoreValue.";
        auto n = b.node(b.at(id));
        if (n.op == BoundOp.scalar) {
            import qsym.statisticsproof : StatisticsProofs;
            import qsym.functional : FunctionResult;
            Number q;
            if (!b.literalNumber(a.at(n.data),q) || !q.zero) return null;
            FunctionResult view;
            view.bindings = b;
            return StatisticsProofs(a,view).scalarAs(a.at(n.data),"0");
        }
        if (n.op == BoundOp.distributionMass) {
            auto weight = b.node(b.at(n.a));
            auto fn = weight.op == BoundOp.distributionWeight ? b.node(b.at(weight.a)) : weight;
            if (fn.op != BoundOp.lambda || b.node(b.at(weight.b)).op != BoundOp.distributionLebesgue) return null;
            return lemma(ns ~ "mass_zero",within((x) { auto p = zero(fn.a); return p.length ? "(fun " ~ x ~ " => " ~ p ~ ")" : p; }));
        }
        if (n.op != BoundOp.primitive) return null;
        switch (a.view(a.at(n.data)).op) {
            case Op.mul:
                auto x = zero(n.a);
                return x.length ? lemma(ns ~ "zero_mul",x,defined(n.b)) : lemma(ns ~ "mul_zero",defined(n.a),zero(n.b));
            case Op.add: return lemma(ns ~ "add_zero",zero(n.a),zero(n.b));
            case Op.mask: return lemma(ns ~ "mask_zero",defined(n.a),zero(n.b));
            default: return null;
        }
    }
    private string defined(uint id) {
        import qsym.evaluation : Evaluation;
        import qsym.realterm : RealTerms;
        import qsym.ir : Op;
        enum ns = "Distribution.ScoreValue.";
        auto n = b.node(b.at(id));
        switch (n.op) {
            case BoundOp.scalar, BoundOp.unit, BoundOp.vectorNil:
                return lemma(ns ~ "known",Evaluation(a,b,new RealTerms).term(id).proof);
            case BoundOp.variable:
                if (n.data >= names.length) return null;
                auto name = names[$-1-n.data];
                return lemma(ns ~ "known","(rfl : some " ~ name ~ " = some " ~ name ~ ")");
            case BoundOp.distributionZero: return ns ~ "empty_marker";
            case BoundOp.distributionDirac: return lemma(ns ~ "marked",defined(n.a));
            case BoundOp.pair: return lemma(ns ~ "joined",defined(n.a),defined(n.b));
            case BoundOp.vectorCons: return lemma(ns ~ "extended",defined(n.a),defined(n.b));
            case BoundOp.apply:
                auto arg = b.node(b.at(n.b));
                if (!flat) return lemma(ns ~ "tested","f",defined(n.b));
                return arg.op == BoundOp.distributionZero ? lemma(ns ~ "tested_empty","f") :
                    arg.op == BoundOp.distributionDirac ? lemma(ns ~ "tested_flat","f",defined(arg.a)) : null;
            case BoundOp.primitive:
                string rule;
                switch (a.view(a.at(n.data)).op) {
                    case Op.mul: rule = "multiplied"; break;
                    case Op.add: rule = "added"; break;
                    case Op.mask: rule = "mask_defined"; break;
                    case Op.and_: rule = "and_defined"; break;
                    case Op.or_: rule = "or_defined"; break;
                    case Op.lt: rule = "lt_defined"; break;
                    case Op.le: rule = "le_defined"; break;
                    default: return null;
                }
                return lemma(ns ~ rule,defined(n.a),defined(n.b));
            default: return lemma(ns ~ "known",zero(id));
        }
    }
}

/// Observe the score at the current integration coordinate and at an
/// optional empty marker. If the residual integrand agrees identically
/// with w(x) * successScore, w is the entire raw density. Checking the
/// two reductions against each other rules out offsets, dependence on
/// errors, nonlinear tests and loss of definedness when the score is zero.
package struct ScoreDensity {
    BindingResult probe, rows, product, mass, normalized;
    BoundTerm weight, density;
    BoundTerm originalRows, offset, markerWeight;
    BindingResult exceptional, marker;
}

package ScoreDensity* scoreDensity(Arena a, Bindings b, BoundTerm law, bool markers) {
    import qsym.finite : scoreQuery;
    auto ctx = b.empty(), realType = b.scalarType(Sort.real_);
    auto proof = new ScoreDensity;
    proof.probe = b.normalize(b.lambda(scoreQuery(b,law)),4096,true);
    if (proof.probe.exhausted) return null;
    auto l = b.node(proof.probe.output);
    if (l.op != BoundOp.lambda) return null;
    auto m = b.node(b.at(l.a));
    if (m.op != BoundOp.distributionMass) return null;
    auto wt = b.node(b.at(m.a));
    if (wt.op != BoundOp.distributionWeight || b.node(b.at(wt.b)).op != BoundOp.distributionLebesgue)
        return null;
    auto f = b.node(b.at(wt.a));
    if (f.op != BoundOp.lambda) return null;
    auto point = b.push(ctx,realType), target = b.push(b.push(point,realType),realType);
    uint budget = 4096;
    bool seen, failure;
    uint[] tests;
    BoundTerm abstractRow(uint id, uint depth) {
        if (!budget || depth > 128) return BoundTerm.init;
        --budget;
        auto n = b.node(b.at(id));
        if (n.op == BoundOp.apply) {
            auto score = b.node(b.at(n.a)), arg = b.node(b.at(n.b));
            if (score.op != BoundOp.variable || score.data != 1) return BoundTerm.init;
            if (markers) {
                if (arg.op == BoundOp.distributionZero) {
                    failure = true;
                    return b.variable(target,0);
                }
                if (arg.op != BoundOp.distributionDirac) return BoundTerm.init;
                arg = b.node(b.at(arg.a));
            }
            if (arg.op != BoundOp.variable || arg.data != 0) return BoundTerm.init;
            seen = true;
            return b.variable(target,1);
        }
        if (n.op == BoundOp.variable && n.data == 0) return b.variable(target,2);
        if (n.op == BoundOp.scalar) return b.scalar(target,a.at(n.data));
        if (n.op != BoundOp.primitive) return BoundTerm.init;
        import qsym.ir : Op;
        if (a.view(a.at(n.data)).op == Op.nonzero && tests.length < 8) tests ~= n.a;
        BoundTerm[] args;
        foreach (child; [n.a,n.b,n.c]) if (child != uint.max) {
            auto arg = abstractRow(child,depth+1);
            if (arg == BoundTerm.init) return BoundTerm.init;
            args ~= arg;
        }
        return b.primitive(a.at(n.data),args);
    }
    auto row = abstractRow(f.a,0);
    if (row == BoundTerm.init || !seen) return null;
    BoundTerm close(BoundTerm body) { return b.lambda(b.lambda(b.lambda(body))); }
    proof.rows = b.normalize(close(row),4096,true);
    if (proof.rows.exhausted) return null;

    // Obtain a candidate by evaluating the two score variables at 1,0.
    // Its provenance is immaterial. Only equality of the open terms below
    // licenses the observation on arbitrary tests.
    auto one = a.real_(1);
    auto sample = b.substitute(row,point,[b.scalar(point,a.real_(0)),b.scalar(point,one),b.variable(point,0)]);
    auto simple = b.normalize(b.lambda(sample),4096,true);
    if (simple.exhausted || b.node(simple.output).op != BoundOp.lambda) return null;
    proof.weight = simple.output;
    auto weight = b.at(b.node(proof.weight).a);
    auto product = b.primitive(a.mul(one,one,true),[b.rename(weight,target,[2]),b.variable(target,1)]);
    proof.product = b.normalize(close(product),4096,true);
    if (proof.product.exhausted) return null;
    if (proof.rows.output != proof.product.output) {
        // A checked operation may return the failure marker on a single
        // input. Candidate roots come from affine tests. Replay the full
        // row both away from a candidate and at it. The latter check
        // prevents a missing value from hiding in a null set.
        if (!failure) return null;
        import qsym.orbit : Reader;
        auto reader = Reader(a,b);
        foreach (id; tests) {
            Rational u,v;
            if (!reader.linear(id,u,v) || v.zero || u.words + v.words > 64) continue;
            auto c = a.real_(u/v);
            auto x = b.primitive(a.add(one,one,true),[b.variable(target,2),b.scalar(target,c)]);
            auto away = b.primitive(a.nonzero(one),[x]);
            auto at = b.primitive(a.not_(a.boolean(true)),[away]);
            BindingResult part(BoundTerm predicate, BoundTerm value) {
                auto masked = b.primitive(a.mask(a.boolean(true),one),[predicate,value]);
                return b.normalize(close(masked),4096,true);
            }
            auto main = part(away,row);
            if (main.exhausted || main.output != proof.product.output) continue;
            // Evaluate the failure score at the root only to suggest
            // its coefficient. Verify that coefficient for every pair
            // of scores, even if the candidate happens to be zero.
            import qsym.ir : Number;
            auto sampleAt = b.substitute(row,ctx,[b.scalar(ctx,one),b.scalar(ctx,a.real_(0)),
                b.scalar(ctx,a.real_(-(u/v)))]);
            auto coefficient = b.normalize(sampleAt,4096,true);
            if (coefficient.exhausted) continue;
            auto q = b.node(coefficient.output);
            Number scale;
            if (q.op != BoundOp.scalar || !b.literalNumber(a.at(q.data),scale) || scale.re.words > 64) continue;
            auto w = a.real_(scale.re);
            auto weighted = b.primitive(a.mul(one,one,true),[b.scalar(target,w),b.variable(target,0)]);
            auto pole = part(at,row), marker = part(at,weighted);
            if (pole.exhausted || marker.exhausted || pole.output != marker.output) continue;
            proof.offset = b.scalar(ctx,c);
            proof.markerWeight = b.scalar(ctx,w);
            proof.originalRows = close(row);
            proof.rows = main;
            proof.exceptional = pole;
            proof.marker = marker;
            break;
        }
        if (proof.offset == BoundTerm.init) return null;
    }
    proof.density = b.distribution(ctx,BoundOp.distributionWeight,
        [proof.weight,b.distribution(ctx,BoundOp.distributionLebesgue,[])]);
    return proof;
}

/// Reconstruct a candidate from a sum of weighted point evaluations. No
/// semantic property depends on the shape search. Normalize its probe and
/// require it to coincide with the source probe, including partial scores.
package struct CheckedChoice {
    BoundTerm test, kept;
    BindingResult domain, mass, replay, integral, integralDomain;
    string condition;
}

package bool checkedChoice(Arena a, Bindings b, BoundTerm law, ObservationProbe* proof,
                           out BoundTerm[] points, out BoundTerm[] weights) {
    import qsym.ir : Op;
    import qsym.finite : scoreQuery;
    auto ctx = b.empty();
    auto carrier = b.typePool.view(b.type(law)).fields[0];
    auto item = b.typePool.view(carrier).fields[0];
    auto node = (uint id) => b.node(b.at(id));
    bool primitive(uint id, Op op) {
        auto n = node(id);
        return n.op == BoundOp.primitive && a.view(a.at(n.data)).op == op;
    }
    proof.trace = b.normalize(b.lambda(scoreQuery(b,law)),4096,true);
    if (proof.trace.exhausted) return false;
    auto fn = b.node(proof.trace.output);
    if (fn.op != BoundOp.lambda || !primitive(fn.a,Op.add)) return false;
    auto sum = node(fn.a);
    if (!primitive(sum.a,Op.mask) || !primitive(sum.b,Op.mask)) return false;
    auto failure(uint j) {
        auto body = node(node(j).b);
        return body.op == BoundOp.apply && node(body.b).op == BoundOp.distributionZero;
    }
    if (!failure(sum.b) && !failure(sum.a)) return false;
    auto branch = node(failure(sum.b) ? sum.a : sum.b);
    auto test = b.at(branch.a);
    if (b.depends(test,0)) return false;
    auto trace = new CheckedChoice;
    // A test may project a component of a structured parameter. Discharge
    // the unused probe binder, then replay the candidate on arbitrary probes.
    auto zero = b.lambda(b.scalar(b.push(ctx,carrier),a.real_(0)));
    trace.test = b.substitute(test,ctx,[zero]);
    trace.domain = b.normalize(b.defined(trace.test),4096,true);
    if (trace.domain.exhausted || trace.domain.output != b.scalar(ctx,a.boolean(true))) return false;
    BoundTerm[] values, factors;
    uint budget = 128;
    BoundTerm collect(uint j) {
        if (!budget) return BoundTerm.init;
        --budget;
        auto n = node(j);
        if (primitive(j,Op.add)) {
            auto l = collect(n.a), r = collect(n.b);
            if (l == BoundTerm.init || r == BoundTerm.init) return BoundTerm.init;
            return b.distribution(ctx,BoundOp.distributionAdd,[l,r]);
        }
        BoundTerm weight;
        if (primitive(j,Op.mul)) {
            bool left = node(n.a).op == BoundOp.scalar;
            auto factor = node(left ? n.a : n.b);
            if (factor.op != BoundOp.scalar) return BoundTerm.init;
            weight = b.scalar(ctx,a.at(factor.data));
            n = node(left ? n.b : n.a);
        }
        if (n.op != BoundOp.apply || node(n.a).op != BoundOp.variable || node(n.a).data != 0 ||
            node(n.b).op != BoundOp.distributionDirac) return BoundTerm.init;
        auto atom = node(node(n.b).a);
        if (atom.op != BoundOp.scalar) return BoundTerm.init;
        auto x = b.scalar(ctx,a.at(atom.data));
        if (b.type(x) != item) return BoundTerm.init;
        values ~= x;
        factors ~= weight;
        auto point = b.distribution(ctx,BoundOp.distributionDirac,[x]);
        return weight == BoundTerm.init ? point : b.distribution(ctx,BoundOp.distributionScale,[weight,point]);
    }
    trace.kept = collect(branch.b);
    if (trace.kept == BoundTerm.init) return false;
    trace.mass = b.normalize(b.distribution(ctx,BoundOp.distributionMass,[trace.kept]),4096,true);
    import qsym.ir : Number;
    Number mass;
    auto value = b.node(trace.mass.output);
    if (trace.mass.exhausted || value.op != BoundOp.scalar || !b.literalNumber(a.at(value.data),mass) ||
        !mass.re.one || !mass.im.zero) return false;
    auto inner = b.push(ctx,item);
    auto marker = b.distribution(inner,BoundOp.distributionDirac,[b.variable(inner,0)]);
    auto tag = b.lambda(b.distribution(inner,BoundOp.distributionDirac,[marker]));
    auto live = b.distribution(ctx,BoundOp.distributionBind,[trace.kept,tag]);
    auto empty = b.distribution(ctx,BoundOp.distributionZero,[],item);
    auto fault = b.distribution(ctx,BoundOp.distributionDirac,[empty]);
    auto candidate = b.conditional(trace.test,live,fault);
    trace.replay = b.normalize(b.lambda(scoreQuery(b,candidate)),4096,true);
    if (trace.replay.exhausted || trace.replay.output != proof.trace.output) return false;
    proof.choice = trace;
    points = values;
    weights = factors;
    return true;
}
