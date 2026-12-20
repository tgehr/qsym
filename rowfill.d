module qsym.rowfill;

import qsym.binding : BoundOp;
import qsym.collected : Collected;
import qsym.functional : FunctionSyntax;
import qsym.ir : Builtin, Number, Op, Rational, Sort, Term;
import qsym.randomwalkchecked : Walk;
import qsym.report : Report;
import qsym.rowkernel : Coordinate, Fraction, Linear;
import qsym.prefixloop : PrefixLoop;
import std.conv : text;
import qsym.types : TypeKind;

@safe:

// Interpret the recovered single-site kernel. No terminal result shape
// participates in these checks. Register values are functions of the index.
package struct Fill {
    PrefixLoop loop;
    alias loop this;
    bool initial;
    uint radix;
    Fraction probability;
    bool continuous, deterministic;
    string expression, printed, directSeed;
    string pointType;
    TypeKind element;

    // Reconstruct total constructor expressions over parameters and the
    // position. In particular, no row projection can enter the value. The
    // same tree supplies the display and the typed function in the proof.
    private string pointValue(uint id, uint depth, ref FunctionSyntax syntax, bool lean, ref uint fuel) {
        if (id == absent || !fuel) return null;
        --fuel;
        if (depth && position(id,depth)) return "@i@";
        auto v = node(id);
        // Constructor nodes preserve totality and do not read state. Use
        // the checked carrier for the leaf type and the tuple packing.
        if (v.op == BoundOp.unit) return "()";
        // A coercion can wrap a guarded lookup inside the outer guard.
        // This is redundant only for precisely the same seed domain.
        if (!depth && v.op == BoundOp.guard && v.a == seedGuard)
            return pointValue(v.b,depth,syntax,lean,fuel);
        if (v.op == BoundOp.pair) {
            auto x = pointValue(v.a,depth,syntax,lean,fuel);
            auto y = pointValue(v.b,depth,syntax,lean,fuel);
            if (!x.length || !y.length) return null;
            if (!lean && y[0] == '(' && y[$-1] == ')') {
                y = y[1..$-1];
                if (y.length && y[$-1] == ',') y = y[0..$-1];
            }
            return text("(",x,",",y,")");
        }
        if (v.op == BoundOp.vectorCons || v.op == BoundOp.vectorNil) {
            import std.array : join;
            string[] entries;
            while (v.op == BoundOp.vectorCons) {
                auto x = pointValue(v.a,depth,syntax,lean,fuel);
                if (!x.length) return null;
                entries ~= x;
                v = node(v.b);
            }
            if (v.op != BoundOp.vectorNil) return null;
            if (lean) return "![" ~ entries.join(",") ~ "]";
            return "(" ~ entries.join(",") ~ (entries.length == 1 ? ",)" : ")");
        }
        if (v.op == BoundOp.scalar) {
            auto t = a.at(v.data), head = a.view(t);
            if (head.op == Op.boolLit)
                return lean ? (head.value ? "true" : "false") : (head.value ? "1" : "0");
            Number k;
            if (head.sort != Sort.complex && b.literalNumber(t,k)) return k.re.toString;
            if (head.op != Op.variable || head.value < 0 || head.value >= syntax.scalar.variables.length)
                return null;
            auto param = syntax.scalar.variables[head.value];
            if (param.sort != head.sort || (head.sort != Sort.natural && head.sort != Sort.integer &&
                head.sort != Sort.rational && head.sort != Sort.real_)) return null;
            auto accessor = head.sort == Sort.natural ? "natural" : head.sort == Sort.integer ? "integer" :
                head.sort == Sort.rational ? "rational" : "real";
            return lean ? text("(ξ.",accessor," ",head.value,")") : param.name;
        }
        if (v.op != BoundOp.primitive) return null;
        auto x = pointValue(v.a,depth,syntax,lean,fuel);
        if (!x.length) return null;
        if (builtin(id,Builtin.castNZ) || builtin(id,Builtin.castZQ) || builtin(id,Builtin.castQR)) {
            if (!lean) return x;
            auto src = builtin(id,Builtin.castNZ) ? "ℕ" : builtin(id,Builtin.castZQ) ? "ℤ" : "ℚ";
            auto dst = src == "ℕ" ? "ℤ" : src == "ℤ" ? "ℚ" : "ℝ";
            return text("((",x," : ",src,") : ",dst,")");
        }
        auto add = primitive(id,Op.add) || builtin(id,Builtin.addN) || builtin(id,Builtin.addZ) || builtin(id,Builtin.addQ);
        auto mul = primitive(id,Op.mul) || builtin(id,Builtin.mulN) || builtin(id,Builtin.mulZ) || builtin(id,Builtin.mulQ);
        if (!add && !mul && !builtin(id,Builtin.powNN)) return null;
        auto y = pointValue(v.b,depth,syntax,lean,fuel);
        if (!y.length) return null;
        auto op = add ? "+" : mul ? (lean ? "*" : "·") : "^";
        return "(" ~ x ~ op ~ y ~ ")";
    }

    Fraction lower, upper, height;

    bool branch(uint id, bool valueOnHit, out Rational weight) {
        auto scale = node(id);
        Number value;
        PrefixLoop.Stored stored;
        if (scale.op != BoundOp.distributionScale || node(scale.a).op != BoundOp.scalar ||
            !b.literalNumber(a.at(node(scale.a).data),value) || value.re < Rational(0) ||
            !advance(scale.b,0,stored) || stored.value != absent || stored.unit != valueOnHit) return false;
        weight = value.re;
        return true;
    }

    bool factors(uint id, uint root) {
        auto split = node(id);
        if (split.op == BoundOp.distributionAdd && !carried) {
            Rational q,p;
            if (!branch(split.a,false,q) || !branch(split.b,true,p) || !(q+p).one)
                return false;
            probability = Fraction.of(Linear(p));
            return true;
        }
        uint draw, next, source, body;
        PrefixLoop.Stored stored;
        if (!checkedBind(id,draw,next) || !advance(next,2,stored) || !variable(stored.value,1)) return false;
        // A checked identity bind consumes no randomness of its own.
        if (checkedBind(draw,source,body) && variable(success(body),0)) draw = source;
        auto c = Coordinate(w,count);
        if (a.isNumber(count)) c.bound = a.number(count).re;
        auto fresh = b.freshScalarIndex(root);
        c.index = a.variable(Sort.natural,fresh);
        Term register;
        if (carried) {
            auto start = a.natural_(seed);
            if (geometric) {
                c.radix = step;
                c.power = a.variable(Sort.natural,fresh+1);
                register = a.call(Builtin.mulN,[start,c.power]);
            } else {
                auto delta = a.call(Builtin.mulN,[c.index,a.natural_(step)]);
                register = a.call(Builtin.addN,[start,delta]);
            }
        }
        // Resolve checked lets and all guards in their actual scopes.
        // The state is behind every local binder, including error markers.
        c.project = (uint x, uint depth) {
            if (position(x,depth)) return c.index;
            if (carried && slot(x,depth,!rowLast)) return register;
            return Term.init;
        };
        Term[] locals;
        if (!c.resolve(draw,locals) || !c.bit(draw,locals,probability)) return false;
        radix = c.radix;
        return true;
    }

    // Optional compact views of a validated transition.
    bool compact(uint root, ref FunctionSyntax syntax) {
        auto bitSeed = boolean(initialValue,true) || boolean(initialValue,false);
        initial = boolean(initialValue,true);
        auto draw = node(transition);
        if (bitSeed && (draw.op == BoundOp.distributionAdd || draw.op == BoundOp.distributionBind))
            return factors(transition,root);
        if (carried) return false;

        // The overwrite invariant needs a total initializer. Recover it
        // independently of the new value. A masked coercion in the seed
        // uses the same guard as the outer lookup.
        auto seedNode = node(initialValue);
        uint fuel=512;
        if (primitive(initialValue,Op.mask) && literal(seedNode.b,1)) {
            auto inner = node(seedNode.a);
            if (inner.op != BoundOp.guard || inner.a != seedGuard ||
                (!boolean(inner.b,true) && !boolean(inner.b,false))) return false;
            initial = boolean(inner.b,true);
        } else {
            directSeed = pointValue(initialValue,0,syntax,true,fuel);
            if (!directSeed.length) return false;
        }
        PrefixLoop.Stored stored;
        if (draw.op != BoundOp.distributionBind) {
            if (!advance(transition,0,stored)) return false;
            auto ty = b.type(b.at(initialValue));
            element = b.typePool.view(ty).kind;
            pointType = "(Binding.Ty.denote " ~ b.leanType(ty) ~ ")";
            deterministic = true;
            if (stored.value == absent) {
                if (element == TypeKind.boolean) expression = stored.unit ? "true" : "false";
                else if (!stored.unit) expression = "0";
                else return false;
                printed = stored.unit ? "1" : "0";
            } else {
                expression = pointValue(stored.value,1,syntax,true,fuel);
                printed = pointValue(stored.value,1,syntax,false,fuel);
            }
            return expression.length && printed.length;
        }
        if (!advance(inside(draw.b,BoundOp.lambda),1,stored) || !variable(stored.value,1)) return false;
        auto c = Coordinate(w,count);
        c.index = a.variable(Sort.natural,b.freshScalarIndex(root));
        if (a.isNumber(count)) c.bound = a.number(count).re;
        c.project = (uint x, uint depth) => position(x,depth) ? c.index : Term.init;
        if (!c.intervalFactor(draw.a,null,lower,upper,height) || c.radix) return false;
        continuous = true;
        return true;
    }
}

package Report fillLaw(Fill fill, ref FunctionSyntax syntax, string axis, bool normalize, string n, string N) {
    auto w = fill.w;
    auto i = "i";
    bool taken() {
        if (i == axis) return true;
        foreach (v; syntax.scalar.variables) if (v.name == i) return true;
        return false;
    }
    while (taken()) i = i == "i" ? "j" : i ~ "_";
    auto p = fill.probability, radix = fill.radix;
    auto size = w.a.view(fill.count).arity ? "(" ~ n ~ ")" : n;
    auto prob = p.render(i,size,false,radix);
    auto lean = p.render("(i : ℝ)","((" ~ N ~ " : ℕ) : ℝ)",true,radix);
    auto miss = "(1-" ~ prob ~ ")";
    if (p.top.constant && p.bottom.constant) {
        auto value = p.top.base/p.bottom.base;
        prob = value.toString;
        miss = (Rational(1)-value).toString;
    } else if (p.bottom.unit && !p.top.index.zero && (!p.top.base.zero || !p.top.length.zero)) {
        prob = "(" ~ prob ~ ")";
        miss = "(1-" ~ prob ~ ")";
    }
    auto factors = "∏(" ~ i ~ "<" ~ n ~ "). ";
    auto item = "[@axis@[" ~ i ~ "]]";
    auto display = factors ~ "(" ~ miss ~ "·δ(0)" ~ item ~ "+" ~ prob ~ "·δ(1)" ~ item ~ ")";
    auto x = axis ~ "[" ~ i ~ "]";
    enum ns = "Distribution.IndependentProduct.";
    auto probability = "(fun i : ℕ => " ~ lean ~ ")";
    auto literal = ns ~ "independent " ~ N ~ " (" ~ ns ~ "coins " ~ probability ~ ") " ~ ns ~ "row";
    auto law = Collected(display,ns ~ "Row",literal,"1",null,null,"0","1");
    auto mass = miss == prob ? "(" ~ prob ~ ")^" ~ size :
        factors ~ "(" ~ miss ~ "·[" ~ x ~ "=0]+" ~ prob ~ "·[" ~ x ~ "=1])";
    law.latticePMF = "[" ~ axis ~ ".length=" ~ n ~ "]·" ~ mass;
    auto tactic = (fill.carried ? "qsym_fill_register " : "qsym_fill_product ") ~ N ~ " " ~
        probability ~ text(" ",fill.initial);
    if (fill.carried) {
        auto update = fill.geometric ? text(" * ",fill.step,"^i") : text(" + i * ",fill.step);
        tactic ~= text(" (fun i : ℕ => ",fill.seed,update,") ",fill.rowLast);
    }
    auto result = Report(law,normalize ? "Normalized" : "TotalEq",tactic,null,true);
    result.symbolicLaw = !w.a.isNumber(fill.count);
    result.indexedMean(n,N,i,prob,probability);
    return result;
}
