module qsym.rowkernel;

import qsym.binding : BoundOp;
import qsym.collected : Collected;
import qsym.functional : FunctionSyntax;
import qsym.ir : Builtin, Op, Rational, Sort, Term;
import qsym.randomwalkchecked : Walk;
import qsym.report : Report;
import qsym.rowdensity : rowDensity;
import std.conv : text;
import std.string : replace, startsWith;

@safe:

// One positive basis can be bounded independently of the visit count.
// Preserve a nested exponent symbolically at any observation size.
package struct PowerBasis {
    uint base, degree;
    bool next;
}

// Arithmetic in the coordinate and length of a product. Checking endpoints
// of the interval 0 ≤ i ≤ n-1 is exact for an affine form. In particular
// n ≥ 1 holds inside a step, even when the original length may be zero.
package struct Linear {
    // An optional fourth coordinate stands for b^i with b ≥ 1. Treat
    // it independently of the visit count when validating a guard.
    Rational base, index, length, power;
    bool constant() const { return index.zero && length.zero && power.zero; }
    bool unit() const { return constant && base.one; }
    bool zero() const { return constant && base.zero; }
    Linear scale(Rational r) const { return Linear(base*r,index*r,length*r,power*r); }
    Linear plus(Linear v) const { return Linear(base+v.base,index+v.index,length+v.length,power+v.power); }
    bool times(Linear v, out Linear result) {
        if (constant) result = v.scale(base);
        else if (v.constant) result = scale(v.base);
        else return false;
        return true;
    }
    bool nonnegative(Rational bound, bool strict=false) const {
        if (power < Rational(0)) return false;
        auto slope = index < Rational(0) ? index : Rational(0);
        auto growth = length + slope;
        if (bound.zero && growth < Rational(0)) return false;
        auto minimum = base + power - slope + growth*(bound.zero ? Rational(1) : bound);
        return strict ? minimum > Rational(0) : minimum >= Rational(0);
    }
    string render(string i, string n, bool lean, bool group=false, PowerBasis radix=PowerBasis.init) const {
        string s;
        bool sum;
        void add(Rational c,string atom) {
            if (c.zero) return;
            if (s.length) sum = true;
            if (c < Rational(0)) {
                s ~= "-"; c = -c;
            } else if (s.length) s ~= "+";
            if (!atom.length || !c.one) {
                s ~= c.integral ? c.toString : "(" ~ c.toString ~ ")";
                if (atom.length) s ~= lean ? "*" : "·";
            }
            s ~= atom;
        }
        add(length,n);
        add(index,i);
        bool multiple;
        if (!power.zero) {
            assert(radix.base);
            auto r = Rational(radix.base);
            auto b = lean ? text("(",radix.base," : ℝ)") : text(radix.base);
            auto position = lean ? "i" : i;
            // A multiplication before the draw advances the exponent.
            bool shifted = !radix.degree && (power/r).integral;
            auto coefficient = shifted ? power/r : power;
            auto exponent = shifted || radix.next ? "(" ~ position ~ "+1)" : position;
            if (radix.degree) exponent = text("(",radix.degree,"^",exponent,")");
            multiple = !coefficient.one;
            add(coefficient,b ~ "^" ~ exponent);
        }
        add(base,null);
        if (!s.length) return "0";
        return group && (sum || multiple || s.startsWith("-") || (!index.zero && !index.one) || (!length.zero && !length.one)) ? "(" ~ s ~ ")" : s;
    }
}

// Keep a positive denominator throughout. Refuse nonlinear products and
// partial operations that cannot be justified on every visited coordinate.
package struct Fraction {
    Linear top, bottom;
    static Fraction of(Linear x) { return Fraction(x,Linear(Rational(1))); }
    bool plus(Fraction y, out Fraction r) {
        if (bottom == y.bottom) {
            r = Fraction(top.plus(y.top),bottom);
            return true;
        }
        Linear l, h;
        if (!top.times(y.bottom,l) || !y.top.times(bottom,h) || !bottom.times(y.bottom,r.bottom)) return false;
        r.top = l.plus(h);
        return true;
    }
    bool times(Fraction y, out Fraction r) {
        // Cancel only against denominators already proved strictly positive.
        if (top == y.bottom) r = Fraction(y.top,bottom);
        else if (y.top == bottom) r = Fraction(top,y.bottom);
        else return top.times(y.top,r.top) && bottom.times(y.bottom,r.bottom);
        return true;
    }
    bool difference(Fraction y, out Fraction r) {
        y.top = y.top.scale(Rational(-1));
        return plus(y,r);
    }
    string render(string i, string n, bool lean, PowerBasis radix=PowerBasis.init) {
        if (top == bottom) return "1";
        if (top.zero) return "0";
        auto numerator = top.render(i,n,lean,!bottom.unit,radix);
        if (bottom.unit) return numerator;
        return numerator ~ "/" ~ bottom.render(i,n,lean,true,radix);
    }

    // This is used only on the visited domain, where the denominator
    // is strictly positive. No condition on an empty product is needed.
    Fraction reduceConstant() {
        if (bottom.constant) return this;
        auto factor = !bottom.index.zero ? top.index / bottom.index :
            !bottom.length.zero ? top.length / bottom.length : top.power / bottom.power;
        return top == bottom.scale(factor) ? of(Linear(factor)) : this;
    }

    // Shared observation of a complementary pair of point weights.
    string coin(string i, string size, PowerBasis radix, out string prob, out string miss) {
        prob = render(i,size,false,radix);
        miss = "(1-" ~ prob ~ ")";
        if (top.constant && bottom.constant) {
            auto value = top.base/bottom.base;
            prob = value.toString;
            miss = (Rational(1)-value).toString;
        } else if (bottom.unit && !top.index.zero && (!top.base.zero || !top.length.zero)) {
            prob = "(" ~ prob ~ ")";
            miss = "(1-" ~ prob ~ ")";
        }
        auto item = "[@axis@[" ~ i ~ "]]";
        if (prob == "1") return "δ(1)" ~ item;
        return "(" ~ miss ~ "·δ(0)" ~ item ~ "+" ~ prob ~ "·δ(1)" ~ item ~ ")";
    }
}

package struct Coordinate {
    Walk w;
    alias w this;
    Term count;
    Rational bound;
    uint fuel = 768;
    PowerBasis radix;
    Term delegate(uint id, uint depth) @safe project;

    // Read only scalars in the local environment. In the outer callback,
    // the position projection is the only permitted use of the buffer.
    Term read(uint id, Term[] locals, bool position=false) {
        if (!fuel || id == absent) return Term.init;
        --fuel;
        auto v = node(id);
        if (v.op == BoundOp.scalar) return a.at(v.data);
        if (project !is null) {
            auto t = project(id,cast(uint)locals.length);
            if (t != Term.init) return t;
        }
        if (position && v.op == BoundOp.first && variable(v.a,0)) return locals[0];
        if (!position && v.op == BoundOp.variable && v.data < locals.length) return locals[v.data];
        if (v.op == BoundOp.guard && !position && guard(v.a,locals)) return read(v.b,locals);
        if (v.op != BoundOp.primitive || v.c != absent) return Term.init;
        Term[] args;
        foreach (x; [v.a,v.b]) if (x != absent) {
            auto y = read(x,locals,position);
            if (y == Term.init) return Term.init;
            args ~= y;
        }
        return a.viewRebuild(a.at(v.data),args,true);
    }

    Term index;
    bool number(Term t, out Fraction result) {
        if (t == Term.init || !fuel) return false;
        --fuel;
        if (a.isNumber(t)) {
            auto r = a.number(t);
            if (!r.im.zero || r.words > 64) return false;
            result = Fraction.of(Linear(r.re));
            return true;
        }
        if (t == index || t == count) {
            Linear l;
            if (t == index) l.index = Rational(1);
            else l.length = Rational(1);
            result = Fraction.of(l);
            return true;
        }
        auto u = a.view(t);
        if (!u.arity) return false;
        auto code = u.op == Op.builtin ? cast(Builtin)u.value : Builtin.invalid;
        Fraction x,y;
        if (!number(a.at(u.a),x)) return false;
        if (code == Builtin.castNZ || code == Builtin.castZQ || code == Builtin.castQR) {
            result = x;
            return true;
        }
        if (u.op == Op.inv || code == Builtin.invQ) {
            if (!x.top.nonnegative(bound,true)) return false;
            result = Fraction(x.bottom,x.top);
            return true;
        }
        if (u.arity != 2) return false;
        if (code == Builtin.powQN && a.at(u.b) == index &&
            x.top.constant && x.bottom.unit && x.top.base > Rational(0)) {
            auto inv = Rational(1) / x.top.base;
            if (!inv.small || !inv.integral || inv.integer < 2 || inv.integer > uint.max) return false;
            auto basis = PowerBasis(cast(uint)inv.integer);
            if (radix.base && radix != basis) return false;
            radix = basis;
            result = Fraction(Linear(Rational(1)),Linear(Rational(0),Rational(0),Rational(0),Rational(1)));
            return true;
        }
        if (code == Builtin.powNN) {
            if (!x.bottom.unit || !x.top.constant || !x.top.base.small ||
                x.top.base.integer < 1 || x.top.base.integer > uint.max) return false;
            auto basis = PowerBasis(cast(uint)x.top.base.integer);
            auto exponent = a.at(u.b);
            auto inner = a.view(exponent);
            if (inner.op == Op.builtin && inner.value == Builtin.powNN) {
                Fraction degree;
                if (!number(a.at(inner.a),degree) || !degree.bottom.unit || !degree.top.constant ||
                    !degree.top.base.small || degree.top.base.integer < 1 ||
                    degree.top.base.integer > uint.max) return false;
                basis.degree = cast(uint)degree.top.base.integer;
                exponent = a.at(inner.b);
            }
            if (!number(exponent,y) || !y.bottom.unit || !y.top.index.one ||
                !y.top.length.zero || !y.top.power.zero || !(y.top.base.zero || y.top.base.one)) return false;
            basis.next = basis.degree && y.top.base.one;
            if (radix.base && radix != basis) return false;
            radix = basis;
            Linear l;
            l.power = !basis.degree && y.top.base.one ? x.top.base : Rational(1);
            result = Fraction.of(l);
            return true;
        }
        if (!number(a.at(u.b),y)) return false;
        if (u.op == Op.add || code == Builtin.addN || code == Builtin.addZ || code == Builtin.addQ)
            return x.plus(y,result);
        if (u.op == Op.mul || code == Builtin.mulN || code == Builtin.mulZ || code == Builtin.mulQ)
            return x.times(y,result);
        if (code == Builtin.subN) return x.difference(y,result) && result.top.nonnegative(bound);
        return false;
    }

    bool test(Term t, bool truth=true) {
        if (t == Term.init || !fuel) return false;
        --fuel;
        if (t == a.boolean(truth)) return true;
        auto u = a.view(t);
        if (u.op == Op.not_) return test(a.at(u.a),!truth);
        if (u.op == Op.and_ && truth || u.op == Op.or_ && !truth)
            return test(a.at(u.a),truth) && test(a.at(u.b),truth);
        auto code = u.op == Op.builtin ? cast(Builtin)u.value : Builtin.invalid;
        Fraction x,y,r;
        if (!u.arity || !number(a.at(u.a),x)) return false;
        if (u.op == Op.nonzero || code == Builtin.nonzeroZ || code == Builtin.nonzeroN || code == Builtin.nonzeroQ)
            return truth ? x.top.nonnegative(bound,true) || x.top.scale(Rational(-1)).nonnegative(bound,true) :
                x.top.zero;
        bool strict = u.op == Op.lt || code == Builtin.ltZ || code == Builtin.ltN || code == Builtin.ltQ;
        if (!strict && u.op != Op.le && code != Builtin.leZ && code != Builtin.leN && code != Builtin.leQ)
            return false;
        if (!number(a.at(u.b),y)) return false;
        return (truth ? y.difference(x,r) : x.difference(y,r)) && r.top.nonnegative(bound,truth == strict);
    }

    // Resolve checked lets by substitution, never by dropping a failure
    // branch. Success markers are not values and cannot enter a weight.
    bool guard(uint condition, Term[] locals) {
        if (node(condition).op == BoundOp.defined) {
            Fraction defined;
            return number(read(node(condition).a,locals),defined);
        }
        return test(read(condition,locals));
    }
    bool resolve(ref uint draw, ref Term[] locals) {
        while (fuel) {
            --fuel;
            auto term = node(draw);
            uint source, continuation;
            if (term.op == BoundOp.conditional && failure(term.c)) {
                if (!guard(term.a,locals)) return false;
                draw = term.b;
            } else if (term.op == BoundOp.conditional && failure(term.b)) {
                if (!test(read(term.a,locals),false)) return false;
                draw = term.c;
            } else if (term.op == BoundOp.guard) {
                if (!guard(term.a,locals)) return false;
                draw = term.b;
            } else if (checkedBind(draw,source,continuation)) {
                auto sub = locals;
                if (!resolve(source,sub)) return false;
                auto scalar = read(success(source),sub);
                Fraction value;
                if (!number(scalar,value)) return false;
                locals = [scalar,Term.init] ~ locals;
                draw = continuation;
            } else return true;
        }
        return false;
    }

    // Decode a density with bounded support. Its height must integrate
    // to one for every position. A zero-width point law needs a different
    // witness and must never be silently discarded.
    bool interval(uint draw, Term[] locals, out Fraction lo, out Fraction hi, out Fraction height) {
        auto bind = node(draw);
        if (!b.integrateContinuous() || bind.op != BoundOp.distributionBind ||
            !variable(success(inside(bind.b,BoundOp.lambda)),0)) return false;
        return intervalFactor(bind.a,locals,lo,hi,height);
    }

    bool intervalFactor(uint source, Term[] locals, out Fraction lo, out Fraction hi, out Fraction height) {
        if (!b.integrateContinuous()) return false;
        auto density = node(source);
        if (density.op == BoundOp.conditional) {
            if (!test(read(density.a,locals),false)) return false;
            density = node(density.c);
        }
        if (density.op != BoundOp.distributionWeight || node(density.b).op != BoundOp.distributionLebesgue)
            return false;
        auto env = [Term.init] ~ locals;
        auto body = inside(density.a,BoundOp.lambda);
        // A conditional rational weight may be cast after the mask, with
        // an extra domain guard on the real integration variable.
        if (node(body).op == BoundOp.guard) {
            auto check = node(body).a, disj = node(check);
            if (!primitive(check,Op.or_) || !primitive(disj.a,Op.nonzero) ||
                !variable(node(disj.a).a,0) || !guard(disj.b,env)) return false;
            body = node(body).b;
        }
        if (builtin(body,Builtin.castQR)) body = node(body).a;
        if (builtin(body,Builtin.castZQ)) body = node(body).a;
        if (builtin(body,Builtin.castNZ)) body = node(body).a;
        auto mask = node(body);
        if (!primitive(body,Op.mask) || !primitive(mask.a,Op.and_)) return false;
        auto limits = node(mask.a);
        if (!primitive(limits.a,Op.le) || !primitive(limits.b,Op.le)) return false;
        auto lower = node(limits.a), upper = node(limits.b);
        if (variable(lower.a,0)) { auto swap = lower; lower = upper; upper = swap; }
        Fraction width, mass;
        return variable(lower.b,0) && variable(upper.a,0) &&
            number(read(lower.a,env),lo) && number(read(upper.b,env),hi) && number(read(mask.b,env),height) &&
            hi.difference(lo,width) && width.top.nonnegative(bound,true) &&
            width.times(height,mass) && mass.top == mass.bottom;
    }

    bool bit(uint draw, Term[] locals, out Fraction probability) {
        auto both = node(draw);
        if (both.op != BoundOp.distributionAdd) return false;
        auto l = node(both.a), r = node(both.b);
        if (l.op != BoundOp.distributionScale || r.op != BoundOp.distributionScale) return false;
        if (!boolean(success(l.b),false) || !boolean(success(r.b),true)) return false;
        Fraction other, total;
        return number(read(r.a,locals),probability) && number(read(l.a,locals),other) &&
            probability.top.nonnegative(bound) && other.top.nonnegative(bound) &&
            probability.plus(other,total) && total.top == total.bottom;
    }
}

package Report coordinateLaw(Walk w, uint root, uint draw, Term count, ref FunctionSyntax syntax, string axis,
                             string n, string N, bool checked, bool normalize) {
    import qsym.simplify : simplify;
    auto c = Coordinate(w,count);
    if (w.a.isNumber(count)) c.bound = w.a.number(count).re;
    string i = "i";
    bool taken() {
        if (axis == i) return true;
        foreach (v; syntax.scalar.variables) if (v.name == i) return true;
        return false;
    }
    while (taken()) i = i == "i" ? "j" : i ~ "_";
    c.index = w.a.variable(Sort.natural,w.b.freshScalarIndex(root));
    auto call = w.node(draw);
    Term[] locals;
    if (call.op == BoundOp.apply) {
        auto t = c.read(call.b,[c.index],true);
        if (t == Term.init || w.a.sort(t) != Sort.natural) return Report.init;
        auto arg = simplify(w.a,t);
        Fraction value;
        if (arg.exhausted || !c.number(arg.output,value)) return Report.init;
        locals = [arg.output];
        draw = w.inside(call.a,BoundOp.lambda);
    }
    if (draw == w.absent) return Report.init;
    auto source = draw;
    auto arguments = locals;
    enum ns = "Distribution.IndependentProduct.";
    auto factors = "∏(" ~ i ~ "<" ~ n ~ "). ";
    auto item = "[@axis@[" ~ i ~ "]]";
    string display, kernel, tactic, carrier, view, pmf, element, probability;
    string bounds, lower, upper;
    if (checked && !c.resolve(draw,locals)) return Report.init;
    auto size = w.a.isNumber(count) || w.a.view(count).arity == 0 ? n : "(" ~ n ~ ")";
    // Type arithmetic bounds before the coercion (notably Nat.div).
    auto realCount = w.a.view(count).arity ? "(" ~ N ~ " : ℕ)" : N;
    string realTerm(Fraction x) { return x.render("(i : ℝ)","(" ~ realCount ~ " : ℝ)",true,c.radix); }
    Fraction lo, hi, height;
    if (checked && c.interval(draw,locals,lo,hi,height)) {
        height = height.reduceConstant();
        auto L = realTerm(lo), H = realTerm(hi);
        kernel = "(fun i : ℕ => " ~ ns ~ "realFactor (Distribution.Uniform.pdf (" ~ L ~ ") (" ~ H ~ ")))";
        carrier = ns ~ "RealRow";
        view = ns ~ "realRow";
        bounds = N ~ " (fun i : ℕ => " ~ L ~ ") (fun i : ℕ => " ~ H ~ ")";
        lower = L;
        upper = H;
        tactic = "qsym_uniform_indexed " ~ bounds;
        Fraction avg;
        if (lo.plus(hi,avg)) {
            avg.top = avg.top.scale(Rational(1)/Rational(2));
            element = avg.render(i,size,false,c.radix);
        } else element = "(" ~ lo.render(i,size,false,c.radix) ~ "+" ~ hi.render(i,size,false,c.radix) ~ ")/2";
        auto x = "@axis@[" ~ i ~ "]";
        auto pdf = "[" ~ lo.render(i,size,false,c.radix) ~ "≤" ~ x ~ "∧" ~ x ~ "≤" ~ hi.render(i,size,false,c.radix) ~ "]";
        if (height.top != height.bottom) {
            auto h = height.top.constant && height.bottom.unit ?
                height.top.base.toString : height.render(i,size,false,c.radix);
            pdf = "(" ~ pdf ~ "·(" ~ h ~ "))";
        }
        display = factors ~ "(" ~ pdf ~ "·λ[" ~ x ~ "])";
    } else if (checked) {
        Fraction p;
        if (!c.bit(draw,locals,p)) return Report.init;
        // Keep successive reciprocal powers in the denominator so that
        // the regular exponent shift applies to q⁻¹ · q⁻ⁱ as well.
        if (c.radix.base && !c.radix.degree && p.top.constant &&
            (p.top.base * Rational(c.radix.base)).one && p.bottom.power.one &&
            p.bottom.base.zero && p.bottom.index.zero && p.bottom.length.zero) {
            p.top.base = Rational(1);
            p.bottom.power = Rational(c.radix.base);
        }
        auto P = realTerm(p);
        auto shown = p.render(i,size,false,c.radix);
        probability = "(fun i : ℕ => " ~ P ~ ")";
        element = shown;
        kernel = "(fun i : ℕ => " ~ ns ~ "two (1-(" ~ P ~ ")) (" ~ P ~ ") false true)";
        carrier = ns ~ "Row";
        view = ns ~ "row";
        tactic = "qsym_indexed_product " ~ N ~ " " ~ probability;
        auto miss = "(1-" ~ shown ~ ")";
        if (p.bottom.unit && !p.top.constant && !p.top.index.zero &&
            (!p.top.base.zero || !p.top.length.zero)) {
            shown = "(" ~ shown ~ ")";
            miss = "(1-" ~ shown ~ ")";
        }
        Fraction complement;
        if (Fraction.of(Linear(Rational(1))).difference(p,complement)) {
            auto expanded = complement.render(i,size,false,c.radix);
            if (!complement.bottom.unit && expanded.length < miss.length) miss = expanded;
        }
        display = factors ~ "(" ~ miss ~ "·δ(0)" ~ item ~ "+" ~ shown ~ "·δ(1)" ~ item ~ ")";
        auto x = axis ~ "[" ~ i ~ "]";
        pmf = "[" ~ axis ~ ".length=" ~ n ~ "]·" ~ factors ~ "(" ~ miss ~ "·[" ~ x ~ "=0]+" ~
            shown ~ "·[" ~ x ~ "=1])";
    } else {
        auto law = rowDensity(w.a,w.b,draw);
        if (!law.kernel.length) return Report.init;
        kernel = law.kernel;
        carrier = ns ~ "RealRow";
        view = ns ~ "realRow";
        tactic = law.tactic.replace("@N@",N);
        import qsym.uniformreport : interval, Interval;
        Interval x;
        if (interval(w.a,w.b,draw,x)) {
            lower = x.lo.toString;
            upper = x.hi.toString;
            element = ((x.lo+x.hi)/Rational(2)).toString;
            bounds = text(N," (fun _ : ℕ => (",lower," : ℝ)) (fun _ : ℕ => (",upper," : ℝ))");
        }
        display = factors ~ "(" ~ law.display.replace("@axis@","@axis@[" ~ i ~ "]") ~ ")";
    }
    auto law = Collected(display,carrier,text(ns,"independent ",N," ",kernel," ",view),"1",null,null,"0","1");
    law.latticePMF = pmf;
    auto report = Report(law,normalize ? "Normalized" : "TotalEq",tactic,null,true);
    report.symbolicLaw = !w.a.isNumber(count);
    if (bounds.length) {
        probability = text("(fun i : ℕ => (((",lower," : ℝ) + (",upper," : ℝ))/2))");
        auto proof = ns ~ "real_coordinate " ~ bounds ~ " (by qsym_uniform_bounds) i";
        if (checked) {
            if (normalize) proof = ns ~ "moment_mean (" ~ ns ~ "real_mass " ~ bounds ~
                " (by qsym_uniform_bounds)) (" ~ proof ~ ")";
            report.meanTactic = "have rows : (answer γ).evalDirect ξ ρ = " ~ ns ~ "independent " ~ N ~
                " " ~ kernel ~ "\n      (fun xs => Distribution.Presentation.dirac (" ~ ns ~ "realRow xs)) := by\n" ~
                "    unfold answer\n    " ~ tactic ~ "\n  rw [sourceSound γ ξ ρ, " ~ ns ~
                "real_success " ~ bounds ~ " rows]\n  exact " ~ proof;
        } else report.meanTactic = "exact " ~ proof;
    }
    if (element.length) report.indexedMean(n,N,i,element,probability);
    import qsym.stageproof : stagedKernel;
    stagedKernel(report,c,source,arguments,n,N,i,checked,normalize);
    if (report.terms is null) return Report.init;
    return report;
}
