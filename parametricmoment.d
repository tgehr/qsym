module qsym.parametricmoment;

import qsym.binding : BoundOp;
import qsym.collected : Collected, outcomeType;
import qsym.functional : FunctionResult, FunctionSyntax;
import qsym.ir : Arena, Builtin, Op, Rational, Sort, Term;
import qsym.randomwalkchecked : Walk;
import qsym.report : Report;
import std.conv : text;
@safe:

/// The readout of an inferred law divides the first moment by the
/// non-failure share. Check the complete denominator and both error
/// continuations before replacing the calculation by a proven moment.
private struct Inferred {
    Walk w;
    alias w this;

    uint fn(uint id) { return inside(id,BoundOp.lambda); }
    uint op(uint id, Op name) { return primitive(id,name) ? node(id).a : absent; }
    uint mass(uint id) { return inside(id,BoundOp.distributionMass); }

    uint statistic(uint id) {
        auto q = node(mass(id));
        return q.op == BoundOp.distributionWeight && variable(q.b,0) ? fn(q.a) : absent;
    }

    bool literal(uint id, long n) {
        import qsym.ir : Number;
        auto t = node(id);
        Number v;
        return t.op == BoundOp.scalar && b.literalNumber(a.at(t.data),v) && v.re == Rational(n);
    }

    // Failure indicators may be formed in the natural numbers before
    // exact injection, or directly as reals. Keep the encoding for replay.
    bool injected, swapped, castTest;
    bool readout(uint id) {
        auto test = node(id);
        if (test.op != BoundOp.guard) return false;
        auto error = inside(test.a,BoundOp.defined);
        auto p = statistic(error);
        injected = builtin(p,Builtin.castQR);
        if (injected) {
            foreach (castOp; [Builtin.castQR, Builtin.castZQ, Builtin.castNZ]) {
                if (!builtin(p,castOp)) return false;
                p = node(p).a;
            }
        }
        if (!literal(node(p).b,1) || !variable(mass(op(op(op(p,Op.mask),Op.not_),Op.nonzero)),0))
            return false;
        auto branch = node(test.b);
        auto t = op(branch.a,Op.nonzero);
        if (branch.op != BoundOp.conditional || !failure(branch.c) || !primitive(t,Op.add))
            return false;
        swapped = node(t).b == error;
        auto offset = swapped ? node(t).a : node(t).b;
        if ((!swapped && node(t).a != error) || !literal(offset,-1)) return false;
        castTest = !realLiteral(offset,-1);
        if (castTest && a.at(node(offset).data) != a.castTo(a.integer(-1),Sort.real_)) return false;
        auto value = success(branch.b);
        if (!variable(statistic(statistic(op(value,Op.mul))),0)) return false;
        auto d = op(node(value).b,Op.inv), e = node(d).b;
        return literal(op(d,Op.add),1) && literal(op(e,Op.mul),-1) && node(e).b == error;
    }

    // Extract the density, atom weight and validity predicate from
    // normalized checked inference. Their numerical content is checked
    // separately by the moment rule.
    bool read(uint root, out uint guard, out uint density, out uint atom) {
        uint law, consumer;
        if (!checkedBind(root,law,consumer) || !readout(consumer)) return false;
        auto choice = node(law), domain = node(choice.b), norm = node(domain.b);
        if (choice.op != BoundOp.conditional || !failure(choice.c) ||
            domain.op != BoundOp.guard || norm.op != BoundOp.conditional || !failure(norm.c)) return false;
        guard = choice.a;
        auto m = inside(domain.a,BoundOp.defined), sum = op(norm.a,Op.nonzero);
        auto scaled = node(success(norm.b)), mixture = node(scaled.b);
        if (m == absent || op(sum,Op.add) != m || scaled.op != BoundOp.distributionScale ||
            op(scaled.a,Op.inv) != sum || mixture.op != BoundOp.distributionAdd) return false;
        auto draw = node(mixture.a), extra = node(mixture.b);
        atom = node(sum).b;
        if (extra.op != BoundOp.distributionScale || extra.a != atom || !realLiteral(success(extra.b),0) ||
            draw.op != BoundOp.distributionBind || draw.a != mass(m) || !variable(success(fn(draw.b)),0))
            return false;
        density = weight(draw.a);
        return density != absent;
    }

    uint weight(uint id) {
        auto d = node(id);
        return d.op == BoundOp.distributionWeight && node(d.b).op == BoundOp.distributionLebesgue ?
            fn(d.a) : absent;
    }
}

private struct PowerRay {
    Inferred source;
    alias source this;
    Term parameter, shape;
    Rational rate, factor, base;
    bool integral;
    uint inverse, multiplier;
    bool same(uint id, Term t) { return node(id).op == BoundOp.scalar && node(id).data == t.id; }

    bool support(uint id) {
        auto left = op(id,Op.or_), right = node(id).b;
        auto lower = op(left,Op.and_);
        return realLiteral(op(lower,Op.le),0) && variable(node(lower).b,0) &&
            realLiteral(op(right,Op.lt),0) && variable(node(right).b,0) &&
            same(node(left).b,a.le(a.real_(factor.inverse),parameter));
    }

    bool power(uint id) {
        return builtin(id,Builtin.powerR) && variable(node(id).a,0) &&
            same(node(id).b,a.add(a.real_(-1),shape));
    }

    bool decay(uint id, out Rational r) {
        auto arg = node(id).a, c = node(node(arg).b);
        if (!builtin(id,Builtin.expR) || !variable(op(arg,Op.mul),0) ||
            c.op != BoundOp.scalar || !a.isNumber(a.at(c.data))) return false;
        r = -a.number(a.at(c.data)).re;
        return r > Rational(0) && r.words <= 16;
    }

    bool product(uint id, uint depth = 0) {
        if (depth > 4) return false;
        auto t = node(id);
        if (primitive(id,Op.mul)) return product(t.a,depth+1) && product(t.b,depth+1);
        if (power(id)) return ++powers == 1;
        if (primitive(id,Op.inv) && !inverse) { inverse = id + 1; return true; }
        if (t.op == BoundOp.scalar && !multiplier) { multiplier = id + 1; return true; }
        return rate.zero && decay(id,rate);
    }
    uint powers;

    bool direct() const { return !integral && factor.one && !multiplier; }
    bool rescaled() const {
        return integral && multiplier && base.one && factor == rate && !factor.one &&
            factor.inverse.small;
    }

    bool recognize(uint root) {
        uint valid,density,atom;
        if (!source.read(root,valid,density,atom)) return false;
        auto nonzero = node(node(density).b);
        if (!scalar(nonzero.a,Op.nonzero,Sort.boolean)) return false;
        parameter = a.at(a.view(a.at(node(nonzero.a).data)).a);
        if (a.view(parameter).op != Op.variable || a.sort(parameter) != Sort.real_) return false;
        auto domain = a.le(a.real_(0),parameter);
        if (!same(valid,domain)) {
            auto floor = a.call(Builtin.floorR,[parameter]);
            auto neg = a.mul(a.integer(-1),floor);
            auto whole = a.not_(a.nonzero(a.add(parameter,a.castTo(neg,Sort.real_))));
            if (!same(valid,a.and_(domain,whole))) return false;
            integral = true;
        }
        if (!same(atom,a.castTo(a.mask(a.not_(a.nonzero(parameter)),a.natural_(1)),Sort.real_))) return false;
        auto cover = op(density,Op.mask);
        auto upper = node(op(cover,Op.or_)).b;
        if (!scalar(upper,Op.le,Sort.boolean)) return false;
        auto threshold = a.at(a.view(a.at(node(upper).data)).a);
        if (!a.isNumber(threshold)) return false;
        auto bound = a.number(threshold).re;
        if (bound <= Rational(0) || bound.words > 16) return false;
        factor = bound.inverse;
        shape = factor.one ? parameter : a.mul(a.real_(factor),parameter);
        if (!support(cover) || !primitive(node(density).b,Op.mask) ||
            !product(nonzero.b) || !inverse || !powers || rate.zero) return false;
        auto normalizer = weight(mass(node(inverse-1).a));
        auto raw = node(normalizer).b;
        if (!support(op(normalizer,Op.mask)) || !power(op(raw,Op.mul)) || !decay(node(raw).b,base))
            return false;
        if (!multiplier) return base == rate;
        auto ratio = base / rate;
        return ratio.words <= 16 && same(multiplier-1,a.inv(a.call(Builtin.powerR,[a.real_(ratio),shape])));
    }
}

// The last normalization pass may push the error query through the
// underlying density and duplicate the normalization integral. Preserve
// the compact binding when one of our checked moment rules applies.
package bool preservesMoment(Walk w, uint root) {
    auto p = PowerRay(Inferred(w));
    return p.recognize(root) && (p.direct || p.rescaled);
}

Report parametricMoment(Arena a, ref FunctionSyntax syntax, FunctionResult r, string axis) {
    auto b = r.bindings;
    if (b is null || r.exhausted || r.lowered || r.scalarOnly || !b.integrateContinuous() ||
        outcomeType(r,true) != b.scalarType(Sort.real_)) return Report.init;
    auto p = PowerRay(Inferred(Walk(a,b)));
    if (!p.recognize(r.reduction.output.id)) return Report.init;
    auto i = a.view(p.parameter).value;
    auto vars = syntax.scalar.variables;
    if (i < 0 || i >= vars.length || vars[i].sort != Sort.real_) return Report.init;
    auto x = vars[i].name, v = text("(ξ.real ",i,")");
    auto domain = "0≤" ~ x, failure = x ~ "<0", predicate = "0 ≤ " ~ v;
    if (p.integral) {
        domain ~= "∧" ~ x ~ "=floor(" ~ x ~ ")";
        failure ~= "∨" ~ x ~ "≠floor(" ~ x ~ ")";
        predicate ~= " ∧ " ~ v ~ " = ⌊" ~ v ~ "⌋";
    }
    auto scale = p.factor / p.rate;
    auto point = scale.one ? x : text(x,"·(",scale,")");
    bool direct = p.direct;
    auto m = direct ? text("(",v," * ((",scale," : ℚ) : ℝ))") :
        scale.one ? v : text("(",v," * (",scale,"))");
    auto live = "if " ~ predicate ~ " then ";
    auto literal = live ~ "some (δᵐ " ~ m ~ ") else Distribution.zeroValue";
    auto display = "([" ~ domain ~ "])·δ(" ~ point ~ ")[@axis@]";
    auto law = Collected(display,"ℝ",literal,"1","fun x : ℝ => x","[" ~ domain ~ "]·" ~ point,
        "[" ~ failure ~ "]","[" ~ domain ~ "]");
    auto mean = live ~ m ~ " else 0";
    auto cdf = "(" ~ live ~ "(fun t => if " ~ m ~ " ≤ t then 1 else 0) else (fun _ => 0))";
    auto relation = "Parametric.Observed (errorProbability ξ) (" ~ mean ~ ") " ~ cdf;
    auto report = Report(law,relation,null,null,true);
    report.meanFromLaw = report.symbolicLaw = true;
    if (direct || p.rescaled) {
        import qsym.report : ObservedTerms;
        import qsym.proof : leanConstructor;
        auto c = leanConstructor(a,a.node(a.real_(-p.rate)));
        auto encoding = text(p.injected," ",p.swapped," ",p.castTest," rfl rfl");
        auto proof = direct ?
            text("(Distribution.Parametric.Moment.observed ",v," (",p.rate,") (",scale,") ",
                encoding," _ (Numeric.calculate_sound ξ ",c," (",-p.rate,") rfl))") :
            text("(Distribution.Parametric.Moment.scaled ",v," (",p.factor.inverse,") (",p.rate,") ",encoding,")");
        report.terms = new ObservedTerms(proof,"(reported γ ξ ρ).1.2.2.1","(reported γ ξ ρ).2.2");
    } else {
        // The legacy rule only covers a real indicator with the
        // error on the left. Never route new encodings through it.
        if (p.injected || p.swapped) return Report.init;
        auto shape = p.factor.one ? v : text("(",v," * (",p.factor,"))");
        report.tactic = text("qsym_power_moment ",v," ",shape," (",p.rate,") (",p.base,") ",m," (",predicate,")");
        report.meanTactic = "exact (reported γ ξ ρ).1.2.2.1";
    }
    report.leanMean = mean;
    report.leanError = live ~ "0 else 1";
    return report;
}
