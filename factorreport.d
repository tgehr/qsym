module qsym.factorreport;

import qsym.binding : Bindings, BoundOp, BoundTerm;
import qsym.collected : Collected, checkedCollected, collected, outcomeType;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Builtin, Number, Op, Rational, Sort;
import qsym.product : productCollected;
import qsym.types : TypeId;
import std.algorithm : sort;
import std.array : join;

@safe:

struct FactorReport {
    Collected law;
    string tactic, meanTactic;
}

/// Read a strictly positive closed real as a Lean term. An inverse or root
/// must have an independently justified domain. The exported proof replays
/// these checks on the original expression, before any cancellation.
package string positive(Arena a, Bindings b, uint id, ref uint budget) {
    if (!budget) return null;
    --budget;
    auto t = a.at(id), n = a.view(t);
    if (n.sort != Sort.real_) return null;
    Number x;
    if (b.literalNumber(t,x))
        return x.re > Rational(0) && x.re.words <= 64 ? "(" ~ x.re.toString ~ " : ℝ)" : null;
    if (n.op == Op.builtin) {
        if (n.value == Builtin.pi) return "Real.pi";
        if (n.value == Builtin.expR && b.literalNumber(a.at(n.a),x) && x.re.words <= 64)
            return "Real.exp (" ~ x.re.toString ~ ")";
        if (n.value == Builtin.sqrtR || n.value == Builtin.expR) {
            auto arg = positive(a,b,n.a,budget);
            if (arg.length) return (n.value == Builtin.sqrtR ? "Real.sqrt (" : "Real.exp (") ~ arg ~ ")";
        }
    }
    if (n.op == Op.inv) {
        auto arg = positive(a,b,n.a,budget);
        if (arg.length) return "(" ~ arg ~ ")⁻¹";
    }
    if (n.op == Op.add) {
        // Compare x > k·√r by squaring or x > k·exp(r) by bounding
        // exp(r) at zero. Leave uncertain signs and equality untouched.
        foreach (swap; [false,true]) {
            auto root = a.view(a.at(swap ? n.b : n.a));
            Number k, r;
            if (root.op != Op.mul || !b.literalNumber(a.at(swap ? n.a : n.b),x) ||
                x.re <= Rational(0) || x.re.words > 64) continue;
            auto left = b.literalNumber(a.at(root.a),k);
            if (!left && !b.literalNumber(a.at(root.b),k)) continue;
            root = a.view(a.at(left ? root.b : root.a));
            if (k.re >= Rational(0) || k.re.words > 64 || root.op != Op.builtin ||
                !b.literalNumber(a.at(root.a),r) || r.re.words > 64) continue;
            if (root.value == Builtin.expR && r.re <= Rational(0) &&
                (-k.re < x.re || -k.re == x.re && r.re < Rational(0)))
                return "((" ~ x.re.toString ~ " : ℝ) - (" ~ (-k.re).toString ~
                    " : ℝ) * Real.exp (" ~ r.re.toString ~ "))";
            if (root.value != Builtin.sqrtR || r.re < Rational(0) || k.re*k.re*r.re >= x.re*x.re) continue;
            return "((" ~ x.re.toString ~ " : ℝ) - (" ~ (-k.re).toString ~
                " : ℝ) * Real.sqrt (" ~ r.re.toString ~ "))";
        }
    }
    if (n.op == Op.mul || n.op == Op.add) {
        auto l = positive(a,b,n.a,budget), r = positive(a,b,n.b,budget);
        if (l.length && r.length) return "(" ~ l ~ (n.op == Op.mul ? " * " : " + ") ~ r ~ ")";
    }
    return null;
}

/// A finite measure can have exact rational probabilities even if its
/// evidence is transcendental. Keep that evidence in both certificates.
/// Only a terminal normalization may discard it from the reported weights.
FactorReport factorReport(Arena a, FunctionResult result, bool markers = false) {
    if (outcomeType(result,markers) == TypeId.init) return FactorReport.init;
    auto b = result.bindings, ctx = b.empty();
    uint budget = 512;
    uint[] path, common;
    string[uint] terms;
    bool split(uint id, ref Rational coeff) {
        if (!budget) return false;
        --budget;
        auto t = a.at(id), n = a.view(t);
        if (n.op == Op.mul) return split(n.a,coeff) && split(n.b,coeff);
        Number x;
        if (b.literalNumber(t,x)) {
            if (x.re < Rational(0) || x.re.words > 64) return false;
            coeff = coeff * x.re;
            return coeff.words <= 64;
        }
        if (id !in terms) {
            auto factor = positive(a,b,id,budget);
            if (!factor.length) return false;
            terms[id] = factor;
        }
        path ~= id;
        return true;
    }
    BoundTerm strip(uint id) {
        if (!budget) return BoundTerm.init;
        --budget;
        auto t = b.at(id), n = b.node(t);
        switch (n.op) {
            case BoundOp.distributionZero: return t;
            case BoundOp.distributionDirac:
                if (!path.length) return BoundTerm.init;
                // Compare multisets of scalar node identities. Nested and
                // reordered products represent the same evidence.
                auto factors = path.dup;
                sort(factors);
                if (!common.length) common = factors;
                return factors == common ? t : BoundTerm.init;
            case BoundOp.distributionAdd:
                auto l = strip(n.a), r = strip(n.b);
                if (l == BoundTerm.init || r == BoundTerm.init) return BoundTerm.init;
                return b.distribution(ctx,n.op,[l,r]);
            case BoundOp.distributionScale:
                auto len = path.length;
                scope (exit) path.length = len;
                auto scale = b.node(b.at(n.a)), coeff = Rational(1);
                if (scale.op != BoundOp.scalar || !split(scale.data,coeff)) return BoundTerm.init;
                auto rest = strip(n.b);
                if (rest == BoundTerm.init || coeff.one) return rest;
                return b.distribution(ctx,n.op,[b.scalar(ctx,a.real_(coeff)),rest]);
            default: return BoundTerm.init;
        }
    }
    auto tree = strip(result.reduction.output.id);
    if (tree == BoundTerm.init || !common.length) return FactorReport.init;
    result.reduction.output = tree;
    auto law = markers ? checkedCollected(a,result) : collected(a,result);
    if (!law.literal.length) law = productCollected(a,result,markers);
    if (!law.literal.length || law.mass == "0") return FactorReport.init;
    string[] factors;
    foreach (id; common) factors ~= terms[id];
    auto factor = factors.join(" * ");
    string mass(string q) { return q == "0" ? q : "((" ~ q ~ " : ℝ) * (" ~ factor ~ "))"; }
    law.mass = mass(law.mass);
    law.successMass = mass(law.successMass);
    return FactorReport(law,"qsym_common " ~ law.mass,
                        law.mean.length ? "qsym_common_mean " ~ law.successMass : null);
}

/// Try the structural positivity rules first. For signed exponential
/// sums the whole expression may be positive despite negative summands.
/// Express it as a sum of positive differences.
/// For decreasing exponents, summation by parts uses the running sums of
/// the coefficients. This tests an exact sufficient condition without
/// comparing rounded transcendental values.
package string positiveNormalizer(Arena a, Bindings b, uint id) {
    uint size = 64;
    if (auto structural = positive(a,b,id,size)) return structural;
    struct Entry { Rational exponent, coefficient; }
    Entry[] terms;
    uint budget = 64;
    bool collect(uint t) {
        if (!budget) return false;
        --budget;
        auto n = a.view(a.at(t));
        if (n.op == Op.add) return collect(n.a) && collect(n.b);
        Number x;
        if (b.literalNumber(a.at(t),x) && x.re.words <= 64) {
            terms ~= Entry(Rational(0),x.re);
            return true;
        }
        auto k = Rational(1);
        if (n.op == Op.mul) {
            bool left = b.literalNumber(a.at(n.a),x);
            if ((!left && !b.literalNumber(a.at(n.b),x)) || x.re.words > 64) return false;
            k = x.re;
            n = a.view(a.at(left ? n.b : n.a));
        }
        if (n.op != Op.builtin || n.value != Builtin.expR ||
            !b.literalNumber(a.at(n.a),x) || x.re.words > 64) return false;
        terms ~= Entry(x.re,k);
        return true;
    }
    if (!collect(id) || terms.length < 2) return null;
    sort!((x,y) => x.exponent > y.exponent)(terms);
    string value(Rational x) { return x.zero ? "(1 : ℝ)" : "Real.exp (" ~ x.toString ~ ")"; }
    Rational sum;
    string result;
    foreach (i,t; terms) {
        sum = sum + t.coefficient;
        if (sum.words > 64) return null;
        if (i+1 < terms.length && t.exponent == terms[i+1].exponent) continue;
        if (sum < Rational(0)) return null;
        if (sum.zero) continue;
        auto v = value(t.exponent);
        if (i+1 < terms.length) v = "(" ~ v ~ " - " ~ value(terms[i+1].exponent) ~ ")";
        auto part = "((" ~ sum.toString ~ " : ℝ) * " ~ v ~ ")";
        result = result.length ? "(" ~ result ~ " + " ~ part ~ ")" : part;
    }
    return result;
}
