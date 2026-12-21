module qsym.gaussianinterval;

import qsym.binding : BoundOp;
import qsym.collected : Collected, outcomeType;
import qsym.functional : FunctionResult;
import qsym.gaussianreport : Gaussian, weight, markedSample;
import qsym.ir : Arena, Op, Builtin, Rational, Sort;
import qsym.orbit : Reader;
import qsym.report : Report;
import std.conv : text;

@safe:

// Read a chain of observations that return the source coordinate. Their
// conjunction is a single interval even when a bound is repeated.
private struct Window {
    Reader r;
    Rational lo, hi;
    bool lower, upper;
    uint fuel = 64;
    bool constrain(uint i) {
        if (!fuel) return false;
        --fuel;
        auto p = r.node(i);
        if (p.op != BoundOp.primitive) return false;
        auto op = r.a.view(r.a.at(p.data)).op;
        if (op == Op.and_) return constrain(p.a) && constrain(p.b);
        if (op != Op.le) return false;
        Rational v;
        if (r.local(p.a) && r.constant(p.b,v)) {
            if (!upper || v < hi) hi = v;
            upper = true;
        } else if (r.local(p.b) && r.constant(p.a,v)) {
            if (!lower || v > lo) lo = v;
            lower = true;
        } else return false;
        return true;
    }
    bool read(uint id, out Gaussian g) {
        auto b = r.node(id);
        if (b.op != BoundOp.distributionBind || !weight(r.a,r.b,r.node(b.a),g) ||
            r.node(b.b).op != BoundOp.lambda) return false;
        auto v = r.node(r.node(b.b).a);
        while (v.op == BoundOp.conditional) {
            if (r.node(v.c).op != BoundOp.distributionZero || !constrain(v.a)) return false;
            v = r.node(v.b);
        }
        return lower && upper && lo < hi && v.op == BoundOp.distributionDirac && r.local(v.a);
    }
}

package Report gaussianInterval(Arena a, FunctionResult result, bool marked, bool normalize) {
    import qsym.budget : Budget, Limit;
    import qsym.elementary : Elementary;
    import qsym.simplify : simplify;
    auto b = result.bindings;
    if (b is null || result.scalarOnly || result.lowered || result.exhausted ||
        !b.integrateContinuous() || outcomeType(result,marked) != b.scalarType(Sort.real_) ||
        b.context(result.reduction.output) != b.empty()) return Report.init;
    auto id = result.reduction.output.id;
    auto r = Reader(a,b);
    uint multiplier = uint.max;
    if (marked) {
        auto s = markedSample(r,id);
        if (s.op != BoundOp.distributionScale || r.node(s.a).op != BoundOp.scalar) return Report.init;
        multiplier = r.node(s.a).data;
        auto j = r.node(s.b);
        if (j.op != BoundOp.distributionBind || r.node(j.b).op != BoundOp.lambda) return Report.init;
        auto ret = r.node(r.node(j.b).a);
        if (ret.op != BoundOp.distributionDirac || r.node(ret.a).op != BoundOp.distributionDirac ||
            !r.local(r.node(ret.a).a)) return Report.init;
        id = j.a;
    }
    auto w = Window(r);
    Gaussian g;
    if (!w.read(id,g)) return Report.init;
    Rational root;
    auto width = Rational(2)*g.variance;
    try {
        if (!(new Elementary(a,new Budget(100_000,8,64))).root(width,2,root) || root.zero)
            return Report.init;
    } catch (Limit) { return Report.init; }
    auto low = (w.lo-g.mean)/root, high = (w.hi-g.mean)/root;
    if (marked) {
        // A density constructor brings its own normalizer. Check the
        // multiplier before canceling the evidence, even for a raw entry.
        auto half = a.real_(Rational(1)/Rational(2));
        auto top = a.call(Builtin.erfR,[a.real_(high)]);
        auto bottom = a.call(Builtin.erfR,[a.real_(low)]);
        auto inv = simplify(a,a.inv(a.sub(a.mul(half,top),a.mul(half,bottom))));
        if (inv.exhausted || inv.output != a.at(multiplier)) return Report.init;
    }
    string area;
    foreach (q; [high,-low]) {
        if (q.zero) continue;
        if (q < Rational(0)) { area ~= "-"; q = -q; }
        else if (area.length) area ~= "+";
        area ~= text("1/2·erf(",q,")");
    }
    if (high == -low) area = text("erf(",high,")");
    auto factor = root.one ? "" : text("·(",root.inverse,")");
    string x = "@axis@";
    if (!g.mean.zero) x = text("(",x,g.mean < Rational(0) ? "+" : "-",
        g.mean < Rational(0) ? -g.mean : g.mean,")");
    auto prefix = marked || normalize ? "(" ~ area ~ ")⁻¹·" : "";
    auto pdf = text("([",w.lo,"≤@axis@∧@axis@≤",w.hi,"]·(",prefix,"sqrt(π)⁻¹",factor,
        "·exp(",width.one ? "-" : text("-",width.inverse,"·"),x,"^2)))");
    enum ns = "Distribution.Gaussian.IntervalLaw.";
    auto args = text(" (",g.mean,") (",g.variance,") (",w.lo,") (",w.hi,")");
    auto law = Collected(pdf~"·λ[@axis@]","ℝ",ns~(marked || normalize ? "law" : "slice")~args,
        marked ? "1" : "("~area~")",null,null,"0",marked ? "1" : ns~"area"~args);
    law.density = pdf;
    auto proof = "qsym_gauss_eval\n  " ~ (marked ? "qsym_image_neutral\n  qsym_gaussian_sample" :
        normalize ? "qsym_gaussian_condition" : "qsym_gaussian_restrict") ~ args;
    auto unit = marked ? "unfold errorProbability\n  rw [Distribution.Marks.mass]\n  exact " ~
        ns ~ "unit" ~ args ~ " (by norm_num) (by norm_num)" : null;
    return Report(law,marked ? "MarkedBoundedEq" : normalize ? "BoundedNormalized" : "TotalEq",
        proof,null,true,unit);
}
