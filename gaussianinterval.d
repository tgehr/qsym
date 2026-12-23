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
    if (!w.read(id,g)) return marked ? Report.init : RestrictedImage(r).read(id,normalize);
    Rational root;
    auto width = Rational(2)*g.variance;
    try {
        if (!(new Elementary(a,new Budget(100_000,8,64))).root(width,2,root) || root.zero)
            return marked ? Report.init : RestrictedImage(r).read(id,normalize);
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

// A density and its continuation can both contribute restrictions and
// constant weights. Read them on the same axis before applying the return
// map. In particular the Gaussian may be the prior or the likelihood.
private struct RestrictedImage {
    Reader r;
    Rational lo, hi, center, precision, squareScale;
    bool lower, upper;
    int circles;
    uint fuel = 128, cuts;

    bool op(uint i, Op p) {
        auto n = r.node(i);
        return n.op == BoundOp.primitive && r.a.view(r.a.at(n.data)).op == p;
    }

    bool clip(uint i) {
        if (!fuel) return false;
        --fuel;
        auto n = r.node(i);
        if (op(i,Op.and_)) return clip(n.a) && clip(n.b);
        Rational x,y,u,v;
        if (!op(i,Op.le) || ++cuts > 8 || !r.linear(n.a,x,u) || !r.linear(n.b,y,v)) return false;
        auto m = u-v;
        if (m.zero) return x <= y;
        auto t = (y-x)/m;
        if (t.words > 32) return false;
        if (m < Rational(0)) {
            if (!lower || lo < t) lo = t;
            lower = true;
        } else {
            if (!upper || hi > t) hi = t;
            upper = true;
        }
        return true;
    }

    bool exponential(uint i) {
        if (!precision.zero) return false;
        auto coefficient = Rational(1);
        while (op(i,Op.mul)) {
            if (!fuel) return false;
            --fuel;
            auto n = r.node(i);
            Rational q;
            if (r.constant(n.a,q)) i = n.b;
            else if (r.constant(n.b,q)) i = n.a;
            else return false;
            coefficient = coefficient*q;
            if (coefficient.words > 32) return false;
        }
        auto n = r.node(i);
        Rational offset,slope;
        if (coefficient >= Rational(0) || !op(i,Op.pow) || r.a.view(r.a.at(n.data)).value != 2 ||
            !r.linear(n.a,offset,slope) || slope.zero || offset.words > 32 || slope.words > 32)
            return false;
        center = -offset/slope;
        precision = -coefficient*slope*slope;
        return true;
    }

    bool factor(uint i) {
        import qsym.gaussianreport : square;
        if (!fuel) return false;
        --fuel;
        auto n = r.node(i);
        if (op(i,Op.mask)) return clip(n.a) && factor(n.b);
        if (op(i,Op.mul)) return factor(n.a) && factor(n.b);
        if (op(i,Op.builtin)) {
            auto f = r.a.view(r.a.at(n.data)).value;
            if (f == Builtin.expR) return exponential(n.a);
            if (f == Builtin.castQR || f == Builtin.castZQ || f == Builtin.castNZ)
                return factor(n.a);
        }
        Rational q;
        if (r.constant(i,q)) {
            if (q <= Rational(0)) return false;
            squareScale = squareScale*q*q;
        } else {
            int k;
            if (n.op != BoundOp.scalar || !square(r.a,n.data,q,k,fuel)) return false;
            circles += k;
            squareScale = squareScale*q;
        }
        return squareScale.words <= 64;
    }

    Report read(uint id, bool normalize) {
        import qsym.budget : Budget, Limit;
        import qsym.elementary : Elementary;
        import qsym.simplify : simplify;
        import qsym.text : Syntax;
        auto b = r.node(id);
        if (b.op != BoundOp.distributionBind || r.node(b.b).op != BoundOp.lambda) return Report.init;
        auto source = r.node(b.a);
        if (source.op != BoundOp.distributionWeight || r.node(source.a).op != BoundOp.lambda ||
            r.node(source.b).op != BoundOp.distributionLebesgue) return Report.init;
        squareScale = Rational(1);
        if (!factor(r.node(source.a).a)) return Report.init;
        auto v = r.node(r.node(b.b).a);
        while (v.op == BoundOp.distributionScale || v.op == BoundOp.conditional) {
            if (v.op == BoundOp.distributionScale) {
                if (!factor(v.a)) return Report.init;
            } else if (r.node(v.c).op != BoundOp.distributionZero || !clip(v.a)) return Report.init;
            v = r.node(v.b);
        }
        Rational slope,offset;
        if (!lower || !upper || lo >= hi || circles != -1 || precision.zero ||
            v.op != BoundOp.distributionDirac || !r.linear(v.a,offset,slope) || slope.zero ||
            slope.words > 32 || offset.words > 32) return Report.init;
        // The image scale is the integral over the *unclipped* line.
        // Keep it in the raw law and require it to be strictly positive
        // before cancellation in a normalized query.
        Rational scale;
        auto a = r.a;
        try {
            if (!(new Elementary(a,new Budget(100_000,8,64))).root(squareScale/precision,2,scale) ||
                scale <= Rational(0)) return Report.init;
        } catch (Limit) { return Report.init; }
        auto m = slope*center+offset;
        auto w = slope*slope/precision;
        auto l = slope*lo+offset, u = slope*hi+offset;
        if (l > u) { auto tmp = l; l = u; u = tmp; }
        auto args = text(" (",m,") (",w/Rational(2),") (",l,") (",u,")");
        auto params = text(args," (",slope,") (",offset,") (",scale,")");
        enum ns = "Distribution.Gaussian.IntervalLaw.";
        auto literal = normalize ? ns~"law"~args :
            text("Distribution.scaleValue (some (",scale,")) (",ns,"slice",args,")");
        auto mass = text("(",scale,") * ",ns,"area",args);

        auto root = a.call(Builtin.sqrtR,[a.mul(a.real_(w),a.call(Builtin.pi,[]))]);
        auto exponent = text(w.one ? "-" : text("-",w.inverse,"·"),
            m.zero ? "@axis@" : text("(@axis@",m<Rational(0)?"+":"-",m<Rational(0)?-m:m,")"),"^2");
        string guard, multiplier;
        auto format = Syntax(null);
        if (normalize) {
            auto width = a.call(Builtin.sqrtR,[a.real_(w)]);
            auto half = a.real_(Rational(1)/Rational(2));
            auto x = simplify(a,a.div(a.real_(u-m),width));
            auto y = simplify(a,a.div(a.real_(l-m),width));
            if (x.exhausted || y.exhausted) return Report.init;
            auto top = a.mul(half,a.call(Builtin.erfR,[a.castTo(x.output,Sort.real_)]));
            auto bottom = a.mul(half,a.call(Builtin.erfR,[a.castTo(y.output,Sort.real_)]));
            guard = format.format(a,top) ~ "≠" ~ format.format(a,bottom) ~ "∧";
            multiplier = "(" ~ format.format(a,a.add(a.neg(a.mul(root,bottom)),a.mul(root,top))) ~ ")⁻¹";
        } else multiplier = (scale.one?"":text(scale,"·")) ~ format.format(a,root) ~ "⁻¹";
        auto pdf = text("([",guard,"(@axis@≤",u,"∧",l,"≤@axis@)]·(",multiplier,"·exp(",exponent,")))");
        auto law = Collected(pdf~"·λ[@axis@]","ℝ",literal,mass,null,null,"0",mass);
        law.density = pdf;
        auto proof = normalize ? "qsym_gaussian_image_law" : "qsym_gaussian_image_slice";
        return Report(law,normalize ? "BoundedNormalized" : "TotalEq",proof~params,null,true);
    }
}
