module qsym.quadraticproduct;

import qsym.binding : BoundOp;
import qsym.collected : Collected, outcomeType;
import qsym.functional : FunctionResult;
import qsym.gaussianradius : Form, polynomial;
import qsym.gaussianreport : Gaussian, kernel;
import qsym.ir : Arena, Rational, Sort;
import qsym.orbit : Reader;
import qsym.report : Report;
import qsym.uniformreport : Interval, interval;
import std.conv : text;

@safe:

private alias Q = Rational;
private enum pair = "Distribution.PairTransport.";
private enum fibre = "Distribution.Gaussian.Fibre.";
private enum normal = "Distribution.Gaussian.";
private enum box = "Distribution.Uniform.";

/// A scalar image of an independent coordinate. For the second draw
/// the polynomial and the witness can both use the first coordinate.
private struct Input {
    bool uniform;
    Interval range;
    Gaussian g;
    Form image;
    string map, proof;

    string pdf() {
        return uniform ? box ~ "pdf" ~ range.arguments :
            text(normal,"pdf (",g.mean,") (",g.variance,")");
    }
    string finite() {
        return uniform ? box ~ "integrable _ _" : normal ~ "integrable _ (by norm_num)";
    }
    string mass() { return (uniform ? box : normal) ~ "mass_one " ~
        (uniform ? "" : "_ ") ~ "(by norm_num)"; }
}

private bool read(ref Reader r, uint id, Input[] previous, out Input d, uint depth = 0) {
    auto b = r.node(id);
    auto axis = previous.length;
    if (b.op == BoundOp.distributionBind) {
        if (depth >= 8 || r.node(b.b).op != BoundOp.lambda) return false;
        auto point = r.node(r.node(b.b).a);
        if (point.op != BoundOp.distributionDirac || !read(r,b.a,previous,d,depth+1)) return false;
        auto inputs = [d.image];
        if (axis) inputs ~= previous[0].image;
        string expr;
        if (!polynomial(r,point.a,inputs,d.image,expr)) return false;
        auto f = text("(fun ",axis ? "y" : "x"," => ",expr,")");
        d.proof = text("refine ",pair,"project (φ := ",d.map,") ",f," (by ",d.proof,
            ") (by intro u; qsym_row_point)");
        d.map = text("(fun t => ",f," (",d.map," t))");
        return true;
    }
    d.image.linear[axis] = Q(1);
    d.map = "id";
    if (interval(r.a,r.b,id,d.range)) {
        d.uniform = true;
        d.proof = text("apply ",pair,"draw; qsym_uniform_weight",d.range.arguments);
        return true;
    }
    auto mean = new Reader.Affine;
    if (b.op != BoundOp.distributionWeight || r.node(b.b).op != BoundOp.distributionLebesgue ||
        r.node(b.a).op != BoundOp.lambda ||
        !kernel(r.a,r.b,r.node(r.node(b.a).a),d.g,cast(uint)axis+1,mean)) return false;
    d.image.constant = d.g.mean;
    if (!axis || mean.slope[0].zero) {
        d.proof = text("apply ",pair,"draw; intro u; qsym_gauss_weight");
    } else {
        Form extra;
        extra.constant = mean.slope[0];
        if (!extra.combine(previous[0].image,false) || !d.image.combine(extra,true)) return false;
        auto shift = text("(",mean.slope[0],")*x");
        d.map = text("(fun t => t+",shift,")");
        d.proof = text("apply ",pair,"shift _ _ (",shift,") (by norm_num); intro u; qsym_gauss_weight");
    }
    return true;
}

private string delta(Q h) {
    return h.zero ? "@axis@" : text("(@axis@",h < Q(0) ? "+" : "-",
        h < Q(0) ? -h : h,")");
}

private string argument(Q h) {
    return h.zero ? "@axis@" : delta(h)[1..$-1];
}

// Reuse the exact radical simplifier. If it reaches its work limit,
// the symbolic square root still represents the same positive number.
private Q root(Arena a, Q x) {
    import qsym.budget : Budget, Limit;
    import qsym.elementary : Elementary;
    Q r;
    try {
        if ((new Elementary(a,new Budget(100_000,8,64))).root(x,2,r)) return r;
    } catch (Limit) {}
    return Q(0);
}

private string bessel(Arena a, Q t, Q w, Q c, Q h) {
    auto scale = (t.inverse+c*c/w)/w;
    auto k = root(a,scale);
    auto lead = k.one ? "" : k.zero ? text("sqrt(",scale,")·") : text(k,"·");
    auto factor = c/w;
    string tilt;
    if (!factor.zero)
        tilt = text("exp(",factor.one ? argument(h) : factor == Q(-1) ?
            "-" ~ delta(h) : text(factor,"·",delta(h)),")·");
    auto size = root(a,t*w);
    auto denominator = size.one ? "π" : size.zero ? text("(π·sqrt(",t*w,"))") : text("(",size,"·π)");
    return text("(if @axis@≠",h," then ",tilt,"besselK(0,",lead,"abs(",argument(h),
        "))/",denominator," else 0)");
}

private string scaled(Arena arena, Q a, Q b, Q w, Q h) {
    auto two = Q(2);
    auto width = b-a;
    auto s = two*w, size = root(arena,s);
    string den(Q k) {
        auto radical = size.zero ? text("sqrt(",s,"·π)") : "sqrt(π)";
        if (!size.zero) k = k*size;
        return k.one ? radical : text("(",k,"·",radical,")");
    }
    string value(Q x) {
        auto scale = two*w*x*x;
        auto divisor = scale.one ? "" : scale.integral ? text("/",scale) : text("·(",scale.inverse,")");
        return text("E1(",delta(h),"^2",divisor,")");
    }
    string body,center = "0";
    if (a == -b) return text("(if @axis@≠",h," then ",value(b),"/",den(width)," else 0)");
    if (a.zero || b.zero) body = value(a.zero ? b : a);
    else if (a < Q(0) && b > Q(0)) body = text("(",value(a),"+",value(b),")");
    else {
        auto ratio = a < Q(0) ? a/b : b/a;
        center = text("log(",ratio,")/",den(width));
        body = a < Q(0) ? text("(",value(a),"-",value(b),")") :
            text("(",value(b),"-",value(a),")");
    }
    return text("(if @axis@≠",h," then ",body,"/",den(two*width)," else ",center,")");
}

/// Factor the composite quadratic, independent of the source's
/// parenthesization and the order in which coordinates were sampled.
package Report quadraticProduct(Arena a, FunctionResult result, bool normalize) {
    auto b = result.bindings;
    if (b is null || result.lowered || result.exhausted || result.scalarOnly ||
        !b.integrateContinuous() || outcomeType(result,false) != b.scalarType(Sort.real_))
        return Report.init;
    Reader r = Reader(a,b,128);
    auto d = r.node(result.reduction.output.id);
    Input[2] inputs;
    foreach (i,ref draw; inputs) {
        if (d.op != BoundOp.distributionBind || r.node(d.b).op != BoundOp.lambda ||
            !read(r,d.a,inputs[0..i],draw)) return Report.init;
        d = r.node(r.node(d.b).a);
    }
    Form p;
    string term;
    if (d.op != BoundOp.distributionDirac || !polynomial(r,d.a,
        [inputs[1].image,inputs[0].image],p,term)) return Report.init;
    auto e = Q(2)*p.matrix[0][1];
    if (e.zero) return Report.init;
    bool reverse = inputs[1].uniform || (!inputs[0].uniform && !p.matrix[1][1].zero);
    auto i = reverse ? 1 : 0, j = 1-i;
    auto x = inputs[i], y = inputs[j];
    if (y.uniform || !p.matrix[j][j].zero || !p.linear[i].zero) return Report.init;
    auto c = p.matrix[i][i], h = p.constant, w = e*e*y.g.variance;
    string density,literal,proof;
    if (x.uniform) {
        if (!c.zero) return Report.init;
        auto m = -p.linear[j]/e;
        density = scaled(a,x.range.lo-m,x.range.hi-m,w,h);
        literal = text(fibre,"scaledPdf ((",x.range.lo,")-(",m,")) ((",x.range.hi,")-(",m,"))");
        proof = text(fibre,"uniformScale (",m,")");
    } else {
        if (!p.linear[j].zero) return Report.init;
        density = bessel(a,x.g.variance,w,c,h);
        literal = text(fibre,"productPdf (",x.g.variance,")");
        proof = fibre ~ "normalProduct";
    }
    literal ~= text(" ((",e,")^2*(",y.g.variance,"))",
        x.uniform ? "" : text(" (",c,")")," (",h,")");
    proof ~= text(" (",e,")",x.uniform ? "" : text(" (",c,")")," (",h,")");
    auto u = inputs[0], v = inputs[1];
    auto tactic = text("qsym_uniform_eval\n  apply Distribution.Mixed.Section.",normalize ? "normalized" : "raw",
        "\n  refine ",pair,"transport (p := ",u.pdf,") (q := ",v.pdf,") (φ := ",u.map,
        ") (ψ := fun x => ",v.map,") (fun x y => ",term,") (",v.finite,") ?_ ?_ ?_ ?_ ?_",
        "\n  · ",u.proof,"\n  · intro x; ",v.proof,
        "\n  · intro x y; qsym_row_point\n  · intro x; fun_prop",
        "\n  refine ",pair,reverse ? "reverse" : "direct"," (",u.finite,") (",v.finite,
        ") (",u.mass,") (",v.mass,") ?_",
        "\n  refine ",proof," (by norm_num) (by norm_num) (by norm_num) ?_",
        "\n  intro x y; qsym_row_point");
    auto law = Collected(density ~ "·λ[@axis@]","ℝ",
        "some (.density (fun z => some (" ~ literal ~ " z)) some)","1",null,null,"0","1");
    law.density = density;
    return Report(law,normalize ? "BoundedNormalized" : "BoundedEq",tactic,null,true);
}
