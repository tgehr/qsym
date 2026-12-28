module qsym.quadraticproduct;

import qsym.binding : BoundOp;
import qsym.collected : Collected, outcomeType;
import qsym.functional : FunctionResult;
import qsym.quadraticform : Form, polynomial;
import qsym.gaussianreport : Gaussian, kernel;
import qsym.ir : Arena, Rational, Sort;
import qsym.orbit : Reader;
import qsym.report : Report, ObservedTerms;
import qsym.openvalue : OpenEvaluation, OpenValue, gaussianWeight, pointProof;
import qsym.realterm : RealTerms, Closed;
import qsym.uniformreport : Interval, interval;
import std.conv : text;

@safe:

private alias Q = Rational;
private enum pair = "Distribution.PairTransport.";
private enum fibre = "Distribution.Gaussian.Fibre.";

private string lit(Q x) { return text("(",x,")"); }

/// A conditional Gaussian with a constant variance is the pushforward of
/// an independent draw by a shear. Center *before* reading the product.
private struct Input {
    bool uniform;
    Interval range;
    Gaussian g;
    Q slope;
    Form image;
    uint body;
    struct Step {
        uint id;
        Q scale, slope, bias;
        string at(string variable) const {
            return text("(",scale,") * ",variable," + ((",slope,") * z + (",bias,"))");
        }
    }
    Step[] steps;
    Q multiplier = Q(1), shift, offset;

    bool mapped() const { return steps.length != 0; }

    bool read(ref Reader r, uint id, uint axis, ref Form first) {
        auto d = r.node(id);
        while (axis && d.op == BoundOp.distributionBind) {
            if (r.node(d.b).op != BoundOp.lambda) return false;
            auto projection = r.node(d.b).a;
            auto k = r.node(projection);
            Reader.Affine form;
            if (k.op != BoundOp.distributionDirac || !r.affine(k.a,2,form) || form.slope[0].zero)
                return false;
            steps ~= Step(projection,form.slope[0],form.slope[1],form.offset);
            shift = shift + multiplier*form.slope[1];
            offset = offset + multiplier*form.offset;
            multiplier = multiplier*form.slope[0];
            if (multiplier.words > 32 || shift.words > 32 || offset.words > 32) return false;
            id = d.a;
            d = r.node(id);
        }
        if (d.op != BoundOp.distributionWeight || r.node(d.b).op != BoundOp.distributionLebesgue ||
            r.node(d.a).op != BoundOp.lambda) return false;
        body = r.node(d.a).a;
        image.linear[axis] = Q(1);
        if (interval(r.a,r.b,id,range)) {
            uniform = true;
        } else {
            auto mean = new Reader.Affine;
            if (!kernel(r.a,r.b,r.node(body),g,axis+1,mean)) return false;
            image.constant = g.mean;
            if (axis) slope = mean.slope[0];
        }
        if (mapped) {
            shift = shift + multiplier*slope;
            image.constant = multiplier*image.constant + offset;
            image.linear[axis] = multiplier;
        }
        if (mapped || !slope.zero) {
            Form extra;
            extra.constant = mapped ? shift : slope;
            if (!extra.combine(first,false) || !image.combine(extra,true)) return false;
        }
        return true;
    }

    string proof(ref Reader r, uint depth) {
        string hp, draw, actual = "u";
        if (uniform)
            hp = OpenEvaluation(r.a,r.b,new RealTerms,null).uniform(body,range.lo,range.hi);
        else if (slope.zero)
            hp = gaussianWeight(r.a,r.b,body,depth,g.mean,g.variance);
        else {
            auto shift = lit(slope) ~ " * z";
            auto reals = new RealTerms;
            auto e = OpenEvaluation(r.a,r.b,reals,null);
            auto x = e.realVariable("x");
            e.variables = [e.realVariable("z"),x];
            auto w = e.term(body);
            if (w.kind != OpenValue.Kind.real_ || !w.plain) return null;
            hp = gaussianWeight(reals,w.form,(whole) => e.shown(w,whole),g.mean,g.variance,shift);
            auto hv = Closed.positive(lit(g.variance));
            if (!hp.length || !hv.length) return null;
            draw = text("(",pair,"shift ",lit(g.mean)," ",lit(g.variance)," (",shift,") ",hv," ",hp,")");
            actual = "(u + " ~ shift ~ ")";
        }
        if (!hp.length) return null;
        if (!draw.length) draw = "(" ~ pair ~ "draw " ~ hp ~ ")";
        if (!mapped) return draw;
        foreach_reverse (map; steps) {
            auto expr = map.at("u");
            auto hk = pointProof(r.a,r.b,map.id,["z","u"],expr);
            if (!hk.length) return null;
            draw = text("(",pair,"project (fun u => ",expr,") ",draw," (fun u => ",hk,"))");
            actual = "(" ~ map.at(actual) ~ ")";
        }
        auto target = Step(0,multiplier,shift,offset).at("u");
        RealTerms terms;
        auto a = terms.read(actual), b = terms.read(target);
        if (!a.poly.known || a.poly.key != b.poly.key) return null;
        return text("(",pair,"From.same (fun u => ",target,") ",draw," (fun u => ",terms.equal(a,b),"))");
    }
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
package Report quadraticProduct(Arena a, FunctionResult result) {
    auto b = result.bindings;
    if (b is null || result.lowered || result.exhausted || result.scalarOnly ||
        !b.integrateContinuous() || outcomeType(result,false) != b.scalarType(Sort.real_))
        return Report.init;
    Reader r = Reader(a,b,128);
    auto d = r.node(result.reduction.output.id);
    Input[2] inputs;
    uint id;
    foreach (uint i,ref draw; inputs) {
        if (d.op != BoundOp.distributionBind || r.node(d.b).op != BoundOp.lambda ||
            !draw.read(r,d.a,i,inputs[0].image)) return Report.init;
        id = r.node(d.b).a;
        d = r.node(id);
    }
    Form p;
    if (d.op != BoundOp.distributionDirac || !polynomial(r,d.a,
        [inputs[1].image,inputs[0].image],p)) return Report.init;
    auto e = Q(2)*p.matrix[0][1];
    if (e.zero) return Report.init;
    bool reverse = inputs[1].uniform || (!inputs[0].uniform && !p.matrix[1][1].zero);
    auto i = reverse ? 1 : 0, j = 1-i;
    auto x = inputs[i], y = inputs[j];
    if (y.uniform || !p.matrix[j][j].zero || !p.linear[i].zero) return Report.init;
    auto c = p.matrix[i][i], h = p.constant, w = e*e*y.g.variance;
    string density,literal,model;
    auto m = x.g.mean;
    auto hv = Closed.positive(lit(y.g.variance)), he = Closed.differ(lit(e),"0");
    if (!hv.length || !he.length) return Report.init;
    if (x.uniform) {
        if (!c.zero) return Report.init;
        m = -p.linear[j]/e;
        density = scaled(a,x.range.lo-m,x.range.hi-m,w,h);
        literal = text(fibre,"scaledPdf ((",x.range.lo,")-(",m,")) ((",x.range.hi,")-(",m,"))");
        auto ab = x.range.ordered;
        if (!ab.length) return Report.init;
        model = text(pair,"scaled",x.range.arguments," ",lit(m)," ",lit(y.g.mean)," ",lit(y.g.variance),
            " ",lit(e)," ",lit(h)," ",ab);
    } else {
        if (!p.linear[j].zero) return Report.init;
        density = bessel(a,x.g.variance,w,c,h);
        literal = text(fibre,"productPdf (",x.g.variance,")");
        auto ht = Closed.positive(lit(x.g.variance));
        if (!ht.length) return Report.init;
        model = text(pair,"normals ",lit(m)," ",lit(y.g.mean)," ",lit(x.g.variance)," ",lit(y.g.variance),
            " ",lit(e)," ",lit(c)," ",lit(h)," ",ht);
    }
    literal ~= text(" ((",e,")^2*(",y.g.variance,"))",
        x.uniform ? "" : text(" (",c,")")," (",h,")");
    model = "(" ~ model ~ " " ~ hv ~ " " ~ he ~ ")" ~ (reverse ? ".2" : ".1");
    auto first = inputs[0].proof(r,0), second = inputs[1].proof(r,1);
    if (!first.length || !second.length) return Report.init;
    auto shear = inputs[1].slope;
    auto y0 = shear.zero ? "y" : "(y - " ~ lit(shear) ~ " * x)";
    string transform;
    if (inputs[1].mapped) {
        auto scale = lit(inputs[1].multiplier), tilt = lit(inputs[1].shift), bias = lit(inputs[1].offset);
        auto nz = Closed.differ(scale,"0");
        if (!nz.length) return Report.init;
        y0 = text("((y - (",tilt," * x + ",bias,")) / ",scale,")");
        transform = text("triangular ",model," ",scale," ",tilt," ",bias," ",nz);
    } else {
        transform = (shear.zero ? "apply " : "shear ") ~ model ~ (shear.zero ? "" : " " ~ lit(shear));
    }
    auto u = "(" ~ (reverse ? y0 : "x") ~ " - " ~ lit(m) ~ ")";
    auto v = "(" ~ (reverse ? "x" : y0) ~ " - " ~ lit(y.g.mean) ~ ")";
    auto body = text(lit(e)," * ",u," * ",v," + ",x.uniform ? lit(h) : text("(",lit(c)," * ",u,"^2 + ",lit(h),")"));
    auto hk = pointProof(a,b,id,["x","y"],body);
    if (!hk.length) return Report.init;
    auto proof = text("(",pair,"Product.",transform," ",first," (fun z => ",second,") (fun x y => ",hk,"))");
    auto law = Collected(density ~ "·λ[@axis@]","ℝ",
        "some (.density (fun z => some (" ~ literal ~ " z)) some)","1",null,null,"0","1");
    law.density = density;
    auto report = Report(law,"BoundedEq",null,null,true);
    report.terms = new ObservedTerms("(Distribution.Mixed.Section.raw " ~ proof ~ ")");
    report.terms.program = true;
    report.terms.unit = "((Distribution.Mixed.Section.raw " ~ proof ~ ").mass.symm.trans " ~ proof ~ ".2)";
    return report;
}
