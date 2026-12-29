module qsym.cubicimage;

import qsym.binding : BoundOp;
import qsym.boundpolynomial : Coefficients, readPolynomial;
import qsym.collected : Collected, outcomeType;
import qsym.intervalimage : IntervalImage;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Builtin, Rational, Sort;
import qsym.orbit : Reader, LatticeCDF;
import qsym.report : Report, ObservedTerms;
import qsym.openvalue : OpenEvaluation, pointProof;
import qsym.realterm : Closed, RealTerms;
import qsym.simplify : simplify;
import qsym.uniformreport : Interval, interval;
import std.conv : text;

@safe:

private alias Q = Rational;
private Q abs(Q x) { return x < Q(0) ? -x : x; }
private string coefficient(Q q) { return q.one ? "" : q == Q(-1) ? "-" : text(q,"·"); }
private string plus(Q q) { return q.zero ? "" : (q < Q(0) ? "" : "+") ~ q.toString; }

// A cut is a rational endpoint or the centre plus/minus the scale.
// Keep irrational cuts exact until both inverse charts have been joined.
private struct Cut {
    Q base;
    int side;
}

/// Put x ↦ ax³+bx²+cx+d in the form g(u³+3εu)+m with
/// u=(x-o)/s, s>0, and ε in {-1,0,1}. Keep s² rational, even for irrational s.
/// Orientation, endpoint values and absolute Jacobians are independent
/// of the choice of coordinates used to display the inverse.
package Report cubicImage(Arena a, FunctionResult result, string axis) {
    auto b = result.bindings;
    if (b is null || result.lowered || result.exhausted || result.scalarOnly ||
        outcomeType(result,false) != b.scalarType(Sort.real_)) return Report.init;
    Reader r = Reader(a,b);
    auto d = b.node(result.reduction.output);
    Interval box;
    if (d.op != BoundOp.distributionBind || !interval(a,b,d.a,box)) return Report.init;
    auto k = r.node(d.b);
    if (k.op != BoundOp.lambda || r.node(k.a).op != BoundOp.distributionDirac) return Report.init;
    Coefficients p;
    if (!readPolynomial(r,r.node(k.a).a,p) || p[3].zero) return Report.init;
    Q eval(Q x) { return ((p[3]*x+p[2])*x+p[1])*x+p[0]; }
    auto center = -p[2]/(Q(3)*p[3]), offset = eval(center);
    auto delta = p[1]/(Q(3)*p[3]) - center*center;
    auto squareScale = delta.zero ? Q(1) : abs(delta);
    // Store the rational multiplier of √squareScale when needed. In
    // particular gain/scale is always rational.
    auto scale = Q(1);
    bool radical;
    if (!delta.zero) {
        auto s = simplify(a,a.call(Builtin.sqrtR,[a.real_(squareScale)]));
        if (s.exhausted) return Report.init;
        if (!a.isNumber(s.output)) radical = true;
        else {
            scale = a.number(s.output).re;
            if (scale <= Q(0) || scale*scale != squareScale) return Report.init;
        }
    }
    auto gain = p[3]*squareScale*scale;
    if (offset.words > 128 || gain.words > 128 || squareScale.words > 128) return Report.init;
    auto nz = Closed.differ(text("(",radical ? p[3] : gain,")"),"0");
    auto pos = Closed.positive(text("(",radical ? squareScale : scale,")"));
    if (!nz.length || !pos.length) return Report.init;
    enum ns = "Distribution.CubicImage.Sheet.";
    string coord(string x) { return text("((",x," - (",center,")) / (",scale,"))"); }
    auto u = coord("x"), sign = delta.zero ? "0" : delta > Q(0) ? "1" : "(-1)";
    auto body = radical ?
        text("(",p[3],") * ((x - (",center,")) ^ 3 + 3 * ",sign," * (",squareScale,
             ") * (x - (",center,"))) + (",offset,")") :
        text("(",gain,") * (",u," ^ 3 + 3 * ",sign," * ",u,") + (",offset,")");
    auto image = pointProof(a,b,k.a,["x"],body);
    auto parameters = text(" (",center,") (",squareScale,") (",p[3],") (",offset,")");
    if (radical && image.length) {
        // All three inverse branches of the same depressed cubic use
        // the same polynomial, so this proof survives chart composition.
        auto kind = delta > Q(0) ? "rising" : "middle";
        image = text("(",ns,"scaledPoint .",kind,parameters," x ",pos," ",image,")");
    }
    auto weight = OpenEvaluation(a,b,new RealTerms,null).uniform(r.node(r.node(d.a).a).a,box.lo,box.hi);
    if (!image.length || !weight.length) return Report.init;

    // Sign of the difference from center + n*sqrt(squareScale). Square
    // only after the two operands have the same sign.
    int compare(Cut e, int n) {
        if (e.side) return e.side-n;
        auto x = e.base-center;
        if (n < 0 && x >= Q(0)) return 1;
        if (n >= 0 && x < Q(0)) return -1;
        auto t = x*x - Q(n*n)*squareScale;
        return t.zero ? 0 : (t < Q(0)) != (n < 0) ? -1 : 1;
    }
    auto root = text("sqrt(",squareScale,")");
    auto leanRoot = text("(Real.sqrt (",squareScale,"))");
    string endpoint(Cut e) {
        auto base = text("(",e.base,")");
        return !e.side ? base : "(" ~ base ~ (e.side < 0 ? " - " : " + ") ~ leanRoot ~ ")";
    }
    string number(Q x, Q y) {
        if (y.zero) return x.toString;
        return (x.zero ? "" : x.toString ~ (y < Q(0) ? "" : "+")) ~ coefficient(y) ~ root;
    }
    string value(Cut e) {
        return e.side ? number(offset,Q(-2*e.side)*gain) : eval(e.base).toString;
    }

    IntervalImage piece(Cut l, Cut h, out string valid) {
        auto part = Interval(l.base,h.base);
        string shape, fn, inv;
        auto factor = Q(2);
        if (delta.zero) {
            shape = "cube"; fn = "cbrt"; factor = Q(1);
        } else if (delta > Q(0)) {
            shape = "rising"; fn = "sinh"; inv = "asinh";
        } else if (compare(l,-1) >= 0 && compare(h,1) <= 0) {
            shape = "middle"; fn = "sin"; inv = "asin"; factor = Q(-2);
        } else if (compare(l,1) >= 0 || compare(h,-1) <= 0) {
            shape = compare(l,1) >= 0 ? "right" : "left";
            if (shape == "left") factor = Q(-2);
            if (compare(l,2) >= 0 || compare(h,-2) <= 0) { fn = "cosh"; inv = "acosh"; }
            else if (compare(l,-2) >= 0 && compare(h,2) <= 0) { fn = "cos"; inv = "acos"; }
        } else return IntervalImage.init;

        bool increasing = (p[3] > Q(0)) != (shape == "middle");
        if ((!l.side && eval(l.base).words > 128) || (!h.side && eval(h.base).words > 128))
            return IntervalImage.init;
        auto lo = value(increasing ? l : h), hi = value(increasing ? h : l);
        string inverse(string x) {
            auto arg = offset.zero ? x : "(" ~ x ~ plus(-offset) ~ ")";
            auto v = coefficient((shape == "left" ? Q(-1) : Q(1))/(gain*abs(factor))) ~
                     (radical ? text("sqrt(",squareScale.inverse,")·") : "") ~ arg;
            if (!fn.length) return "(if " ~ v ~ "<1 then cos(acos(" ~ v ~
                ")/3) else cosh(acosh(" ~ v ~ ")/3))";
            return fn ~ "(" ~ (inv.length ? inv ~ "(" ~ v ~ ")/3" : v) ~ ")";
        }

        enum y = "@axis@";
        // For irrational cuts absorb the mixture probability into the
        // density. The source interval width cancels from each term.
        auto width = radical ? box.width : part.width;
        auto jac = Q(3) * abs(gain) * width / scale;
        auto square = coefficient(jac * factor * factor) ~ inverse(y) ~ "^2";
        auto divisor = shape == "middle" ? text(jac,"-",square) :
                       square ~ (delta.zero ? "" : plus(delta > Q(0) ? jac : -jac));
        auto support = text(lo,"<",y,"∧",y,"<",hi,delta.zero ? text("∧",y,"≠",offset) : "");
        auto density = "(if " ~ support ~ " then 1/(" ~ divisor ~ ") else 0)";

        auto src = " ." ~ shape ~ " " ~ endpoint(l) ~ " " ~ endpoint(h);
        auto sheet = text("(",ns,"mk",src," (",center,") ",
            radical ? text(leanRoot," ((",p[3],") * (",squareScale,") * ",leanRoot,")") :
                      text("(",scale,") (",gain,")")," (",offset,"))");
        string inside(Cut e) {
            auto x = endpoint(e);
            auto v = radical ? x : coord(x);
            auto lp = radical ? endpoint(Cut(center,-1)) : "-1";
            auto hp = radical ? endpoint(Cut(center,1)) : "1";
            if (shape == "right") return Closed.atMost(hp,v);
            if (shape == "left") return Closed.atMost(v,lp);
            if (shape != "middle") return "True.intro";
            auto lower = Closed.atMost(lp,v), upper = Closed.atMost(v,hp);
            return lower.length && upper.length ? "(And.intro " ~ lower ~ " " ~ upper ~ ")" : null;
        }
        auto low = inside(l), high = inside(h), order = Closed.less(endpoint(l),endpoint(h));
        if (!low.length || !high.length || !order.length) return IntervalImage.init;
        valid = text("(p := ",sheet,") ",radical ?
            text("(",ns,"scaledValid",src,parameters," ",order," ",pos," ",nz," ",low," ",high,")") :
            text("(And.intro ",order," (And.intro ",pos," (And.intro ",nz," (And.intro ",low," ",high,"))))"));
        auto diff = increasing ? center-l.base : h.base-center;
        auto slope = (increasing ? factor : -factor)*scale;
        auto extra = increasing ? -l.side : h.side;
        auto distance = (diff.zero && !extra ? "" : number(diff,Q(extra)) ~ (slope < Q(0) ? "" : "+")) ~
            coefficient(slope) ~ (radical ? root ~ "·" : "") ~ inverse(axis);
        auto full = number(part.width/width,Q(h.side-l.side)/width);
        auto cdf = text("if ",axis,"≤",lo," then 0 else if ",hi,"≤",axis," then ",full," else ",
            coefficient(width.inverse),"(",distance,")");
        return IntervalImage(part,density,cdf,"(" ~ ns ~ "pdf " ~ sheet ~ ")",
            "(" ~ ns ~ "cdf " ~ sheet ~ ")","(" ~ ns ~ "chart " ~ valid ~ ")");
    }

    // Critical points separate monotone pieces. Cuts strictly inside
    // the input interval are the only ones that change the source law.
    auto start = Cut(box.lo), end = Cut(box.hi);
    auto cuts = [start];
    if (delta < Q(0)) foreach (side; [-1,1]) {
        if (compare(start,side) < 0 && compare(end,side) > 0)
            cuts ~= radical ? Cut(center,side) : Cut(center+Q(side)*scale);
    }
    cuts ~= end;
    IntervalImage[] parts;
    string valid;
    foreach (i,h; cuts[1..$]) {
        auto pieceData = piece(cuts[i],h,valid);
        if (!pieceData.proof.length) return Report.init;
        parts ~= pieceData;
    }
    IntervalImage resultImage;
    if (!radical || parts.length == 1) resultImage = IntervalImage.combine(parts);
    else {
        resultImage = parts[0];
        resultImage.density = "(" ~ resultImage.density;
        resultImage.cumulative = "(" ~ resultImage.cumulative ~ ")";
        foreach (i; 1..parts.length) {
            resultImage.joinProof(parts[i],endpoint(start),endpoint(cuts[i]),endpoint(cuts[i+1]));
            resultImage.density ~= "+" ~ parts[i].density;
            resultImage.cumulative ~= "+(" ~ parts[i].cumulative ~ ")";
        }
        resultImage.density ~= ")";
    }
    if (!resultImage.proof.length) return Report.init;
    auto literal = "Distribution.Convolution.law " ~ resultImage.pdf;
    auto law = Collected(resultImage.density ~ "·λ[@axis@]","ℝ",literal,"1",null,null,"0","1");
    law.density = resultImage.density;
    // A single inverse transports all total tests. With overlapping
    // images the join only claims equality of bounded measurable tests.
    bool single = parts.length == 1;
    auto prefix = single ? ns : IntervalImage.ns;
    auto evidence = single ? valid : resultImage.proof;
    auto args = evidence ~ " " ~ weight ~ " (fun x => " ~ image ~ ")";
    auto report = Report(law,single ? "TotalEq" : "BoundedEq",null,null,true);
    report.terms = new ObservedTerms("(" ~ prefix ~ "report " ~ args ~ ")");
    report.terms.program = true;
    report.terms.unit = "(" ~ prefix ~ "unit " ~ evidence ~ ")";
    report.lowerRay = LatticeCDF(resultImage.cumulative,resultImage.ray);
    report.lowerRay.proof = "(" ~ prefix ~ "cumulative " ~ args ~ " t)";
    return report;
}
