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

/// Put x ↦ ax³+bx²+cx+d in the form g(u³+3εu)+m with
/// u=(x-o)/s, s>0, and ε in {-1,0,1}. Keep exact rational parameters.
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
    auto scale = Q(1);
    if (!delta.zero) {
        auto s = simplify(a,a.call(Builtin.sqrtR,[a.real_(abs(delta))]));
        if (s.exhausted || !a.isNumber(s.output)) return Report.init;
        scale = a.number(s.output).re;
        if (scale <= Q(0) || scale*scale != abs(delta)) return Report.init;
    }
    auto gain = p[3]*scale*scale*scale;
    if (offset.words > 128 || gain.words > 128) return Report.init;
    auto nz = Closed.differ(text("(",gain,")"),"0"), pos = Closed.positive(text("(",scale,")"));
    if (!nz.length || !pos.length) return Report.init;
    enum ns = "Distribution.CubicImage.Sheet.";
    // Verify both endpoint coordinates, and verify the proposed change
    // of variables against the actual Dirac body, including its casts.
    string coord(string x) { return text("((",x," - (",center,")) / (",scale,"))"); }
    auto u = coord("x"), sign = delta.zero ? "0" : delta > Q(0) ? "1" : "(-1)";
    auto body = text("(",gain,") * (",u," ^ 3 + 3 * ",sign," * ",u,") + (",offset,")");
    auto image = pointProof(a,b,k.a,["x"],body);
    auto weight = OpenEvaluation(a,b,new RealTerms,null).uniform(r.node(r.node(d.a).a).a,box.lo,box.hi);
    if (!image.length || !weight.length) return Report.init;

    IntervalImage piece(Interval part, out string valid) {
        auto l = (part.lo-center)/scale, h = (part.hi-center)/scale;
        string shape, fn, inv;
        auto factor = Q(2);
        if (delta.zero) {
            shape = "cube"; fn = "cbrt"; factor = Q(1);
        } else if (delta > Q(0)) {
            shape = "rising"; fn = "sinh"; inv = "asinh";
        } else if (l >= Q(-1) && h <= Q(1)) {
            shape = "middle"; fn = "sin"; inv = "asin"; factor = Q(-2);
        } else if (l >= Q(1) || h <= Q(-1)) {
            shape = l >= Q(1) ? "right" : "left";
            if (shape == "left") factor = Q(-2);
            if (l >= Q(2) || h <= Q(-2)) { fn = "cosh"; inv = "acosh"; }
            else if (l >= Q(-2) && h <= Q(2)) { fn = "cos"; inv = "acos"; }
        } else return IntervalImage.init;

        auto left = eval(part.lo), right = eval(part.hi);
        bool increasing = left < right;
        auto lo = increasing ? left : right, hi = increasing ? right : left;
        if (lo.words > 128 || hi.words > 128)
            return IntervalImage.init;
        string inverse(string x) {
            auto arg = offset.zero ? x : "(" ~ x ~ plus(-offset) ~ ")";
            auto v = coefficient((shape == "left" ? Q(-1) : Q(1))/(gain*abs(factor))) ~ arg;
            if (!fn.length) return "(if " ~ v ~ "<1 then cos(acos(" ~ v ~
                ")/3) else cosh(acosh(" ~ v ~ ")/3))";
            return fn ~ "(" ~ (inv.length ? inv ~ "(" ~ v ~ ")/3" : v) ~ ")";
        }

        enum y = "@axis@";
        auto jac = Q(3) * abs(gain) * part.width / scale;
        auto square = coefficient(jac * factor * factor) ~ inverse(y) ~ "^2";
        auto divisor = shape == "middle" ? text(jac,"-",square) :
                       square ~ (delta.zero ? "" : plus(delta > Q(0) ? jac : -jac));
        auto support = text(lo,"<",y,"∧",y,"<",hi,delta.zero ? text("∧",y,"≠",offset) : "");
        auto density = "(if " ~ support ~ " then 1/(" ~ divisor ~ ") else 0)";

        auto sheet = text("(",ns,"mk .",shape,part.arguments," (",center,") (",scale,") (",gain,") (",offset,"))");
        string inside(Q x) {
            auto v = coord(text("(",x,")"));
            if (shape == "right") return Closed.atMost("1",v);
            if (shape == "left") return Closed.atMost(v,"-1");
            if (shape != "middle") return "True.intro";
            auto lower = Closed.atMost("-1",v), upper = Closed.atMost(v,"1");
            return lower.length && upper.length ? "(And.intro " ~ lower ~ " " ~ upper ~ ")" : null;
        }
        auto low = inside(part.lo), high = inside(part.hi);
        if (!low.length || !high.length) return IntervalImage.init;
        valid = text("(p := ",sheet,") (And.intro ",part.ordered," (And.intro ",pos,
                          " (And.intro ",nz," (And.intro ",low," ",high,"))))");
        auto diff = increasing ? center-part.lo : part.hi-center;
        auto slope = (increasing ? factor : -factor)*scale;
        auto distance = (diff.zero ? "" : diff.toString ~ (slope < Q(0) ? "" : "+")) ~
            coefficient(slope) ~ inverse(axis);
        auto cdf = text("if ",axis,"≤",lo," then 0 else if ",hi,"≤",axis," then 1 else ",
            coefficient(part.width.inverse),"(",distance,")");
        return IntervalImage(part,density,cdf,"(" ~ ns ~ "pdf " ~ sheet ~ ")",
            "(" ~ ns ~ "cdf " ~ sheet ~ ")","(" ~ ns ~ "chart " ~ valid ~ ")");
    }

    // Critical points separate monotone pieces. Cuts strictly inside
    // the input interval are the only ones that change the source law.
    IntervalImage[] parts;
    auto from = box.lo;
    string valid;
    if (delta < Q(0)) foreach (cut; [center-scale, center+scale]) {
        if (from < cut && cut < box.hi) {
            parts ~= piece(Interval(from,cut),valid);
            from = cut;
        }
    }
    parts ~= piece(Interval(from,box.hi),valid);
    auto resultImage = IntervalImage.combine(parts);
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
