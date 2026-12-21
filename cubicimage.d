module qsym.cubicimage;

import qsym.binding : BoundOp;
import qsym.boundpolynomial : Coefficients, readPolynomial;
import qsym.collected : Collected, outcomeType;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Builtin, Rational, Sort;
import qsym.orbit : Reader, LatticeCDF;
import qsym.report : Report;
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
    auto l = (box.lo-center)/scale, h = (box.hi-center)/scale;
    string shape, fn, inv;
    auto factor = Q(2);
    if (delta.zero) {
        shape = "cube"; fn = "cbrt"; factor = Q(1);
    } else if (delta > Q(0)) {
        shape = "rising"; fn = "sinh"; inv = "asinh";
    } else if (l >= Q(-1) && h <= Q(1)) {
        shape = "middle"; fn = "sin"; inv = "asin"; factor = Q(-2);
    } else if (l >= Q(2) || h <= Q(-2)) {
        shape = l >= Q(2) ? "right" : "left"; fn = "cosh"; inv = "acosh";
        if (shape == "left") factor = Q(-2);
    } else return Report.init;

    auto left = eval(box.lo), right = eval(box.hi);
    bool increasing = left < right;
    auto lo = increasing ? left : right, hi = increasing ? right : left;
    if (lo.words > 128 || hi.words > 128 || offset.words > 128 || gain.words > 128)
        return Report.init;
    string inverse(string x) {
        auto arg = offset.zero ? x : "(" ~ x ~ plus(-offset) ~ ")";
        auto v = coefficient((shape == "left" ? Q(-1) : Q(1))/(gain*abs(factor))) ~ arg;
        return fn ~ "(" ~ (inv.length ? inv ~ "(" ~ v ~ ")/3" : v) ~ ")";
    }

    enum y = "@axis@";
    auto jac = Q(3) * abs(gain) * box.width / scale;
    auto square = coefficient(jac * factor * factor) ~ inverse(y) ~ "^2";
    auto divisor = shape == "middle" ? text(jac,"-",square) :
                   square ~ (delta.zero ? "" : plus(delta > Q(0) ? jac : -jac));
    auto support = text(lo,"<",y,"∧",y,"<",hi,delta.zero ? text("∧",y,"≠",offset) : "");
    auto density = "(if " ~ support ~ " then 1/(" ~ divisor ~ ") else 0)";

    enum ns = "Distribution.CubicImage.Sheet.";
    auto sheet = text("(",ns,"mk .",shape,box.arguments," (",center,") (",scale,") (",gain,") (",offset,"))");
    auto literal = "Distribution.Convolution.law (" ~ ns ~ "pdf " ~ sheet ~ ")";
    auto law = Collected(density ~ "·λ[@axis@]","ℝ",literal,"1",null,null,"0","1");
    law.density = density;
    auto valid = "(p := " ~ sheet ~ ") (by qsym_cubic_valid)";
    auto args = valid ~ " (by qsym_uniform_weight" ~ box.arguments ~ ") (by qsym_cubic_point)";
    auto report = Report(law,"TotalEq","qsym_uniform_eval\n  exact " ~ ns ~ "report " ~ args,
                         null,true,"exact " ~ ns ~ "unit " ~ valid);
    auto diff = increasing ? center-box.lo : box.hi-center;
    auto slope = (increasing ? factor : -factor)*scale;
    auto distance = (diff.zero ? "" : diff.toString ~ (slope < Q(0) ? "" : "+")) ~
        coefficient(slope) ~ inverse(axis);
    auto cdf = text("if ",axis,"≤",lo," then 0 else if ",hi,"≤",axis," then 1 else ",
        coefficient(box.width.inverse),"(",distance,")");
    report.lowerRay = LatticeCDF(cdf,"(" ~ ns ~ "cdf " ~ sheet ~ ")",
        "qsym_uniform_eval\n  exact " ~ ns ~ "cumulative " ~ args ~ " t");
    return report;
}
