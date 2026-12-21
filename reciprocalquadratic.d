module qsym.reciprocalquadratic;

import qsym.binding : BoundOp;
import qsym.boundpolynomial : Coefficients, multiply, readPolynomial;
import qsym.collected : Collected, outcomeType;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Op, Rational, Sort;
import qsym.orbit : Reader;
import qsym.report : Report;
import qsym.uniformreport : Interval, interval;
import std.conv : text;

@safe:

private alias Q = Rational;

// Guards can refer to the factored or expanded denominator. Collect a
// polynomial independently from each of the test and the payload, then
// require proportionality. In particular extra exclusions cannot be
// hidden in an otherwise valid inverse.
private bool factors(ref Reader r, uint id, bool tests, ref Coefficients p, uint depth = 0) {
    if (depth > 24 || !r.budget) return false;
    --r.budget;
    auto n = r.node(id);
    Q c;
    if (!tests && r.constant(id,c)) {
        if (c.zero || c.words > 32) return false;
        foreach (ref x; p) x = x/c;
    } else {
        if (n.op != BoundOp.primitive) return false;
        auto op = r.a.view(r.a.at(n.data)).op;
        if (op == (tests ? Op.and_ : Op.mul))
            return factors(r,n.a,tests,p,depth+1) && factors(r,n.b,tests,p,depth+1);
        if (op != (tests ? Op.nonzero : Op.inv)) return false;
        Coefficients q;
        if (!readPolynomial(r,n.a,q) || !multiply(p,q)) return false;
    }
    foreach (x; p) if (x.words > 32) return false;
    return true;
}

package Report reciprocalQuadratic(Arena a, FunctionResult result) {
    auto b = result.bindings;
    if (b is null || result.lowered || result.exhausted || result.scalarOnly ||
        outcomeType(result,true) != b.scalarType(Sort.real_)) return Report.init;
    Reader r = Reader(a,b);
    auto d = b.node(result.reduction.output);
    Interval box;
    if (d.op != BoundOp.distributionBind || !interval(a,b,d.a,box)) return Report.init;
    auto k = r.node(d.b);
    if (k.op != BoundOp.lambda) return Report.init;
    auto row = r.node(k.a);
    if (row.op != BoundOp.conditional ||
        r.node(row.c).op != BoundOp.distributionDirac ||
        r.node(r.node(row.c).a).op != BoundOp.distributionZero ||
        r.node(row.b).op != BoundOp.distributionDirac ||
        r.node(r.node(row.b).a).op != BoundOp.distributionDirac) return Report.init;
    Coefficients p, guards;
    p[0] = guards[0] = Q(1);
    if (!factors(r,row.a,true,guards) || !factors(r,r.node(r.node(row.b).a).a,false,p) ||
        p[2].zero || !p[3].zero || guards[2].zero) return Report.init;
    foreach (i,c; p) if (c*guards[2] != guards[i]*p[2]) return Report.init;

    auto l = box.lo, h = box.hi;
    Q f(Q x) { return (p[2]*x+p[1])*x+p[0]; }
    Q slope(Q x) { return Q(2)*p[2]*x+p[1]; }
    // On a monotone branch, equal slope signs exclude critical points.
    // A zero of the denominator can only be the single excluded endpoint.
    auto u = f(l), v = f(h);
    if (slope(l)*slope(h) <= Q(0) || u*v < Q(0)) return Report.init;
    auto pole = u.zero ? l : h;
    if (v < u) { auto t = u; u = v; v = t; }
    enum y = "@axis@";
    string support = u.zero ? text(v.inverse,"≤",y) :
        v.zero ? text(y,"≤",u.inverse) : text(v.inverse,"≤",y,"∧",y,"≤",u.inverse);
    auto disc = p[1]*p[1] - Q(4)*p[0]*p[2], step = Q(4)*p[2];
    auto inside = (disc.zero ? "" : disc.toString ~ (step < Q(0) ? "" : "+")) ~
        (step.one ? "" : step == Q(-1) ? "-" : text(step,"·")) ~ y ~ "⁻¹";
    auto value = (box.width.one ? "" : text(box.width.inverse,"·")) ~
        "(" ~ y ~ "^2)⁻¹·sqrt(" ~ inside ~ ")⁻¹";
    auto density = "([" ~ support ~ "]·(" ~ value ~ "))";

    enum ns = "Distribution.ImageDensity.Quadratic.Arc.";
    auto arc = text("(",ns,"mk",box.arguments," (",p[2],") (",p[1],") (",p[0],"))");
    auto literal = "Distribution.Convolution.law (" ~ ns ~ "inversePdf " ~ arc ~ ")";
    auto law = Collected(density ~ "·λ[@axis@]","ℝ",literal,"1",null,null,"0","1");
    law.density = density;
    auto args = "(p := " ~ arc ~ ") (by qsym_arc_valid)";
    auto tactic = text("qsym_uniform_eval\n  exact ",ns,"report ",args," (",pole,")",
        " (by qsym_uniform_weight",box.arguments,") (by qsym_arc_rows) (by qsym_arc_value)");
    auto mass = "unfold errorProbability\n  rw [Distribution.Marks.mass]\n  exact " ~ ns ~ "unit " ~ args;
    return Report(law,"MarkedBoundedEq",tactic,null,true,mass);
}
