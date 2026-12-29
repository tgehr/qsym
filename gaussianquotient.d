module qsym.gaussianquotient;

import qsym.binding : BoundOp;
import qsym.collected : Collected, outcomeType;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Builtin, Op, Rational, Sort;
import qsym.normalreport : Amount;
import qsym.openvalue : OpenValue;
import qsym.realterm : Closed;
import qsym.report : ObservedTerms, Report;
import qsym.sampletrace : SampleTrace;
import std.conv : text;

@safe:

private alias Q = Rational;

private string lit(Q x) { return text("(",x,")"); }

private string density(Q v, Q c, string r) {
    string times(Q x) { return x.one ? "" : text(x,"·"); }
    auto scale = Amount.radical(v).times(Q(8)/(c < Q(0) ? -c : c)).display;
    return text("(if ",r,"=0 then 3/sqrt(",times(Q(2)*c*c/v),"π) else ",
        scale == "1" ? "" : scale ~ "·","meijerG([-1/4,-3/4],[],[0],[],",
        times(Q(8)*v/(c*c)),r,"^2)/π^(3/2))");
}

/// The checked source trace is shared by law and expectation. A normalized
/// mean uses the source probability law via bounded truncations. Do not
/// substitute it for a raw, pointwise-defined iterated integral.
private Report observed(ref SampleTrace p, string axis, bool mean, string family, string model,
                        string terminal, string assumptions, string mass, string pdf, string target) {
    auto ns = "Distribution.Gaussian." ~ family ~ ".";
    auto terms = new ObservedTerms;
    terms.claim = text("Distribution.SampleTrace.Same @answer@ (",ns,"model ",model,")");
    terms.evaluation = p.finishMarked("(" ~ ns ~ terminal ~ ")");
    terms.law = text("(",ns,"report (evaluated γ ξ ρ) ",assumptions,")");
    terms.unit = text("((",ns,"law ",assumptions,").mass.symm.trans (",ns,"mass ",mass,"))");
    if (mean) {
        terms.meanClaim = "Distribution.LawMean (Distribution.bindValue @d@ (some some)) @mean@";
        terms.mean = text("(",ns,"expected (evaluated γ ξ ρ) ",assumptions,")");
    }
    auto law = Collected(pdf ~ "·λ[" ~ axis ~ "]","ℝ",
        text("Distribution.Convolution.law (",ns,"density",target,")"),"1",
        mean ? "fun x => (x : ℝ)" : null,mean ? "0" : null,"0","1");
    law.density = pdf;
    auto report = Report(law,"MarkedBoundedEq",null,null,true);
    report.terms = terms;
    if (mean) report.leanMean = "0";
    return report;
}

/// Compare the two guards, the denominator and the linear form against
/// the same orthogonal projection. The source can compute its variance
/// with centered differences or expanded products.
private Report student(ref SampleTrace p, string axis, bool mean) {
    auto v = p.normals[0].variance;
    foreach (g; p.normals) if (g.variance != v) return Report.init;
    auto outer = p.node(p.terminal);
    if (outer.op != BoundOp.conditional || !p.primitive(outer.a,Op.le) || !p.failure(outer.c))
        return Report.init;
    auto inner = p.node(outer.b);
    if (inner.op != BoundOp.conditional || !p.primitive(inner.a,Op.nonzero) || !p.failure(inner.c))
        return Report.init;
    auto guard = p.node(inner.b);
    if (guard.op != BoundOp.guard || !p.primitive(guard.a,Op.lt)) return Report.init;
    auto test = p.node(outer.a), strict = p.node(guard.a);
    if (strict.a != test.a || strict.b != test.b) return Report.init;
    auto result = p.inside(guard.b,BoundOp.distributionDirac);
    if (result == p.absent) return Report.init;
    auto value = p.inside(result,BoundOp.distributionDirac);
    if (value == p.absent || !p.primitive(value,Op.mul)) return Report.init;
    auto m = p.node(value);
    bool scaled = p.primitive(m.b,Op.mul);
    auto inverse = scaled ? p.node(m.b).b : m.b;
    if (!p.primitive(inverse,Op.inv) || !p.builtin(p.node(inverse).a,Builtin.sqrtR)) return Report.init;
    auto radicand = p.node(p.node(inverse).a).a;
    auto x = p.names[0], y = p.names[1], z = p.names[2];
    auto sum = text("(",x," + ",y," + ",z,")");
    auto residual = text("((",x," - ",y,")^2 / 2 + (",x," + ",y," - 2 * ",z,")^2 / 6)");
    auto e = p.evaluation;
    string prove(uint id, string target) {
        auto t = e.term(id);
        if (t.kind != OpenValue.Kind.real_ || !t.plain || !t.form.poly.known) return null;
        auto goal = e.reals.read(target);
        if (!goal.poly.known || goal.poly.key != t.form.poly.key) return null;
        return e.shown(t,goal);
    }
    auto proof = text(scaled ? "terminal " : "terminalDirect ",x," ",y," ",z);
    foreach (h; [prove(test.a,"(-(3 / 2)) * " ~ residual),prove(test.b,"0"),
                 prove(p.node(inner.a).a,"(3 / 2) * " ~ residual),
                 prove(m.a,scaled ? sum ~ " / 3" : "2 * " ~ sum),
                 scaled ? prove(p.node(m.b).a,"6") : " ",prove(radicand,"6 * " ~ residual)]) {
        if (!h.length) return Report.init;
        proof ~= " " ~ h;
    }
    auto hv = Closed.positive(lit(v));
    if (!hv.length) return Report.init;
    auto pdf = text("(((1/2·",axis,"^2+1)^(3/2))⁻¹·sqrt(2·π)⁻¹·(1/2)·sqrt(π))");
    return observed(p,axis,mean,"Student",lit(v),proof,hv,hv,pdf,null);
}

/// Rotate two equal-variance draws to sum and difference. The other
/// independent coordinates must have the variance of that difference.
/// Check both polynomials after substituting intermediate source values.
package Report gaussianQuotient(Arena a, FunctionResult program, string axis, bool mean) {
    auto b = program.bindings;
    if (b is null || outcomeType(program,true) != b.scalarType(Sort.real_)) return Report.init;
    SampleTrace p;
    if (!p.read(a,program,true,4,true) || p.boxes.length) return Report.init;
    foreach (g; p.normals)
        if (!g.mean.zero || g.variance.words > 32 || g.variance <= Q(0)) return Report.init;
    if (p.normals.length == 3) return student(p,axis,mean);
    if (p.normals.length != 4) return Report.init;
    auto s = p.normals[0].variance, v = p.normals[2].variance;
    if (s*Q(2) != v) return Report.init;
    foreach (i,g; p.normals)
        if (g.variance != (i < 2 ? s : v)) return Report.init;
    auto last = p.inside(p.terminal,BoundOp.distributionDirac);
    if (last == p.absent) return Report.init;
    auto branch = p.node(last);
    if (branch.op != BoundOp.conditional || !p.primitive(branch.a,Op.nonzero) ||
        p.node(branch.c).op != BoundOp.distributionZero) return Report.init;
    auto body = p.inside(branch.b,BoundOp.distributionDirac);
    if (body == p.absent || !p.primitive(body,Op.mul)) return Report.init;
    auto q = p.node(branch.a).a;
    auto product = p.node(body);
    if (!p.primitive(product.b,Op.inv) || p.node(product.b).a != q) return Report.init;
    auto e = p.evaluation;
    auto n = e.term(product.a), d = e.term(q);
    if (!n.plain || !d.plain || n.kind != OpenValue.Kind.real_ || d.kind != OpenValue.Kind.real_ ||
        !n.form.poly.known || n.form.poly.parts.length != 2 || !d.form.poly.known) return Report.init;
    auto c = n.form.poly.parts[0].factor;
    if (c.zero || c.words > 32) return Report.init;
    auto sum = text("(",p.names[0]," + ",p.names[1],")");
    auto squares = text("((",p.names[0]," - ",p.names[1],")^2 + ",p.names[2],"^2 + ",p.names[3],"^2)");
    auto numerator = e.reals.read(lit(c) ~ " * " ~ sum), denominator = e.reals.read(squares);
    if (!numerator.poly.known || !denominator.poly.known || numerator.poly.key != n.form.poly.key ||
        denominator.poly.key != d.form.poly.key) return Report.init;
    auto hn = e.shown(n,numerator), hq = e.shown(d,denominator);
    auto hs = Closed.equal(lit(s),lit(v) ~ " / 2");
    auto hv = Closed.positive(lit(v)), hc = Closed.differ(lit(c),"0");
    if (!hn.length || !hq.length || !hs.length || !hv.length || !hc.length) return Report.init;
    auto terminal = text("terminal ",lit(c)," ",sum," ",squares," ",hn," ",hq);
    return observed(p,axis,mean,"Ratio",text(lit(s)," ",lit(v)," ",lit(c)),terminal,
        text(hs," ",hv," ",hc),text(hs," ",hv),density(v,c,axis),text(" ",lit(v)," ",lit(c)));
}
