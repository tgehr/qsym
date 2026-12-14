module qsym.mixedreport;

import qsym.binding : BoundNode, BoundOp;
import qsym.collected : Collected;
import qsym.functional : FunctionResult;
import qsym.gaussianreport : Gaussian, returnsSum, weight;
import qsym.ir : Arena, Rational;
import qsym.types : TypeKind;
import qsym.uniformreport : Interval, interval;

@safe:

struct MixedReport {
    Collected law;
    string tactic;
}

private string density(Gaussian g, Interval u) {
    import qsym.ir : Builtin, Session, Sort;
    import qsym.simplify : simplify;
    import qsym.spec : Parameter;
    import qsym.text : Syntax;
    auto syntax = Syntax([Parameter("@axis@",Sort.real_)]);
    auto session = Session.open(), a = session.arena;
    auto z = a.variable(Sort.real_,0);
    auto height = a.real_((Rational(2)*u.width).inverse);
    auto width = a.call(Builtin.sqrtR,[a.real_(Rational(2)*g.variance)]);
    string endpoint(Rational t) {
        auto argument = a.div(a.sub(z,a.real_(g.mean+t)),width);
        auto value = a.mul(height,a.call(Builtin.erfR,[argument]));
        return syntax.format(a,simplify(a,value).output);
    }
    return "(" ~ endpoint(u.lo) ~ "-" ~ endpoint(u.hi) ~ ")";
}

/// Observe the sum in either sampling order. Only constant normalized
/// densities qualify, so the inner draw is independent of the outer draw.
MixedReport mixedReport(Arena a, FunctionResult result) {
    auto b = result.bindings;
    if (b is null || result.scalarOnly || result.lowered || result.exhausted)
        return MixedReport.init;
    auto d = result.reduction.output;
    auto ty = b.typePool.view(b.type(d));
    if (b.context(d) != b.empty() || ty.kind != TypeKind.distribution ||
        b.typePool.view(ty.fields[0]).kind != TypeKind.real_) return MixedReport.init;
    BoundNode node(uint id) { return b.node(b.at(id)); }
    auto first = b.node(d);
    if (first.op != BoundOp.distributionBind || node(first.b).op != BoundOp.lambda)
        return MixedReport.init;
    auto second = node(node(first.b).a);
    if (second.op != BoundOp.distributionBind || node(second.b).op != BoundOp.lambda ||
        !returnsSum(a,b,node(second.b).a)) return MixedReport.init;
    Gaussian g;
    Interval u;
    string tactic;
    if (weight(a,b,node(first.a),g) && interval(a,b,second.a,u))
        tactic = "qsym_gauss_uniform";
    else if (interval(a,b,first.a,u) && weight(a,b,node(second.a),g))
        tactic = "qsym_uniform_gauss";
    else return MixedReport.init;
    auto args = " (" ~ g.mean.toString ~ ") (" ~ g.variance.toString ~ ")" ~ u.arguments;
    auto pdf = density(g,u);
    auto law = Collected(pdf ~ "·λ[@axis@]","ℝ",
        "Distribution.Convolution.law (Distribution.Mixed.sumPdf" ~ args ~ ")",
        "1","fun x => (x : ℝ)",(g.mean+(u.lo+u.hi)/Rational(2)).toString,"0","1");
    law.density = pdf;
    return MixedReport(law,tactic ~ args);
}

unittest {
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    MixedReport sum(string left, string right, string output = "x+y") {
        FunctionSyntax syntax;
        string draw(string f) { return "weightD(λ(t:ℝ)." ~ f ~ ",lebesgueD())"; }
        auto input = "bindD(" ~ draw(left) ~ ",λ(x:ℝ).bindD(" ~ draw(right) ~
            ",λ(y:ℝ).δ(" ~ output ~ ")))";
        return mixedReport(a,syntax.run(a,input));
    }
    enum normal = "exp(-(t-1)^2/4)/sqrt(4*π)";
    enum uniform = "[-1≤t∧t≤2]*(1/3:ℝ)";
    auto forward = sum(normal,uniform);
    auto reverse = sum(uniform,normal,"y+x");
    assert(forward.tactic == "qsym_gauss_uniform (1) (2) (-1) (2)");
    assert(reverse.tactic == "qsym_uniform_gauss (1) (2) (-1) (2)");
    assert(forward.law.display == reverse.law.display && forward.law.mean == "3/2");
    assert(forward.law.display == "(1/6·erf(@axis@·(1/2))-1/6·erf(@axis@·(1/2)-3/2))·λ[@axis@]");
    assert(!sum(normal,uniform,"x+x").tactic.length);
    assert(!sum(normal,uniform,"x*y").tactic.length);
    assert(!sum(normal,"[x≤t∧t≤x+1]*(1:ℝ)").tactic.length);
    assert(!sum(uniform,"exp(-(t-x)^2/4)/sqrt(4*π)").tactic.length);
    assert(!sum(normal,"[-1≤t∧t≤2]*(1/2:ℝ)").tactic.length);
    assert(!sum("exp(-(t-1)^2/4)/sqrt(2*π)",uniform).tactic.length);
}
