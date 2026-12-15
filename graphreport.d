module qsym.graphreport;

import qsym.binding : BoundOp;
import qsym.collected : Collected, outcomeType;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Rational;
import qsym.orbit : Reader;
import qsym.product : productCarrier;
import qsym.productmean : describeMoments;
import qsym.report : Report;
import qsym.types : TypeId, TypeKind;
import qsym.uniformreport : Interval, interval;

@safe:

/// Joint law supported on a line. Use the first varying output as an
/// affine coordinate. The other coordinates are point masses conditional
/// on that coordinate, even if they vary or repeat the same expression.
Report graphReport(Arena a, FunctionResult result, string axis) {
    import std.algorithm : min, max;
    import std.array : join, split;
    import std.conv : text;
    auto ty = outcomeType(result,false);
    if (ty == TypeId.init) return Report.init;
    auto b = result.bindings;
    auto t = b.typePool.view(ty);
    if (t.kind != TypeKind.vector || !t.dimension.constant || t.length < 2 || t.length > 16 ||
        b.typePool.view(t.fields[0]).kind != TypeKind.real_) return Report.init;
    auto reader = Reader(a,b);
    auto n = b.node(result.reduction.output);
    Interval source;
    if (n.op != BoundOp.distributionBind || !interval(a,b,n.a,source)) return Report.init;
    auto k = reader.node(n.b);
    if (k.op != BoundOp.lambda || reader.node(k.a).op != BoundOp.distributionDirac) return Report.init;
    auto v = reader.node(reader.node(k.a).a);
    Rational[] offsets, slopes, means;
    size_t pivot = size_t.max;
    foreach (i; 0 .. t.length) {
        Rational d,c;
        if (v.op != BoundOp.vectorCons || !reader.linear(v.a,d,c)) return Report.init;
        if (!c.zero && pivot == size_t.max) pivot = i;
        offsets ~= d;
        slopes ~= c;
        means ~= d + c*(source.lo + source.hi)/Rational(2);
        v = reader.node(v.b);
    }
    if (v.op != BoundOp.vectorNil || pivot == size_t.max) return Report.init;

    auto names = axis.split(",");
    if (names.length != t.length) {
        if (names.length > 1) return Report.init;
        names = null;
        foreach (i; 0 .. t.length) {
            string suffix;
            foreach (ch; text(i+1)) suffix ~= cast(dchar)(0x2080 + ch - '0');
            names ~= "@axis@" ~ suffix;
        }
    }
    auto y = names[pivot];
    auto c = slopes[pivot], d = offsets[pivot];
    auto lo = c*source.lo+d, hi = c*source.hi+d;
    auto target = Interval(min(lo,hi),max(lo,hi));
    auto h = target.width.inverse;
    string[] factors, terms;
    foreach (i,name; names) {
        auto m = slopes[i]/c;
        auto q = offsets[i]-m*d;
        if (q.words > 128 || m.words > 128) return Report.init;
        string value(string x, bool lean) {
            if (m.zero) return q.toString;
            auto r = m < Rational(0) ? -m : m;
            auto s = (m < Rational(0) ? "-" : "") ~ x;
            if (!r.one) s ~= (lean ? "*" : "·") ~ (r.integral ? r.toString : "(" ~ r.toString ~ ")");
            if (!q.zero) s ~= (q < Rational(0) ? "" : "+") ~ q.toString;
            return s;
        }
        terms ~= value("y",true);
        factors ~= (pivot == i ? "λ" : "δ(" ~ value(y,false) ~ ")") ~ "[" ~ name ~ "]";
    }
    auto field = "[" ~ target.lo.toString ~ "≤" ~ y ~ "∧" ~ y ~ "≤" ~ target.hi.toString ~ "]";
    if (!h.one) field ~= "·" ~ (h.integral ? h.toString : "(" ~ h.toString ~ ")");
    auto g = "(fun y : ℝ => ![" ~ terms.join(", ") ~ "])";
    auto args = target.arguments ~ " " ~ g;
    Collected law;
    law.leanType = productCarrier(a,b,ty);
    law.literal = "some (Distribution.Uniform.graph" ~ args ~ ")";
    law.display = "(" ~ field ~ ")·" ~ factors.join("·");
    law.mass = law.successMass = "1";
    describeMoments(law,b.typePool,ty,Rational(1),means);
    auto tactic = "qsym_uniform_graph" ~ source.arguments ~ " (" ~ c.toString ~ ") (" ~ d.toString ~ ")" ~ args;
    return Report(law,"Normalized",tactic,tactic,true);
}

unittest {
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    Report joint(string point, string axis) {
        FunctionSyntax syntax;
        auto expr = "bindD(weightD(λ(t:ℝ).[0≤t∧t≤1],lebesgueD()),λ(x:ℝ).δ(" ~ point ~ "))";
        return graphReport(a,syntax.run(a,expr),axis);
    }
    auto rev = joint("((3:ℝ),1-2*x,x,x)","a,b,c,d");
    assert(rev.law.display == "([-1≤b∧b≤1]·(1/2))·δ(3)[a]·λ[b]·δ(-b·(1/2)+1/2)[c]·δ(-b·(1/2)+1/2)[d]");
    assert(rev.law.mean == "(3,0,1/2,1/2)");
    auto pair = joint("(1-x,x)","x");
    assert(pair.law.display == "([0≤@axis@₁∧@axis@₁≤1])·λ[@axis@₁]·δ(-@axis@₁+1)[@axis@₂]");
    assert(!joint("(x*x,x)","p,q").law.literal.length);
    assert(!joint("((2:ℝ),1/x)","p,q").law.literal.length);
}
