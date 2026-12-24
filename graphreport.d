module qsym.graphreport;

import qsym.binding : BoundOp;
import qsym.collected : Collected, outcomeType;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Builtin, Op, Rational;
import qsym.orbit : Reader;
import qsym.product : productCarrier;
import qsym.productmean : describeMoments;
import qsym.report : Report;
import qsym.types : TypeId, TypeKind;
import qsym.uniformreport : Interval, intervalMask;

@safe:

/// Joint law supported on a line. Use the first varying output as an
/// affine coordinate. The other coordinates are point masses conditional
/// on that coordinate, even if they vary or repeat the same expression.
Report graphReport(Arena a, FunctionResult result, string axis, bool normalize = true) {
    import std.algorithm : min, max;
    import std.array : join, split;
    import std.conv : text;
    auto ty = outcomeType(result,false);
    if (ty == TypeId.init) return Report.init;
    auto b = result.bindings;
    auto t = b.typePool.view(ty);
    auto scalar = t.kind == TypeKind.real_;
    if (!scalar && (t.kind != TypeKind.vector || !t.dimension.constant || !t.length ||
        b.typePool.view(t.fields[0]).kind != TypeKind.real_)) return Report.init;
    auto count = scalar ? 1 : t.length;
    auto reader = Reader(a,b);
    auto n = b.node(result.reduction.output);
    if (n.op != BoundOp.distributionBind) return Report.init;
    auto input = reader.node(n.a), k = reader.node(n.b);
    if (input.op != BoundOp.distributionWeight || reader.node(input.b).op != BoundOp.distributionLebesgue ||
        reader.node(input.a).op != BoundOp.lambda || k.op != BoundOp.lambda) return Report.init;
    Interval source;
    Rational height;
    if (!intervalMask(a,b,reader.node(input.a).a,source,height)) return Report.init;

    // Intersect the source interval with affine inequalities in the
    // likelihood before picking the varying output coordinate.
    bool restrict(uint id) {
        if (!reader.budget) return false;
        --reader.budget;
        auto test = reader.node(id);
        if (test.op != BoundOp.primitive) return false;
        auto op = a.view(a.at(test.data)).op;
        if (op == Op.and_) return restrict(test.a) && restrict(test.b);
        if (op != Op.le) return false;
        Rational l,m,r,p;
        if (!reader.linear(test.a,l,m) || !reader.linear(test.b,r,p)) return false;
        if (m == p) return l <= r;
        auto cut = (r-l)/(m-p);
        if (cut.words > 128) return false;
        if (m > p) source.hi = min(source.hi,cut);
        else source.lo = max(source.lo,cut);
        return true;
    }
    bool weight(uint id) {
        if (!reader.budget) return false;
        --reader.budget;
        Rational factor;
        if (reader.constant(id,factor)) {
            height = height*factor;
            return height.words <= 128;
        }
        auto w = reader.node(id);
        if (w.op != BoundOp.primitive) return false;
        auto op = a.view(a.at(w.data)).op;
        if (op == Op.mask) return restrict(w.a) && weight(w.b);
        return op == Op.mul && weight(w.a) && weight(w.b);
    }
    auto point = reader.node(k.a);
    while (point.op == BoundOp.distributionScale) {
        if (!weight(point.a)) return Report.init;
        point = reader.node(point.b);
    }
    if (point.op != BoundOp.distributionDirac) return Report.init;
    if (source.lo >= source.hi || height <= Rational(0)) return Report.init;
    auto mass = source.width*height, center = (source.lo+source.hi)/Rational(2);
    if (mass.words > 128) return Report.init;
    auto v = reader.node(point.a);
    Rational[] offsets, slopes, means;
    size_t pivot = size_t.max;
    foreach (i; 0 .. count) {
        Rational d,c;
        if ((!scalar && v.op != BoundOp.vectorCons) || !reader.linear(scalar ? point.a : v.a,d,c)) return Report.init;
        if (!c.zero && pivot == size_t.max) pivot = i;
        offsets ~= d;
        slopes ~= c;
        means ~= d + c*center;
        if (!scalar) v = reader.node(v.b);
    }
    if ((!scalar && v.op != BoundOp.vectorNil) || pivot == size_t.max) return Report.init;

    auto names = axis.split(",");
    if (names.length != count) {
        if (names.length > 1) return Report.init;
        names = null;
        foreach (i; 0 .. count) {
            string suffix;
            foreach (ch; text(i+1)) suffix ~= cast(dchar)(0x2080 + ch - '0');
            names ~= "@axis@" ~ suffix;
        }
    }
    auto y = names[pivot];
    auto c = slopes[pivot], d = offsets[pivot];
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
    auto g = scalar ? "(fun y : ℝ => y)" : "(fun y : ℝ => ![" ~ terms.join(", ") ~ "])";
    Collected law;
    law.leanType = productCarrier(a,b,ty);
    auto lo = c*source.lo+d, hi = c*source.hi+d;
    auto target = Interval(min(lo,hi),max(lo,hi));
    auto h = (normalize ? Rational(1) : mass)/target.width;
    auto field = "[" ~ target.lo.toString ~ "≤" ~ y ~ "∧" ~ y ~ "≤" ~ target.hi.toString ~ "]";
    if (!h.one) field ~= "·" ~ (h.integral ? h.toString : "(" ~ h.toString ~ ")");
    auto args = target.arguments ~ " " ~ g;
    law.literal = "some (Distribution.Uniform.graph" ~ args ~ ")";
    law.display = (scalar && h.one ? field : "(" ~ field ~ ")") ~ "·" ~ factors.join("·");
    law.mass = law.successMass = mass.toString;
    if (!normalize) law.literal = text("Distribution.scaleValue (some (",mass,")) (",law.literal,")");
    auto tactic = text("qsym_weighted_graph (",mass,") (",c,") (",d,")",args);
    if (scalar) {
        law.score = "fun x => (x : ℝ)";
        law.mean = (normalize ? means[0] : mass * means[0]).toString;
    } else describeMoments(law,b.typePool,ty,normalize ? Rational(1) : mass.inverse,means);
    return Report(law,normalize ? "Normalized" : "TotalEq",tactic,tactic,true);
}

unittest {
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    Report joint(string point, string axis) {
        FunctionSyntax syntax;
        syntax.unfinished = true;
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

unittest {
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    Report weighted(string prior, string likelihood, bool normalize = true) {
        FunctionSyntax syntax;
        syntax.unfinished = true;
        auto expr = "bindD(weightD(λ(t:ℝ)." ~ prior ~ ",lebesgueD())," ~
            "λ(x:ℝ).scaleD(" ~ likelihood ~ ",δ((x,1-x))))";
        return graphReport(a,syntax.run(a,expr),"x,y",normalize);
    }
    enum box = "[0≤t∧t≤1]";
    auto clip = weighted(box,"[0≤2*x∧2*x≤1]",false);
    assert(clip.law.mass == "1/2" && clip.law.mean == "(1/8,3/8)");
    assert(!weighted(box,"[2≤x]").law.literal.length);
    assert(!weighted(box,"[x*x≤1/2]").law.literal.length);
    assert(!weighted(box,"-1").law.literal.length);
}
