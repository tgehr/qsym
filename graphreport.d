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

/// Accumulate the nonconstant part of the log density. The constant
/// amplitude cancels only after its strict positivity has been checked.
private struct LogWeight {
    Rational linear, quadratic;
    bool observedImage;

    // A sensor Z|x ~ N(m + n*x, v) read through a*Z + b*x + c
    // has an affine residual at any affine observation. Its constant
    // Jacobian and Gaussian normalizer cancel in a normalized query.
    bool sensor(ref Reader r, uint source, uint observed) {
        import qsym.gaussianreport : Gaussian, kernel;
        auto draw = r.node(source);
        if (draw.op != BoundOp.distributionBind) return false;
        auto prior = r.node(draw.a), k = r.node(draw.b);
        if (prior.op != BoundOp.distributionWeight || r.node(prior.b).op != BoundOp.distributionLebesgue ||
            r.node(prior.a).op != BoundOp.lambda || k.op != BoundOp.lambda) return false;
        auto point = r.node(k.a);
        Reader.Affine f;
        auto mean = new Reader.Affine;
        Gaussian g;
        Rational d, e;
        if (point.op != BoundOp.distributionDirac || !r.affine(point.a,2,f) || f.slope[0].zero ||
            !r.linear(observed,d,e) || !kernel(r.a,r.b,r.node(r.node(prior.a).a),g,2,mean)) return false;
        auto a = f.slope[0];
        auto offset = (d - f.offset)/a - mean.offset;
        auto slope = (e - f.slope[1])/a - mean.slope[0];
        if (offset.words > 128 || slope.words > 128) return false;
        linear = linear - offset*slope/g.variance;
        quadratic = quadratic - slope*slope/(Rational(2)*g.variance);
        observedImage = true;
        return linear.words <= 128 && quadratic.words <= 128;
    }

    bool factor(ref Reader r, uint id) {
        import qsym.gaussianreport : square;
        if (!r.budget) return false;
        --r.budget;
        auto w = r.node(id);
        if (w.op == BoundOp.scalar) {
            Rational q;
            int k;
            return square(r.a,w.data,q,k,r.budget);
        }
        if (w.op == BoundOp.distributionDensityAt) return sensor(r,w.a,w.b);
        if (w.op != BoundOp.primitive) return false;
        auto op = r.a.view(r.a.at(w.data));
        if (op.op == Op.mul) return factor(r,w.a) && factor(r,w.b);
        if (op.op != Op.builtin || op.value != Builtin.expR) return false;
        Rational a,b,c;
        if (!r.b.quadraticWeight(w.a,a,b,c)) return false;
        linear = linear+b;
        quadratic = quadratic+a;
        return linear.words <= 128 && quadratic.words <= 128;
    }
}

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
    auto prior = reader.node(input.a).a;
    auto gaussian = !intervalMask(a,b,prior,source,height);
    LogWeight log;
    if (gaussian && (!normalize || !log.factor(reader,prior))) return Report.init;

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
        if (!(gaussian ? log.factor(reader,point.a) : weight(point.a))) return Report.init;
        point = reader.node(point.b);
    }
    if (point.op != BoundOp.distributionDirac) return Report.init;
    Rational mass, center, variance;
    if (gaussian) {
        if (log.quadratic >= Rational(0)) return Report.init;
        variance = Rational(-1)/(Rational(2)*log.quadratic);
        center = log.linear*variance;
    } else {
        if (source.lo >= source.hi || height <= Rational(0)) return Report.init;
        mass = source.width*height;
        if (mass.words > 128) return Report.init;
        center = (source.lo+source.hi)/Rational(2);
    }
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
    string tactic;
    if (gaussian) {
        import qsym.gaussianreport : density;
        auto m = means[pivot], v1 = variance*c*c;
        if (m.words > 128 || v1.words > 128) return Report.init;
        law.literal = text("some (Distribution.Gaussian.graph (",m,") (",v1,") ",g,")");
        import qsym.mixedreport : gaussianDensity;
        import std.array : replace;
        auto pdf = log.observedImage ? gaussianDensity(m,v1).replace("@axis@",y) : density(m,v1,y);
        law.display = pdf ~ "·" ~ factors.join("·");
        tactic = text("qsym_gaussian_graph (",m,") (",v1,") (",c,") (",d,") ",g);
    } else {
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
        tactic = text("qsym_weighted_graph (",mass,") (",c,") (",d,")",args);
    }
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
    enum bell = "exp(-t^2/2)/sqrt(2*π)";
    auto shifted = weighted(bell,"exp(-(x-2)^2/2)");
    assert(shifted.law.display == "(sqrt(π)⁻¹·exp(-(x-1)^2))·λ[x]·δ(-x+1)[y]");
    assert(shifted.law.mean == "(1,0)");
    auto constant = weighted(bell,"exp(-(x-x)^2/2)");
    assert(constant.law.mean == "(0,1)");
    string read(string f) {
        return "densityAtD(bindD(weightD(λ(t:ℝ)." ~ bell ~ ",lebesgueD()),λ(z:ℝ).δ(" ~ f ~ ")),(4:ℝ))";
    }
    auto sensor = weighted(bell,read("3*x-2*z"));
    assert(sensor.law.mean == "(12/13,1/13)",sensor.law.mean);
    assert(!weighted(bell,read("3*x-2*z"),false).law.literal.length);
    assert(!weighted(bell,read("x*z")).law.literal.length);
    // A positive likelihood need not give integrable evidence.
    assert(!weighted(bell,"exp(x^2/2)").law.literal.length);
    assert(!weighted(bell,"exp(x^2)").law.literal.length);
    assert(!weighted(bell,"exp(-x^4)").law.literal.length);
    assert(!weighted(bell,"-exp(-(x-2)^2/2)").law.literal.length);
}
