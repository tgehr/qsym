module qsym.geometricwindow;

import qsym.binding : BoundOp;
import qsym.collected : Collected, Points, outcomeType;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Builtin, Op, Rational, Sort;
import qsym.orbit : Reader, LatticeLaw, power;
import qsym.product : ProductPrinter;
import qsym.productmean : ProductMoments;
import qsym.types : TypeId, TypeKind;
import std.conv : text;

@safe:

/// Intersection of half-lines in one natural index. count == 0 is reserved
/// for an unbounded ray in LatticeLaw, so empty intersections are declined.
package struct Interval {
    Reader r;
    long lo, hi = long.max;

    bool intersect(uint id, bool complement = false) {
        auto n = r.node(id);
        if (n.op != BoundOp.primitive) return false;
        auto op = r.a.view(r.a.at(n.data));
        if (op.op == Op.not_) return intersect(n.a,!complement);
        if (op.op == (complement ? Op.or_ : Op.and_))
            return intersect(n.a,complement) && intersect(n.b,complement);
        if (op.op != Op.builtin) return false;
        auto code = cast(Builtin)op.value;
        if (code == Builtin.nonzeroZ || code == Builtin.nonzeroN) {
            auto i = n.a;
            if (code == Builtin.nonzeroZ) {
                auto cast_ = r.node(i);
                if (cast_.op != BoundOp.primitive) return false;
                auto f = r.a.view(r.a.at(cast_.data));
                if (f.op != Op.builtin || f.value != Builtin.castNZ) return false;
                i = cast_.a;
            }
            if (!r.local(i)) return false;
            if (complement) hi = 1;
            else if (!lo) lo = 1;
            return lo < hi;
        }
        bool strict = code == Builtin.ltN || code == Builtin.ltZ;
        if (!strict && code != Builtin.leN && code != Builtin.leZ) return false;
        Rational a,b,c,d;
        if (!r.linear(n.a,a,b) || !r.linear(n.b,c,d)) return false;
        // L ≤ R and L < R both reduce to slope*i ≤ bound.
        auto slope = complement ? d-b : b-d;
        auto bound = (complement ? a-c : c-a) - Rational(strict != complement);
        if (slope.zero) return bound >= Rational(0);
        auto cut = bound/slope;
        auto t = cut.numerator/cut.denominator;
        if (slope > Rational(0)) {
            if (!cut.integral && cut < Rational(0)) --t;
            if (t >= long.max-1) return false;
            if (t+1 < hi) {
                if (t < 0) return false;
                hi = t.toLong()+1;
            }
        } else {
            if (!cut.integral && cut > Rational(0)) ++t;
            if (t > lo) {
                if (t >= long.max) return false;
                lo = t.toLong();
            }
        }
        return lo < hi;
    }
}

struct WindowReport {
    Collected law;
    string tactic, meanTactic, leanMean;
}

WindowReport geometricWindow(Arena a, FunctionResult result, bool markers, bool normalize, string axis) {
    auto ty = outcomeType(result,markers);
    auto b = result.bindings;
    if (ty == TypeId.init || !b.integrateDiscrete()) return WindowReport.init;
    auto bounds = Interval(Reader(a,b));
    auto id = result.reduction.output.id;
    Rational p,q;
    if (!bounds.r.geometricStep(id,p,q) || q.zero) return WindowReport.init;
    uint depth;
    while (bounds.r.node(id).op == BoundOp.conditional) {
        auto n = bounds.r.node(id);
        bool reverse = bounds.r.node(n.b).op == BoundOp.distributionZero;
        ++depth;
        if (!reverse && bounds.r.node(n.c).op != BoundOp.distributionZero ||
            !bounds.intersect(n.a,reverse)) return WindowReport.init;
        id = reverse ? n.c : n.b;
    }
    if (!depth) return WindowReport.init;
    auto lo = bounds.lo, count = bounds.hi == long.max ? 0 : bounds.hi-lo;
    auto valueId = id;
    foreach (_; 0 .. (markers ? 2 : 1)) {
        auto node = bounds.r.node(valueId);
        if (node.op != BoundOp.distributionDirac) return WindowReport.init;
        valueId = node.a;
    }
    auto value = b.at(valueId);
    bool fixed = !b.depends(value,0);
    Rational origin, stride;
    if (!fixed && (ty != b.scalarType(Sort.natural) || !bounds.r.linear(valueId,origin,stride) ||
        !origin.integral || !stride.integral || stride.zero ||
        origin < Rational(0) || stride < Rational(0))) return WindowReport.init;
    auto r = "(" ~ q.toString ~ ")";
    auto args = text(" (",p,") ",r," ",lo," ",count," ");
    // Avoid constructing two enormous integers only to divide them by
    // their common factor q^lo. The display policy controls expansion of
    // powers, never whether a variable output has a closed form.
    auto compact = lo+count > 128/q.words;
    if (compact && !fixed) return compactWindow(p,q,lo,count,origin,stride,markers,normalize,axis,args);
    auto lattice = LatticeLaw(origin + stride*Rational(lo),stride,
        compact ? Rational(1) : p*power(q,lo),q,count);
    auto mass = compact ? Rational(1) : lattice.mass;
    auto z = "(" ~ mass.toString ~ ")";
    if (fixed) {
        // Remove the unused summation binder before exposing product fields
        // to callers. One geometric mass weights the entire joint point.
        auto closed = b.substitute(value,b.empty(),[b.scalar(b.empty(),a.natural_(0))]);
        auto printer = ProductPrinter(a,b);
        auto carrier = printer.carrier(ty);
        string shown, literal;
        Rational[] coordinates;
        if (!carrier.length || !printer.point(closed.id,shown,literal,coordinates))
            return WindowReport.init;
        auto kind = b.typePool.view(ty).kind;
        bool product = kind == TypeKind.tuple || kind == TypeKind.vector || kind == TypeKind.unit;
        Points points;
        points.add(product ? shown : "(" ~ shown ~ ")",
            "(" ~ literal ~ ")",mass,product ? closed.id : uint.max);
        auto law = points.render(carrier,mass,Rational(0),normalize);
        if (!law.literal.length) return WindowReport.init;
        if (product) {
            ProductMoments moments;
            moments.add(mass,coordinates);
            moments.finish(law,b.typePool,ty,normalize ? mass : Rational(1));
        } else {
            law.mean = (normalize ? coordinates[0] : coordinates[0]*mass).toString;
            law.score = kind == TypeKind.boolean ? "fun x => if x then 1 else 0" : "fun x => (x : ℝ)";
        }
        auto x = "(" ~ literal ~ " : " ~ carrier ~ ")";
        if (markers) x = "(Distribution.Presentation.dirac " ~ x ~ ")";
        if (compact) {
            auto evidence = text("(Distribution.GeometricWindow.evidence",args,")");
            law.mass = law.successMass = evidence;
            string mean;
            if (!normalize) {
                auto factor = compactEvidence(p,q,lo,count) ~ "·";
                law.display = law.atoms[0] = factor ~ law.display;
                law.factors[0] = factor;
                if (law.coordinates.length) law.coordinates[0].factor = factor;
                law.literal = text("some (",evidence," •ᵐ δᵐ (",literal,"))");
                if (law.mean.length) {
                    if (!product) mean = text(evidence," * (",law.mean,")");
                    foreach (ref m; law.componentMeans) m = text(evidence," * (",m,")");
                    law.mean = factor ~ law.mean;
                }
            }
            return WindowReport(law,"qsym_compact_point" ~ args ~ x,
                "qsym_compact_point_mean" ~ args ~ x,mean);
        }
        return WindowReport(law,"qsym_window_point" ~ args ~ x ~ " " ~ z,
            "qsym_window_point_mean" ~ args ~ x ~ " " ~ z);
    }
    auto w = (normalize ? lattice.initial/mass : lattice.initial).toString;
    auto weight = "(" ~ w ~ ") * " ~ r ~ "^i";
    if (count) weight = text("if i < ",count," then ",weight," else 0");
    string point(Rational first) {
        return (first.zero ? "" : first.toString ~ " + ") ~ (stride.one ? "i" : stride.toString ~ " * i");
    }
    auto literal = "Distribution.seriesD (fun i => (" ~ weight ~ ") •ᵐ δᵐ (" ~ point(lattice.origin) ~ "))";
    auto mean = normalize ? lattice.moment/mass : lattice.moment;
    auto law = Collected(lattice.measure(axis,normalize),"ℕ",literal,mass.toString,
        "fun x => (x : ℝ)",mean.toString,"0",mass.toString);
    law.latticePMF = lattice.pmf(axis,normalize);
    law.scalarPMF = lattice.pmf(axis,normalize,true);
    string map(Rational first) {
        return "(fun i : ℕ => " ~ (markers ? "Distribution.Presentation.dirac " : "") ~
            "(" ~ point(first) ~ "))";
    }
    args ~= map(origin) ~ " ";
    return WindowReport(law,"qsym_window" ~ args ~ map(lattice.origin) ~ " " ~ z ~ " (" ~ w ~ ")",
        "qsym_window_mean" ~ args ~ lattice.origin.toString ~ " " ~ stride.toString ~ " " ~ z);
}

private string compactEvidence(Rational p, Rational q, long lo, long n) {
    auto scale = p/(Rational(1)-q);
    auto r = "(" ~ q.toString ~ ")^";
    auto z = scale.one ? "" : scale.toString;
    if (lo) z ~= (z.length ? "·" : "") ~ text(r,lo);
    if (n) z ~= (z.length ? "·" : "") ~ text("(1-",r,n,")");
    return z.length ? z : "1";
}

// Reindex the ray and cancel q^lo analytically. Neither the work nor
// the size of the resulting expression depends on the size of the window
// beyond the cost of writing the endpoints.
private WindowReport compactWindow(Rational p, Rational q, long lo, long n, Rational a,
        Rational b, bool markers, bool normalize, string axis, string args) {
    auto start = a+b*Rational(lo), stop = Rational(1)-q;
    auto law = LatticeLaw(start,b,stop,q,n);
    auto r = "(" ~ q.toString ~ ")";
    auto tail = text(r,"^",n);
    auto weight = normalize ? n ? text(stop.numerator,"/(",stop.denominator,"·(1-",tail,"))") : null :
        text(p,lo ? "·" ~ text(r,"^",lo) : "");
    if (normalize && n == 1) { weight = null; law.initial = Rational(1); }
    auto mu = (start+b*q/stop).toString;
    if (n == 1) mu = start.toString;
    else if (n) mu ~= text("-",b*Rational(n),"·",tail,"/(1-",tail,")");
    auto z = text("(Distribution.GeometricWindow.evidence",args,")");
    auto mean = text("Distribution.GeometricWindow.center ",r," ",n," ",start," ",b);
    if (!normalize) {
        auto factor = compactEvidence(p,q,lo,n);
        mu = text(factor,"·(",mu,")");
        mean = text(z," * ",mean);
    }
    string point(Rational x) {
        return (x.zero ? "" : x.toString ~ " + ") ~ (b.one ? "i" : b.toString ~ " * i");
    }
    string map(Rational x) {
        return "(fun i : ℕ => " ~ (markers ? "Distribution.Presentation.dirac " : "") ~
            "(" ~ point(x) ~ "))";
    }
    auto w = normalize ? text("(1-",r,")",n ? "/(1-"~tail~")" : "") :
        text("(",p,")*",r,"^",lo);
    auto term = text("(",w,") * ",r,"^i");
    if (n) term = text("if i < ",n," then ",term," else 0");
    auto literal = text("Distribution.seriesD (fun i => (",term,") •ᵐ δᵐ (",point(start),"))");
    auto report = Collected(law.measure(axis,false,null,weight),"ℕ",literal,z,
        "fun x => (x : ℝ)",mu,"0",z);
    report.latticePMF = law.pmf(axis,false,false,weight);
    report.scalarPMF = law.pmf(axis,false,true,weight);
    args ~= map(a) ~ " ";
    return WindowReport(report,
        "qsym_compact_window" ~ args ~ map(start),
        "qsym_compact_window_mean" ~ args ~ start.toString ~ " " ~ b.toString,mean);
}

unittest {
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    WindowReport observe(string test, bool normalize = true) {
        FunctionSyntax syntax;
        auto row = "if " ~ test ~ " then δ(δ(2*i+1)) else zeroD(Distribution(ℕ))";
        return geometricWindow(a,syntax.run(a,"sumD(λ(i:ℕ).scaleD(1/2*(1/2)^i," ~ row ~ "))"),
                               true,normalize,"r");
    }
    auto band = observe("1≤i∧i≤3");
    assert(band.law.display == "∑(i:ℕ). [i<3]·4/7·(1/2)^i·δ(3+2·i)[r]");
    assert(band.law.mass == "7/16" && band.law.mean == "29/7");
    assert(observe("1≤i∧i≤3",false).law.mean == "29/16");
    auto tail = observe("3<2*i");
    assert(tail.law.mean == "7" && tail.law.mass == "1/4");
    auto far = observe("1000000≤i");
    assert(far.law.mean == "2000003" && far.law.display == "∑(i:ℕ). (1/2)^(i+1)·δ(2000001+2·i)[r]");
    assert(observe("1999≤2*i∧i<1001").law.display == "δ(2001)[r]");
    assert(observe("1000≤i∧i<1500").law.mean == "2003-1000·(1/2)^500/(1-(1/2)^500)");
    assert(!observe("i*i<10").tactic.length);
    assert(!observe("i<2∨4<i").tactic.length);
    assert(!observe("i≤99999999999999999999999999999999999999999").tactic.length);
}

unittest {
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    FunctionSyntax syntax;
    auto term = syntax.run(a,"sumD(λ(i:ℕ).scaleD(1/2*(1/2)^i," ~
        "if i≠0∧i≤3 then δ(δ(11/7:ℝ)) else zeroD(Distribution(ℝ))))");
    auto raw = geometricWindow(a,term,true,false,"r").law;
    assert(raw.display == "7/16·δ(11/7)" && raw.mean == "11/16");
    auto normalized = geometricWindow(a,term,true,true,"r").law;
    assert(normalized.display == "δ(11/7)" && normalized.mean == "11/7");
    // A positivity rewrite must not hide a zero selector under negation.
    auto selector = syntax.run(a,"∑(i:ℕ). [i=0]·(1/2)^i");
    assert(syntax.format(a,selector) == "1");
}

unittest {
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    FunctionSyntax syntax;
    auto term = syntax.run(a,"sumD(λ(i:ℕ).scaleD(1/3*(2/3)^i," ~
        "if 2≤i then δ((3:ℝ,1/2:ℝ)) else zeroD(ℝ^2)))");
    auto raw = geometricWindow(a,term,false,false,"x,y").law;
    assert(raw.display == "4/9·δ(3,1/2)" && raw.mean == "(4/3,2/9)");
    assert(raw.coordinates.length == 1 && raw.componentMeans.length == 2);
    auto b = term.bindings;
    assert(b.context(b.at(raw.coordinates[0].value)) == b.empty());
    auto variable = syntax.run(a,"sumD(λ(i:ℕ).scaleD(1/3*(2/3)^i," ~
        "if 2≤i then δ((i,i)) else zeroD(ℕ^2)))");
    assert(!geometricWindow(a,variable,false,false,"x,y").tactic.length);
}
