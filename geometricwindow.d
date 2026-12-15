module qsym.geometricwindow;

import qsym.binding : BoundOp;
import qsym.collected : Collected, outcomeType;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Builtin, Op, Rational, Sort;
import qsym.orbit : Reader, LatticeLaw, power;
import qsym.types : TypeId;
import std.conv : text;

@safe:

/// Intersection of half-lines in one natural index. count == 0 is reserved
/// for an unbounded ray in LatticeLaw, so empty intersections are declined.
private struct Interval {
    Reader r;
    long lo, hi = long.max;

    bool intersect(uint id, bool complement = false, uint depth = 0) {
        auto n = r.node(id);
        if (depth >= 12 || n.op != BoundOp.primitive) return false;
        auto op = r.a.view(r.a.at(n.data));
        if (op.op == Op.not_) return intersect(n.a,!complement,depth+1);
        if (op.op == (complement ? Op.or_ : Op.and_))
            return intersect(n.a,complement,depth+1) && intersect(n.b,complement,depth+1);
        if (op.op != Op.builtin) return false;
        auto code = cast(Builtin)op.value;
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
                if (t > 256) return false;
                lo = t.toLong();
            }
        }
        return lo < hi;
    }
}

struct WindowReport {
    Collected law;
    string tactic, meanTactic;
}

WindowReport geometricWindow(Arena a, FunctionResult result, bool markers, bool normalize, string axis) {
    auto ty = outcomeType(result,markers);
    auto b = result.bindings;
    if (ty == TypeId.init || ty != b.scalarType(Sort.natural) || !b.integrateDiscrete())
        return WindowReport.init;
    auto bounds = Interval(Reader(a,b));
    auto id = result.reduction.output.id;
    Rational p,q;
    if (!bounds.r.geometricStep(id,p,q) || q.zero) return WindowReport.init;
    auto n = bounds.r.node(id);
    if (n.op != BoundOp.conditional) return WindowReport.init;
    bool reverse = bounds.r.node(n.b).op == BoundOp.distributionZero;
    if (!reverse && bounds.r.node(n.c).op != BoundOp.distributionZero ||
        !bounds.intersect(n.a,reverse)) return WindowReport.init;
    auto lo = bounds.lo, count = bounds.hi == long.max ? 0 : bounds.hi-lo;
    if (count > 256 || (lo+count)*q.words > 1024) return WindowReport.init;
    Rational origin, stride;
    if (!bounds.r.point(reverse ? n.c : n.b, markers ? 1 : 0, origin, stride) ||
        !origin.integral || !stride.integral || origin < Rational(0) || stride <= Rational(0))
        return WindowReport.init;
    auto lattice = LatticeLaw(origin + stride*Rational(lo),stride,p*power(q,lo),q,count);
    auto mass = lattice.mass;
    if (mass.words > 512) return WindowReport.init;
    auto w = (normalize ? lattice.initial/mass : lattice.initial).toString;
    auto r = "(" ~ q.toString ~ ")";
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
    auto args = text(" (",p,") ",r," ",lo," ",count," ",map(origin)," ");
    auto z = "(" ~ mass.toString ~ ")";
    return WindowReport(law,"qsym_window" ~ args ~ map(lattice.origin) ~ " " ~ z ~ " (" ~ w ~ ")",
        "qsym_window_mean" ~ args ~ lattice.origin.toString ~ " " ~ stride.toString ~ " " ~ z);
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
    assert(!observe("i*i<10").tactic.length);
    assert(!observe("i<2∨4<i").tactic.length);
    assert(!observe("i≤99999999999999999999999999999999999999999").tactic.length);
}
