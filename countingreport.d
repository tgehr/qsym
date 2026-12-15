module qsym.countingreport;

import qsym.binding : BoundOp;
import qsym.collected : Collected, outcomeType;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Rational, Sort;
import qsym.orbit : LatticeLaw, Reader, latticeLaw;
import qsym.types : TypeId;

@safe:

/// Each independent geometric row multiplies the generating function
/// by p/(1-q*z). Verify the resulting sequence v against the previous
/// one w by v(0) = p*w(0), v(n+1) = q*v(n)+p*w(n+1). Both repeated
/// and unequal rates use the same proof.
struct CountingReport {
    Collected law;
    string tactic;
}

CountingReport countingReport(Arena a, FunctionResult result, bool markers, string axis) {
    auto ty = outcomeType(result,markers);
    auto b = result.bindings;
    if (ty == TypeId.init || ty != b.scalarType(Sort.natural) || !b.integrateDiscrete())
        return CountingReport.init;
    auto read = Reader(a,b);
    auto d = result.reduction.output;
    auto id = d.id;
    LatticeLaw[] steps;
    while (read.node(id).op == BoundOp.distributionSum) {
        Rational p,q;
        if (steps.length == 8 || !read.geometricStep(id,p,q) ||
            q.zero || p+q != Rational(1)) return CountingReport.init;
        steps ~= LatticeLaw(Rational(0),Rational(1),p,q);
    }
    if (steps.length < 2) return CountingReport.init;
    LatticeLaw law;
    Rational origin, stride;
    if (!read.point(id,markers ? 1 : 0,origin,stride,cast(uint)steps.length) ||
        !latticeLaw(a,b,d,law,markers ? 1 : 0) || law.origin < Rational(0) ||
        !law.mass.one) return CountingReport.init;

    auto c = law.origin.toString, k = law.stride.toString;
    auto point = (law.origin.zero ? "" : c ~ " + ") ~ (law.stride.one ? "i" : k ~ " * i");
    auto weight = law.leanCoefficients;
    auto literal = "Distribution.seriesD (fun i => (" ~ law.leanSeriesTerm ~ ") •ᵐ δᵐ (" ~ point ~ "))";
    auto report = Collected(law.measure(axis), "ℕ", literal, "1",
        "fun x => (x : ℝ)", law.moment.toString, "0", "1");
    report.latticePMF = law.pmf(axis);
    report.scalarPMF = law.pmf(axis,false,true);

    LatticeLaw suffix;
    string proof, mean;
    foreach_reverse (i, term; steps) {
        auto q = "(" ~ term.ratio.toString ~ ")";
        auto args = " (" ~ term.initial.toString ~ ") " ~ q;
        auto moment = "(" ~ q ~ "/(1-" ~ q ~ "))";
        if (i == steps.length-1) {
            proof = "\n  qsym_count_last" ~ args;
            mean = moment;
            suffix = term;
        } else {
            proof = "\n  qsym_count_step" ~ args ~ " " ~ suffix.leanCoefficients ~ " " ~ mean ~ proof;
            mean = "(" ~ moment ~ " + " ~ mean ~ ")";
            if (!suffix.multiply(term)) return CountingReport.init;
        }
    }
    return CountingReport(report,"qsym_count_report " ~ c ~ " " ~ k ~ " " ~ weight ~ " " ~ mean ~ proof);
}

unittest {
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    CountingReport report(string x, string ratio="2/3", string initial="1/3") {
        FunctionSyntax syntax;
        auto term = "sumD(λ(i:ℕ).scaleD(1/2*(1/2)^i,sumD(λ(j:ℕ).scaleD(" ~
            initial ~ "*(" ~ ratio ~ ")^j,δ(δ(" ~ x ~ "))))))";
        return countingReport(a,syntax.run(a,term),true,"r");
    }
    auto mixed = report("i+j");
    assert(mixed.law.display == "∑(i:ℕ). ((2/3)^(i+1)-(1/2)^(i+1))·δ(i)[r]");
    assert(mixed.law.mean == "3");
    auto equal = report("5+3*(i+j)","1/2","1/2");
    assert(equal.law.display == "∑(i:ℕ). 1/4·(i+1)·(1/2)^i·δ(5+3·i)[r]");
    assert(equal.law.mean == "11");
    assert(!report("i+2*j").tactic.length);
    assert(!report("i*j").tactic.length);
    assert(!report("i+j","1/2","1/3").tactic.length);
}
