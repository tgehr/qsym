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
/// and unequal rates use the same proof. Exponential factors multiply by
/// exp(q*(z-1)), with the coefficient convolution checked by the binomial
/// theorem. In each case the first moment is checked in evaluation order.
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
        if (steps.length == 8) return CountingReport.init;
        LatticeLaw term;
        if (read.geometricStep(id,p,q)) {
            if (q.zero || p+q != Rational(1)) return CountingReport.init;
            term = LatticeLaw(Rational(0),Rational(1),p,q);
        } else {
            auto k = read.node(read.node(id).a);
            if (k.op != BoundOp.lambda || !read.draw(k.a,term,id) ||
                !term.poisson || !term.initial.one) return CountingReport.init;
        }
        steps ~= term;
    }
    if (steps.length < 2) return CountingReport.init;
    LatticeLaw law;
    Rational origin, stride;
    if (!read.point(id,markers ? 1 : 0,origin,stride,cast(uint)steps.length) ||
        !latticeLaw(a,b,d,law,markers ? 1 : 0) || law.origin < Rational(0) ||
        law.ratio.zero || !law.mass.one) return CountingReport.init;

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
        if (term.poisson) {
            if (i == steps.length-1) {
                proof = "\n  qsym_count_factorial_last " ~ q;
                suffix = term;
            } else {
                proof = "\n  qsym_count_factorial " ~ q ~ " " ~ mean ~ proof;
                if (!suffix.multiply(term)) return CountingReport.init;
            }
            mean = "(" ~ suffix.ratio.toString ~ ")";
            continue;
        }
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

    CountingReport counts(string x, string rate="1", bool markers=true, string exp="-1") {
        FunctionSyntax syntax;
        auto point = markers ? "δ(δ(" ~ x ~ "))" : "δ(" ~ x ~ ")";
        auto term = "sumD(λ(i:ℕ).scaleD(exp(" ~ exp ~ ")*(" ~ rate ~ ")^i/tgamma(1+i)," ~
            "sumD(λ(j:ℕ).scaleD(exp(-3)*3^j/tgamma(1+j)," ~ point ~ "))))";
        return countingReport(a,syntax.run(a,term),markers,"r");
    }
    auto four = counts("i+j");
    assert(four.law.display == "∑(i:ℕ). exp(-4)·4^i/i!·δ(i)[r]");
    assert(four.law.mean == "4" && four.law.latticePMF == "[r∈ℕ]·exp(-4)·4^r/r!");
    auto batches = counts("3*j+2+i*3","1/2",false,"-1/2");
    assert(batches.law.display == "∑(i:ℕ). exp(-7/2)·(7/2)^i/i!·δ(2+3·i)[r]");
    assert(batches.law.mean == "25/2");
    assert(!counts("i+2*j").tactic.length);
    assert(!counts("i*j").tactic.length);
    assert(!counts("i+j","2").tactic.length);
}
