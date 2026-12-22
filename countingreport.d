module qsym.countingreport;

import qsym.binding : BoundOp;
import qsym.collected : Collected, outcomeType;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Rational, Sort;
import qsym.orbit : LatticeCDF, LatticeLaw, Reader, latticeLaw;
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
    LatticeCDF cumulative;
    string observed, meanTactic;
    bool single;
}

CountingReport countingReport(Arena a, FunctionResult result, bool markers, string axis, bool normalize = true) {
    auto ty = outcomeType(result,markers);
    auto b = result.bindings;
    if (ty == TypeId.init || ty != b.scalarType(Sort.natural) || !b.integrateDiscrete())
        return CountingReport.init;
    auto read = Reader(a,b);
    auto d = result.reduction.output;
    auto id = d.id;
    Rational evidence;
    if (!read.evidence(id,evidence) || evidence <= Rational(0)) return CountingReport.init;
    bool weighted = id != d.id;
    auto source = b.at(id);
    LatticeLaw[] steps;
    while (read.node(id).op == BoundOp.distributionSum) {
        Rational p,q;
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
    if (!steps.length) return CountingReport.init;
    LatticeLaw law;
    Rational origin, stride;
    if (!read.point(id,markers ? 1 : 0,origin,stride,cast(uint)steps.length) ||
        !latticeLaw(a,b,source,law,markers ? 1 : 0) || law.origin < Rational(0) ||
        law.ratio.zero || !law.mass.one) return CountingReport.init;

    auto c = law.origin.toString, k = law.stride.toString;
    auto point = (law.origin.zero ? "" : c ~ " + ") ~ (law.stride.one ? "i" : k ~ " * i");
    auto weight = law.leanCoefficients;
    auto unitMean = law.moment.toString;
    auto mass = evidence.toString;
    auto shown = normalize ? "1" : mass;
    if (!normalize) law.initial = law.initial*evidence;
    auto literal = "Distribution.seriesD (fun i => (" ~ law.leanSeriesTerm ~ ") •ᵐ δᵐ (" ~ point ~ "))";
    auto report = Collected(law.measure(axis), "ℕ", literal, mass,
        "fun x => (x : ℝ)", law.moment.toString, "0", mass);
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
    auto args = c ~ " " ~ k ~ " " ~ weight ~ " " ~ mean;
    CountingReport answer = CountingReport(report,"qsym_count_report " ~ args ~ proof);
    answer.single = steps.length == 1;
    if (weighted) {
        answer.observed = "Counting.Observed (" ~ mass ~ ") (" ~ shown ~ ")";
        answer.tactic = "qsym_count_observed " ~ weight ~ " " ~ mean ~ proof;
        answer.meanTactic = "qsym_count_score (" ~ mass ~ ") (" ~ unitMean ~ ") " ~ args ~ proof;
        if (!law.poisson) {
            auto ray = law.leanCumulative(true);
            if (!normalize) ray = "(" ~ mass ~ ") * " ~ ray;
            answer.cumulative = LatticeCDF(law.cdf(axis),ray,"qsym_count_observed_lower (" ~ mass ~ ") " ~
                args ~ " " ~ law.leanPartialSum ~ " t" ~ proof,normalize);
        }
    } else if (!law.poisson)
        answer.cumulative = LatticeCDF(law.cdf(axis),law.leanCumulative(true),
            "qsym_count_lower " ~ args ~ " " ~ law.leanPartialSum ~ " t" ~ proof);
    if (!law.poisson) answer.cumulative.scalar = law.cdf(axis,false,true);
    return answer;
}

unittest {
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    CountingReport report(string x, string ratio="2/3", string initial="1/3") {
        FunctionSyntax syntax;
        syntax.unfinished = true;
        auto term = "sumD(λ(i:ℕ).scaleD(1/2*(1/2)^i,sumD(λ(j:ℕ).scaleD(" ~
            initial ~ "*(" ~ ratio ~ ")^j,δ(δ(" ~ x ~ "))))))";
        return countingReport(a,syntax.run(a,term),true,"r");
    }
    auto mixed = report("i+j");
    assert(mixed.law.display == "∑(i:ℕ). ((2/3)^(i+1)-(1/2)^(i+1))·δ(i)[r]");
    assert(mixed.law.mean == "3");
    assert(mixed.cumulative.display == "if r<0 then 0 else 1-2·(2/3)^(⌊r⌋+1)+(1/2)^(⌊r⌋+1)");
    auto equal = report("5+3*(i+j)","1/2","1/2");
    assert(equal.law.display == "∑(i:ℕ). 1/4·(i+1)·(1/2)^i·δ(5+3·i)[r]");
    assert(equal.law.mean == "11");
    assert(equal.cumulative.display == "if r<5 then 0 else 1-(1+1/2·(⌊(r-5)/3⌋+1))·(1/2)^(⌊(r-5)/3⌋+1)");
    assert(!report("i+2*j").tactic.length);
    assert(!report("i*j").tactic.length);
    assert(!report("i+j","1/2","1/3").tactic.length);

    // The common slope is a property of the full affine map, including
    // coordinates beyond the former fixed-size affine representation.
    CountingReport many(string point) {
        FunctionSyntax syntax;
        syntax.unfinished = true;
        import std.conv : to;
        string expression = "δ(" ~ point ~ ")";
        foreach_reverse (j; 0..9) {
            auto i = "x" ~ to!string(j);
            expression = "sumD(λ(" ~ i ~ ":ℕ).scaleD(1/2*(1/2)^" ~ i ~ "," ~ expression ~ "))";
        }
        return countingReport(a,syntax.run(a,expression),false,"r");
    }
    auto repeated = many("x0+x1+x2+x3+x4+x5+x6+x7+x8");
    assert(repeated.law.mean == "9");
    import std.string : indexOf;
    assert(repeated.cumulative.display.indexOf("choose(") >= 0);
    assert(repeated.cumulative.scalar.indexOf("choose(") < 0);
    assert(equal.cumulative.scalar.indexOf("divN(floorN(r-5),3)") >= 0);
    FunctionSyntax external;
    external.declare("r:ℝ");
    auto curve = external.run(a,repeated.cumulative.scalar);
    assert(!curve.exhausted && (curve.scalarOnly || curve.lowered));
    assert(!many("x0+x1+x2+x3+x4+x5+x6+x7+2*x8").tactic.length);

    CountingReport counts(string x, string rate="1", bool markers=true, string exp="-1") {
        FunctionSyntax syntax;
        syntax.unfinished = true;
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
