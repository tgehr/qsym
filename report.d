module qsym.report;

import qsym.binding : BindingResult, BoundOp;
import qsym.collected : Collected, collected, checkedCollected;
import qsym.functional : FunctionResult;
import qsym.ir : Arena;
import qsym.nested : nestedCollected;
import qsym.product : productCollected;

/// A terminal observation is deliberately separate from an exact reduction.
/// For example, sorting the atoms of a measure inside a higher-order program
/// could change its behaviour. Each report carries the precise relation that
/// justifies using it, and a tactic for checking it against the original term.
struct Report {
    Collected law;
    string relation, tactic, meanTactic;
    bool indexed;
    string massTactic; // when the report requires an additional unit mass proof

    import qsym.statistics : Statistics;
    Statistics* readings;
    import qsym.binding : BoundTerm;
    BoundTerm probedTree;
    BindingResult* probe; // reduction under an arbitrary strict test

    /// Instantiate an axis only after deciding what is being observed.
    string measure(string axis, bool numericBits = false) const {
        import std.string : replace;
        import std.array : join;
        auto text = law.display;
        auto index = axis.length ? "[" ~ axis ~ "]" : "";
        if (indexed) return text.replace("@axis@",axis);
        // Tokens in an atom are closed literals. Render Boolean values
        // before adding user-selected names to avoid changing an identifier.
        string point(string literal) {
            return numericBits ? literal.replace("true","1").replace("false","0") : literal;
        }
        if (relation == "NestedNormalized") return point(text) ~ index;
        if (!law.atoms.length) return text;
        string[] entries;
        foreach (atom; law.atoms) entries ~= point(atom);
        return entries.join(index ~ "+") ~ index;
    }
}

/// Prefer a report of the entire distribution. If the caller only asks for
/// a scalar, try its defining integrals even when inversion is unavailable.
Report queryReport(Arena a, FunctionResult result, bool markers, string axis, bool mean, bool errorOnly) {
    auto report = terminalReport(a,result,markers,axis);
    if (report.law.literal.length || !(mean || errorOnly)) return report;
    import qsym.statistics : statistics;
    import qsym.collected : outcomeType;
    import qsym.types : TypeKind;
    import qsym.ir : Rational;
    auto r = statistics(a,result,markers,mean);
    if (r is null) return report;
    report.readings = r;
    report.law.error = r.evidence.zero ? "1" : ((r.evidence-r.surviving)/r.evidence).toString;
    if (mean) {
        auto kind = result.bindings.typePool.view(outcomeType(result,markers)).kind;
        report.law.score = kind == TypeKind.boolean ? "fun x => if x then 1 else 0" : "fun x => (x : ℝ)";
        report.law.mean = (r.moment/r.surviving).toString;
    }
    return report;
}

/// Only a checked-outcome query may treat a distribution-valued point
/// as a success or failure marker. In ordinary queries it is a value.
Report terminalReport(Arena a, FunctionResult result, bool markers = false, string axis = "@axis@") {
    auto law = markers ? checkedCollected(a,result) : collected(a,result);
    if (!law.literal.length) law = productCollected(a,result,markers);
    if (law.literal.length) {
        if (law.mass == "0") return Report(law,"TotalEq","qsym_collect",null);
        return Report(law,"Normalized","qsym_normalize (" ~ law.mass ~ ")",
            law.mean.length ? "qsym_mean (" ~ law.successMass ~ ")" : null);
    }
    if (markers) return probeReport(a,result,true);
    law = nestedCollected(a,result);
    if (law.literal.length)
        return Report(law,"NestedNormalized","qsym_nested (" ~ law.mass ~ ")");
    import qsym.geometricreport : geometricReport;
    auto series = geometricReport(a,result,axis);
    if (series.tactic.length)
        return Report(series.law,"Normalized",series.tactic,series.tactic,true);
    import qsym.gaussianreport : gaussianReport;
    auto gaussian = gaussianReport(a,result);
    if (gaussian.tactic.length)
        return Report(gaussian.law,gaussian.relation,gaussian.tactic,
                      gaussian.law.mean.length ? gaussian.tactic : null,true,
                      gaussian.relation == "BoundedEq" ? "apply Distribution.Gaussian.mass_one <;> norm_num" : null);
    import qsym.uniformreport : uniformReport;
    auto uniform = uniformReport(a,result);
    if (uniform.tactic.length)
        return Report(uniform.law,uniform.relation,uniform.tactic,uniform.tactic,true,
                      uniform.relation == "BoundedEq" ?
                          "apply Distribution.Uniform.sum_mass_one <;> norm_num" : null);
    return probeReport(a,result,false);
}

/// A probe reading is useful even when no finite presentation can replace
/// the kernel itself. The same finite collector checks the reconstructed
/// leaves, their carrier and signs. The trace proves the law for all tests.
private Report probeReport(Arena a, FunctionResult result, bool markers, bool normalize = true) {
    import qsym.finite : linearObservation, WeightedAtom;
    import qsym.collected : outcomeType;
    import qsym.types : TypeId;
    import qsym.ir : Rational;
    if (outcomeType(result,markers) == TypeId.init) return Report.init;
    auto b = result.bindings, ctx = b.empty(), law = result.reduction.output;
    WeightedAtom[] atoms;
    auto proof = new BindingResult;
    // Only allow closed data. Substituting a dummy test in a captured
    // expression would not establish independence of that test.
    uint fuel = 8192;
    bool closed(uint id,uint depth) {
        if (!fuel || depth > 128) return false;
        --fuel;
        auto n = b.node(b.at(id));
        switch (n.op) {
            case BoundOp.unit, BoundOp.vectorNil, BoundOp.scalar, BoundOp.distributionZero: return true;
            case BoundOp.distributionDirac: return closed(n.a,depth+1);
            case BoundOp.vectorCons, BoundOp.pair: return closed(n.a,depth+1) && closed(n.b,depth+1);
            default: return false;
        }
    }
    if (!linearObservation(a,b,law,atoms,&closed,proof) || !atoms.length || atoms.length>512) return Report.init;
    auto tree = b.distribution(ctx,BoundOp.distributionZero,[],b.typePool.view(b.type(law)).fields[0]);
    foreach_reverse (atom; atoms) {
        if (atom.weight < Rational(0)) return Report.init;
        auto coeff = b.scalar(ctx,a.real_(atom.weight));
        auto term = b.distribution(ctx,BoundOp.distributionScale,[coeff,atom.dirac]);
        tree = b.distribution(ctx,BoundOp.distributionAdd,[term,tree]);
    }
    result.reduction.output = tree;
    auto finite = markers ? checkedCollected(a,result) : collected(a,result,normalize);
    if (!finite.literal.length) finite = productCollected(a,result,markers,normalize);
    if (!finite.literal.length || finite.mass=="0") return Report.init;
    string mean;
    if (normalize && finite.mean.length)
        mean = markers ? "qsym_linear_bind_mean (" ~ finite.successMass ~ ") probeProof"
                       : "apply (reported γ ξ ρ).mean\n  unfold displayed\n  qsym_collect_pairing";
    auto report = normalize ? Report(finite,"Normalized","qsym_linear (" ~ finite.mass ~ ") probeProof",mean)
                            : Report(finite,"TotalEq","qsym_linear_raw probeProof");
    report.probe = proof;
    report.probedTree = tree;
    return report;
}

/// Projection or unnormalized observation. Retain the original mass and
/// prove equality on all total scores without conditioning on survival.
Report unnormalizedReport(Arena a, FunctionResult result) {
    auto law = collected(a,result,false);
    if (!law.literal.length) law = productCollected(a,result,false,false);
    if (!law.literal.length) return probeReport(a,result,false,false);
    law.mean = law.score = null;
    return Report(law,"TotalEq","qsym_collect");
}

unittest {
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    Report check(string term, bool tagged = false) {
        FunctionSyntax syntax;
        return terminalReport(a,syntax.run(a,term),tagged);
    }
    auto b = check("addD(scaleD(1/4,δ(true)),scaleD(1/4,δ(false)))");
    assert(b.measure("true",true) == "1/2·δ(1)[true]+1/2·δ(0)[true]");
    assert(b.measure("v") == "1/2·δ(true)[v]+1/2·δ(false)[v]");
    auto pair = check("addD(scaleD(1/4,δ((false,true))),scaleD(1/4,δ((true,false))))");
    assert(pair.measure("x,y") == "1/2·δ(false,true)[x,y]+1/2·δ(true,false)[x,y]");
    assert(check("δ(())").measure("") == "δ()");
    auto value = "δ(δ((2:ℕ)))";
    assert(check(value).measure("r") == "δ(δ(2))[r]");
    assert(check(value,true).measure("r") == "δ(2)[r]");
    assert(check("δ(zeroD(ℕ))",true).measure("r") == "0");
    auto empty = check("zeroD(𝔹^2)");
    assert(empty.relation == "TotalEq" && empty.measure("x,y") == "0");
    assert(empty.law.error == "1" && !empty.meanTactic.length);
    FunctionSyntax projectionSyntax;
    auto projected = unnormalizedReport(a,projectionSyntax.run(a,"zeroD(𝔹^2)"));
    assert(projected.relation == "TotalEq" && projected.law.mass == "0");
    assert(projected.law.error == "0" && projected.measure("x,y") == "0");
}
