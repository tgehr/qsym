module qsym.report;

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

    /// Instantiate an axis only after deciding what is being observed.
    string measure(string axis) const {
        import std.string : replace;
        import std.array : join;
        auto text = law.display;
        auto index = axis.length ? "[" ~ axis ~ "]" : "";
        if (relation == "NestedNormalized") return text ~ index;
        if (indexed) return text.replace("@axis@",axis);
        return law.atoms.length ? law.atoms.join(index ~ "+") ~ index : text;
    }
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
    if (markers) return Report.init;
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
        return Report(gaussian.law,"BoundedEq",gaussian.tactic,
                      gaussian.law.mean.length ? gaussian.tactic : null,true);
    return Report.init;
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
    assert(b.measure("v") == "1/2·δ(true)[v]+1/2·δ(false)[v]");
    auto pair = check("addD(scaleD(1/4,δ((false,true))),scaleD(1/4,δ((true,false))))");
    assert(pair.measure("x,y") == "1/2·δ(false,true)[x,y]+1/2·δ(true,false)[x,y]");
    assert(check("δ(())").measure("") == "δ()");
    auto value = "δ(δ((2:ℕ)))";
    assert(check(value).measure("r") == "δ(δ(2))[r]");
    assert(check(value,true).measure("r") == "δ(2)[r]");
    assert(check("δ(zeroD(ℕ))",true).measure("r") == "0");
}
