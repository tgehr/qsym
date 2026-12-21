module qsym.eventlaw;

import qsym.binding : BindingResult, BoundTerm, BoundOp;
import qsym.collected : outcomeType;
import qsym.functional : FunctionResult, FunctionSyntax;
import qsym.ir : Arena, Builtin, Number, Sort, Term, Op;
import qsym.report : Report;
import qsym.statistics : Statistics, numericScore;

@safe:

package struct GuardedEvent {
    BoundTerm test, hit;
    bool discarded;
    BindingResult valid, defined, massGate, scoreGate, complement, error;
}

/// Reconstruct a Boolean law when the probability of a successful result
/// is a parameter-dependent indicator. Only scalar measurements are used.
/// The source may contain continuous or discrete draws and arbitrary binds.
package Report guardedEvent(Arena a, FunctionResult result, ref FunctionSyntax syntax, string axis,
                            bool normalized = true) {
    auto b = result.bindings, ty = outcomeType(result,true);
    if (b is null || ty != b.scalarType(Sort.boolean) || !b.integrateDiscrete()) return Report.init;
    auto ctx = b.empty(), original = result.reduction.output;
    auto r = new Statistics, g = new GuardedEvent;
    r.marked = true;
    r.guardedEvent = g;

    Term reduce(BoundTerm t, ref BindingResult trace) {
        trace = b.normalize(t,4096,true);
        if (trace.exhausted) return Term.init;
        auto n = b.node(trace.output);
        return n.op == BoundOp.scalar ? a.at(n.data) : Term.init;
    }
    Term mass(BoundTerm d, ref BindingResult trace) {
        return reduce(b.distribution(ctx,BoundOp.distributionMass,[d]),trace);
    }
    auto total = mass(original,r.total);
    Number value;
    if (total == Term.init) return Report.init;
    g.discarded = !b.literalNumber(total,value) || value != Number(1);
    if (g.discarded && !normalized) return Report.init;
    auto inner = b.push(ctx,b.typePool.distribution(ty));
    auto success = b.distribution(ctx,BoundOp.distributionBind,[original,b.lambda(b.variable(inner,0))]);
    auto surviving = mass(success,r.success);
    // A failed check retains its mass, while a failed observation
    // discards it. Reuse the event computation only after proving
    // that evidence and surviving mass coincide in the latter case.
    if (surviving == Term.init || g.discarded && total != surviving) return Report.init;

    // The mask may be embedded into the reals after its arguments have
    // simplified. Verify the candidate by replaying the real indicator.
    auto underCasts(Term t) {
        auto node = a.view(t);
        while (node.op == Op.builtin && (node.value == Builtin.castNZ || node.value == Builtin.castZQ ||
            node.value == Builtin.castQR)) node = a.view(a.at(node.a));
        return node;
    }
    auto m = underCasts(surviving);
    if (m.op != Op.mask) return Report.init;
    auto condition = a.at(m.a), one = a.real_(1), unit = b.scalar(ctx,one);
    auto mask = a.mask(a.boolean(true),one);
    g.test = b.scalar(ctx,condition);
    if (reduce(b.defined(g.test),g.valid) != a.boolean(true) ||
        reduce(b.primitive(mask,[g.test,unit]),g.massGate) != surviving) return Report.init;

    auto score = numericScore(a,b,ty,Sort.boolean);
    auto weighted = b.distribution(ctx,BoundOp.distributionWeight,[b.lambda(score),success]);
    auto hit = mass(weighted,r.integral);
    if (hit == Term.init) return Report.init;
    auto event = underCasts(hit);
    auto candidate = hit;
    if (event.op == Op.mask) {
        auto test = a.view(a.at(event.a));
        if (event.a == m.a) candidate = a.castTo(a.at(event.b),Sort.real_);
        else if (test.op == Op.and_ && (test.a == m.a || test.b == m.a)) {
            auto remaining = a.at(test.a == m.a ? test.b : test.a);
            candidate = a.castTo(a.mask(remaining,a.at(event.b)),Sort.real_);
        }
    }
    // A false guard can hide a partial expression. Demand definedness
    // only of the masked moment and check the reconstructed mask.
    bool matches(Term x) {
        g.hit = b.scalar(ctx,x);
        auto gated = b.primitive(mask,[g.test,g.hit]);
        return reduce(gated,g.scoreGate) != Term.init && g.scoreGate.output == r.integral.output &&
            reduce(b.defined(gated),g.defined) == a.boolean(true);
    }
    if (matches(candidate)) hit = candidate;
    else if (candidate == hit || !matches(hit)) return Report.init;
    auto minus = b.primitive(a.mul(one,one,true),[g.hit,b.scalar(ctx,a.real_(-1))]);
    auto miss = reduce(b.primitive(a.add(one,one,true),[unit,minus]),g.complement);
    auto negated = b.primitive(a.not_(a.boolean(false)),[g.test]);
    auto failure = reduce(b.primitive(mask,[negated,unit]),g.error);
    if (miss == Term.init || failure == Term.init) return Report.init;

    string show(Term x) { return syntax.scalar.format(a,x); }
    auto active = "if " ~ show(condition) ~ " then ";
    string guarded(string x) { return active ~ x ~ " else 0"; }
    auto yes = "(" ~ show(hit) ~ ")·", no = "(" ~ show(miss) ~ ")·";
    Report report;
    report.relation = "GuardedEvent";
    report.readings = r;
    report.indexed = true;
    report.law.leanType = "Bool";
    report.law.display = guarded(no ~ "δ(0)[@axis@]+" ~ yes ~ "δ(1)[@axis@]");
    report.law.latticePMF = guarded(no ~ "[" ~ axis ~ "=0]+" ~ yes ~ "[" ~ axis ~ "=1]");
    if (g.discarded && b.literalNumber(hit,value) && (value == Number(1) || value == Number(0))) {
        auto at = value == Number(1) ? "1" : "0";
        report.law.display = "([" ~ show(condition) ~ "])·δ(" ~ at ~ ")[@axis@]";
    }
    report.law.error = show(failure);
    report.law.mean = guarded(show(hit));
    report.lowerRay.display = guarded(no ~ "[0≤" ~ axis ~ "∧" ~ axis ~ "<1]+[1≤" ~ axis ~ "]");
    return report;
}

package string eventDefinitions(GuardedEvent* g, string args, bool mean, bool cumulative,
                              scope string delegate(string,BoundTerm) endpoint) @system {
    auto p = "(Test.answer γ).evalDirect ξ ρ", x = "(TrueWeight.answer γ).evalDirect ξ ρ";
    auto y = "(FalseWeight.answer γ).evalDirect ξ ρ";
    auto code = endpoint("Test",g.test) ~ endpoint("TrueWeight",g.hit) ~
        endpoint("FalseWeight",g.complement.output) ~ endpoint("ErrorWeight",g.error.output) ~
        "\nnoncomputable def displayed" ~ args ~ " :=\n  Distribution.EventLaw.law (" ~ p ~ ")\n" ~
        "    (" ~ x ~ ") (" ~ y ~ ")\n" ~
        "noncomputable def errorProbability" ~ args ~ " := (ErrorWeight.answer γ).evalDirect ξ ρ\n";
    if (mean) code ~= "noncomputable def average" ~ args ~ " :=\n  if " ~ p ~
        " = some true then " ~ x ~ " else some 0\n";
    if (cumulative) code ~= "noncomputable def lowerRay" ~ args ~ " (t : ℝ) :=\n" ~
        "  Distribution.EventLaw.ray (" ~ p ~ ") (" ~ y ~ ") t\n";
    return code;
}

package string eventProof(Statistics* r, string args, string run, bool mean, bool cumulative, bool raw,
                         scope string delegate(string,BindingResult,bool) replay) @system {
    auto g = r.guardedEvent;
    auto success = "(Distribution.bindValue " ~ run ~ " (some some))";
    auto projected = raw ? success : "(Distribution.normalizeAgainst " ~ run ~ " " ~ success ~ ")";
    auto mass = replay("Evidence",r.total,g.discarded), valid = replay("DefinedTest",g.valid,true);
    auto kept = replay("Success",r.success,true), gate = replay("MassGate",g.massGate,true);
    auto hit = replay("Moment",r.integral,true), score = replay("ScoreGate",g.scoreGate,true);
    auto domain = replay("DefinedScore",g.defined,true), miss = replay("Complement",g.complement,true);
    auto error = replay("ErrorGate",g.error,true);
    auto gateProof = "    apply congrArg (Value.mask _)\n    qsym_collect_casts\n    qsym_collect_pairing\n";
    auto evidence = g.discarded ?
        "  · refine (" ~ mass ~ ").trans ((" ~ gate ~ ").symm.trans ?_)\n" ~ gateProof :
        "  · qsym_stat " ~ mass ~ "\n";
    auto kind = g.discarded ? "Discarded" : "Readings";
    auto code = "\ntheorem readings" ~ args ~ " :\n    Distribution.EventLaw." ~ kind ~ " " ~ run ~ "\n" ~
        "      ((Test.answer γ).evalDirect ξ ρ) ((TrueWeight.answer γ).evalDirect ξ ρ)\n" ~
        "      ((FalseWeight.answer γ).evalDirect ξ ρ) (errorProbability γ ξ ρ) := by\n" ~
        "  rw [sourceSound γ ξ ρ]\n  unfold answer\n  constructor\n" ~
        evidence ~
        "  · refine (" ~ kept ~ ").trans ((" ~ gate ~ ").symm.trans ?_)\n" ~
        gateProof ~
        "  · unfold Distribution.EventLaw.score\n    rw [Distribution.bool_score]\n" ~
        "    exact (" ~ hit ~ ").trans (" ~ score ~ ").symm\n" ~
        "  · exact " ~ valid ~ "\n  · exact " ~ domain ~ "\n" ~
        "  · refine Eq.trans ?_ " ~ miss ~ "\n    apply congrArg₂ Value.add\n" ~
        "    · qsym_collect_casts\n      qsym_collect_pairing\n    · apply congrArg₂ Value.mul\n" ~
        "      · rfl\n      · qsym_collect_casts\n        qsym_collect_pairing\n" ~
        "  · refine Eq.trans ?_ " ~ error ~ "\n    apply congrArg (Value.mask _)\n" ~
        "    qsym_collect_casts\n    qsym_collect_pairing\n" ~
        "\ntheorem reported" ~ args ~ " :\n    Distribution.TotalEq " ~ projected ~
        " (displayed γ ξ ρ) :=\n  (readings γ ξ ρ)." ~ (raw ? "raw" : "normalized") ~
        "\n#qsym_check_axioms reported\n" ~
        "\ntheorem reportedError" ~ args ~ " :\n    ∃ v, errorProbability γ ξ ρ = some v ∧\n" ~
        "      Distribution.FailureShare " ~ run ~ " " ~ success ~ " v" ~
        (g.discarded ? "" : " ∧\n      Distribution.FailureMass " ~ run ~ " " ~ success ~ " v") ~ " :=\n" ~
        "  (readings γ ξ ρ).failure\n#qsym_check_axioms reportedError\n";
    if (mean) code ~= "\ntheorem expected" ~ args ~ " :\n    Distribution.CheckedMean " ~ run ~
        " Distribution.EventLaw.score (average γ ξ ρ) :=\n  (readings γ ξ ρ).expected\n#qsym_check_axioms expected\n";
    if (cumulative) code ~= "\ntheorem cumulative" ~ args ~ " (t : ℝ) :\n" ~
        "    ∃ v, lowerRay γ ξ ρ t = some v ∧ Distribution.RawIntegral " ~ success ~ "\n" ~
        "      (fun b => if Distribution.EventLaw.score b ≤ t then 1 else 0) v :=\n" ~
        "  (readings γ ξ ρ).cumulative t\n#qsym_check_axioms cumulative\n";
    return code;
}

unittest {
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    Report observe(string term) {
        FunctionSyntax syntax;
        syntax.declare("u:ℝ");
        syntax.declare("v:ℝ");
        auto result = syntax.run(a,term);
        return guardedEvent(a,result,syntax,"x");
    }
    auto coin = observe("if 0<u then addD(scaleD(2/3,δ(δ(false))),scaleD(1/3,δ(δ(true)))) else δ(zeroD(𝔹))");
    assert(coin.law.mean == "if 0<u then 1/3 else 0");
    assert(coin.law.error == "[u≤0]");
    assert(coin.lowerRay.display == "if 0<u then (2/3)·[0≤x∧x<1]+[1≤x] else 0");
    assert(observe("if u>0 then δ(δ(v>0)) else δ(zeroD(𝔹))").law.mean == "if 0<u then [0<v] else 0");
    // A partial predicate is admissible only when its domain follows
    // from the successful branch. Unrelated partial factors stay visible.
    assert(observe("if u>0 then δ(δ(1/u>0)) else δ(zeroD(𝔹))").readings !is null);
    assert(observe("if u>0 then δ(δ(1/v>0)) else δ(zeroD(𝔹))").readings is null);
    assert(observe("if 1/u>0 then δ(δ(true)) else δ(zeroD(𝔹))").readings is null);
    assert(observe("if u>0 then scaleD(1/2,δ(δ(true))) else δ(zeroD(𝔹))").readings is null);
    auto rejected = observe("if u>0 then δ(δ(false)) else zeroD(Distribution(𝔹))");
    assert(rejected.law.display == "([0<u])·δ(0)[@axis@]");
    assert(rejected.law.error == "[u≤0]");
    auto retained = observe("if u>0 then addD(scaleD(1/4,δ(δ(false))),scaleD(3/4,δ(δ(true)))) else zeroD(Distribution(𝔹))");
    assert(retained.law.mean == "if 0<u then 3/4 else 0");
}
