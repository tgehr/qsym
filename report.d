module qsym.report;

import qsym.binding : BindingResult, BoundOp, BoundTerm;
import qsym.collected : Collected, collected, checkedCollected, outcomeType;
import qsym.functional : FunctionResult, FunctionSyntax;
import qsym.ir : Arena, Term;
import qsym.nested : observeNested;
import qsym.product : productCollected;
import qsym.statistics : Statistics;
import qsym.realterm : Closed;
import qsym.rowvalue : hasRows;
import qsym.spec : Parameter;
import qsym.scoreprobe : ObservationProbe, totalSupport;
import qsym.types : TypeId, TypeKind;

/// A symbolic test retains one atom or rejects the observation. Distinguish
/// proving the test total from proving the atom has unit mass.
struct GuardedPoint {
    import qsym.binding : BoundTerm;
    BoundTerm test, atom;
    bool live;
    BindingResult domain, mass;
}

struct RetainedDensity {
    BindingResult weighted, mass;
    bool symbolicMass;
    uint prefix;
    string inverse;
    string[] changes; // Optional coordinate changes in retained draw order.
}

struct PointSupport {
    BindingResult outside, positive;
    BindingResult* evidence;
    string point, shown; // a numeral of the language, and the literal of the law
}

struct ConstantValue {
    import qsym.binding : BoundTerm;
    BoundTerm source, scale, predicate;
    BindingResult evidence, defined;
    string rows;
}

/// Proof obligations for a sequence of kernels with a joint output.
struct ProductProof {
    string mass, erase;
    string averageType, average, claim, proof;
    import qsym.cellkernel : Cell;
    Cell*[] cells;
    string[] factors;
    // One index can bind an entire group of independent coordinates.
    string jointPrefix;
}

/// Proofs of what a report states, as terms about the evaluated answer. In
/// them `@probe@` stands for the certified reduction that the report probes.
/// Those that use the theorem on the law are about the program itself.
struct ObservedTerms {
    string law;     // the reported relation
    string mean;    // that of the mean
    string failure; // that the whole mass succeeds, where there are no markers
    string unit;    // that the shown law has mass one, for a relation that says nothing on its mass
    string massive; // the mass (`Cells.Massive`)
    bool program;   // the terms spell out the program, which the answer is by definition
    bool conditioned; // There can be no mass, and then no mean.
    /// The statements for a program with parameters, on a distribution `@d@`:
    /// that on its law `@law@` with the share of the failures `@p@`, on this
    /// share, and on the mean `@mean@`.
    string lawClaim, failureClaim, meanClaim;
    string valid;   // what is assumed of the parameters
    bool partially; // These numbers can have no value.
    /// What `evaluated` says: the answer is this program, which the terms are
    /// about, or the claim on `@answer@`. The proof, and definitions for it.
    string value, claim, evaluation, definitions;
    string averageType; // of the mean, if this is a tuple
    enum reported = "(reported γ ξ ρ"; // applied to the environments, and perhaps to a score

    /// The law as a statement about the answer itself, for a report on a
    /// program that contains it. `shown` is the law, `relation` one of
    /// `BoundedEq`, `MarkedBoundedEq`, `BoundedNormalized` and `Normalized`.
    string own(string relation, string shown) const {
        if (value.length) return "(Distribution." ~ relation ~ ".of_eq (b := " ~ value ~ ") (" ~ evaluation ~ ")\n      " ~ law ~ ")";
        if (claim.length) return claimed(law);
        return program ? "(Known.reported (P := fun d => Distribution." ~ relation ~ " d (" ~ shown ~ "))\n      " ~ law ~ " rfl rfl)" : null;
    }
    /// A proof that uses the claim, with its proof in this place.
    string claimed(string proof) const {
        import std.string : replace;
        return proof.replace("(evaluated γ ξ ρ)","(" ~ evaluation ~ " : " ~ claim.replace("@answer@","_") ~ ")");
    }
    /// The same with other names for its definitions.
    ObservedTerms renamed(string suffix) const {
        import std.algorithm.searching : startsWith;
        import std.string : splitLines;
        ObservedTerms x = this;
        foreach (line; definitions.splitLines) foreach (head; ["def ","noncomputable def ","theorem "]) if (line.startsWith(head)) {
            import std.string : indexOf;
            auto name = line[head.length .. line.indexOf(" :")];
            foreach (field; [&x.law,&x.mean,&x.failure,&x.unit,&x.value,&x.claim,&x.evaluation,&x.definitions])
                *field = renameWord(*field,name,name ~ suffix);
        }
        return x;
    }
}

// Replace a name of Lean where it stands on its own.
package string renameWord(string text, string name, string with_) @safe {
    import std.string : indexOf;
    static bool part(char c) { return c >= 'a' && c <= 'z' || c >= 'A' && c <= 'Z' || c >= '0' && c <= '9' || c == '_' || c == '.' || c == '\'' || c >= 0x80; }
    string result;
    for (;;) {
        auto i = text.indexOf(name);
        if (i < 0) return result ~ text;
        auto end = i+name.length;
        bool whole = !(i && part(text[i-1])) && !(end < text.length && part(text[end]) && text[end] != '.');
        result ~= text[0 .. i] ~ (whole ? with_ : name);
        text = text[end .. $];
    }
}

/// A terminal observation is deliberately separate from an exact reduction.
/// For example, sorting the atoms of a measure inside a higher-order program
/// could change its behaviour. Each report carries the precise relation that
/// justifies using it, and a tactic for checking it against the original term.
struct Report {
    Collected law;
    string relation, tactic, meanTactic;
    bool indexed;
    string massTactic; // when the report requires an additional unit mass proof

    Statistics* readings;
    import qsym.binding : BoundTerm;
    BoundTerm probedTree;
    BindingResult* complement; // certified weight of the false event
    ObservationProbe* probe; // reduction under an arbitrary test

    GuardedPoint* guarded;
    ConstantValue* constant;
    BoundTerm density; // a direct Lebesgue density after erasing null summands
    BoundTerm taggedPayload; // restore a pointwise success map in the proof
    /// The cases of the parameters in which there is a law, if this depends on them.
    static struct Case { string condition; Report report; }
    Case[] cases, means;
    string domain; // where the program has a value
    string[uint] limits; // The report is only for parameters with these conditions.
    bool symbolicLaw; // the terminal literal refers to scalar parameters of ξ
    string leanMean; // a first moment referring to those same parameters

    RetainedDensity* restriction; // reweight a density by the mass of each retained row

    PointSupport* support;
    bool meanFromLaw; // prove the mean directly from the reported law
    string leanError; // symbolic failure share of a marked observation
    bool readableLaw; // the displayed law contains an embedded Binding expression

    import qsym.ir : Term;
    Term[] scalarParameters; // bounds or atom locations with a domain obligation

    import qsym.orbit : LatticeCDF;
    LatticeCDF lowerRay;

    // A symbolic row is a family of scores, one for each valid position.
    string rowLength;
    ProductProof* composition;
    BindingResult[] factorMass; // Independent integrability witnesses for joint densities.
    string successView; // A scaled abstraction for the unnormalized measure.
    import qsym.finiteproof : FiniteEvidence;
    FiniteEvidence* finite; // a closed finite law as data, with terms for the proofs
    ObservedTerms* terms;   // proofs of what is reported, about the answer itself
    string definitions;     // those of terms in a tactic
    @safe void indexedMean(string n, string N, string index, string value, string probability) {
        rowLength = N;
        leanMean = probability;
        law.mean = "[" ~ value ~ " for " ~ index ~ " in 0.." ~ n ~ "]";
        meanFromLaw = true;
    }

    /// Whether the proofs of this report are found by tactics.
    bool tactics() const @safe { return tactic.length || meanTactic.length || massTactic.length; }

    /// There is a proof of the mean, beside that of the law.
    bool provesMean() const @safe {
        return meanTactic.length || finite !is null && finite.mean.length || terms !is null && terms.mean.length;
    }

    bool available() const @safe {
        if (relation == "CDF") return lowerRay.display.length && lowerRay.proof.length && terms !is null;
        return relation == "CheckedChoice" || relation == "Mean" || relation == "ScoreDensity" || restriction !is null || law.literal.length || readings !is null || guarded !is null || constant !is null;
    }

    // The finite symbolic observer isolates each Boolean leaf in parentheses.
    // Preserve parameter names containing "true" or "false".
    private string point(string literal, bool numericBits) const @safe {
        import std.string : replace;
        if (!numericBits) return literal;
        return symbolicLaw ? literal.replace("(true)","(1)").replace("(false)","(0)") :
            literal.replace("true","1").replace("false","0");
    }

    // A sum over the cases, or a choice between them.
    package static string inCases(const Case[] cases, scope string delegate(ref const Report) @safe value, bool explicitCases = false) @safe {
        import std.algorithm.searching : startsWith;
        import std.array : join;
        string text;
        string[2][] parts;
        foreach (ref x; cases) {
            auto v = value(x.report);
            if (v is null) return null;
            if (!x.condition.length) return text ~ v;
            if (v == "0") continue;
            if (explicitCases) text ~= "if " ~ x.condition ~ " then " ~ v ~ " else ";
            else parts ~= [x.condition,v];
        }
        if (explicitCases || !parts.length) return text ~ "0";
        string[] shown;
        foreach (i, x; parts) {
            // A sum over all numbers does not end before the next part.
            auto alone = factor(x[1]) && (i+1 == parts.length || !x[1].startsWith("∑"));
            shown ~= "[" ~ x[0] ~ "]" ~ (x[1] == "1" ? "" : "·" ~ (alone ? x[1] : "(" ~ x[1] ~ ")"));
        }
        return shown.join("+");
    }
    // Where the program has a value.
    package string within(string s) const @safe { return domain.length && s !is null ? "guard(" ~ domain ~ "," ~ s ~ ")" : s; }
    // Something that stays together behind a condition.
    private static bool factor(string s) @safe {
        uint open;
        foreach (i, c; s) {
            if (c == '(' || c == '[') ++open;
            else if (c == ')' || c == ']') --open;
            else if (!open && (c == '+' || c == '-')) return false;
        }
        return true;
    }

    private string branch(string value, bool explicitCases = false) const @safe {
        // The checked choice has a total predicate and a finite live
        // measure with unit mass. Show its restriction on terminal tests.
        if (relation != "CheckedChoice") return value;
        if (explicitCases) return "if " ~ probe.choice.condition ~ " then " ~ value ~ " else 0";
        auto indicator = "[" ~ probe.choice.condition ~ "]·";
        return indicator ~ (law.atoms.length > 1 ? "(" ~ value ~ ")" : value);
    }

    /// A display can contain mathematical notation outside the
    /// scalar language. Keep the external CDF on the same lattice.
    string scalarCDF(string axis) const {
        return lowerRay.scalar.length ? lowerRay.scalar : pointView(axis,true);
    }

    /// Evaluate a finite measure on singleton events or lower rays.
    /// Neither operation parses a displayed formula or collects a new law.
    string pointView(string axis, bool cumulative = false, bool numericBits = true) const @safe {
        import std.array : join;
        import std.string : startsWith;
        if (cases.length || domain.length) return within(inCases(cases,(ref const Report r) => r.pointView(axis,cumulative,numericBits)));
        if (cumulative && lowerRay.display.length) {
            import std.string : replace;
            return lowerRay.display.replace("@axis@",axis);
        }
        if (law.latticePMF.length && !cumulative) {
            import std.string : replace;
            return law.latticePMF.replace("@axis@",axis);
        }
        if (law.display == "0") return "0";
        if (indexed && !law.values.length) return null;
        if (cumulative && (relation.startsWith("View") || law.coordinates.length)) return null;
        string[] terms;
        foreach (i, literal; law.values) {
            auto value = point(literal,numericBits);
            if (!law.coordinates.length) value = value[1..$-1];
            auto test = cumulative ? value ~ "≤" ~ axis : axis ~ "=" ~ value;
            terms ~= law.factors[i] ~ "[" ~ test ~ "]";
        }
        return branch(terms.join("+"));
    }

    /// Point mass of a whole independent row. Use the entry query so the
    /// alternatives, parameter guards and position are the ones in its law.
    package string rowPMF(string n, string i) const @safe {
        import std.string : endsWith;
        auto pre = "[@axis@.length=" ~ n ~ "]·";
        auto unit = &this;
        while (!unit.domain.length && unit.cases.length == 1 && !unit.cases[0].condition.length)
            unit = &unit.cases[0].report;
        // A uniform law on both bits gives a power without inspecting the row.
        auto f = unit.law.factors, vs = unit.law.values;
        bool allBits() {
            if (unit.law.leanType != "Bool" || vs.length != 2) return false;
            auto a = unit.point(vs[0],true), b = unit.point(vs[1],true);
            return a == "(0)" && b == "(1)" || a == "(1)" && b == "(0)";
        }
        if (!unit.domain.length && !unit.cases.length && allBits && f.length == 2 &&
                f[0] == f[1] && f[0].endsWith("·") && renameWord(f[0],i,"") == f[0]) {
            import std.algorithm : canFind;
            auto exponent = factor(n) && !n.canFind("·") && !n.canFind("/") ? n : "(" ~ n ~ ")";
            return pre ~ "(" ~ f[0][0 .. $-"·".length] ~ ")^" ~ exponent;
        }
        auto v = pointView("@axis@[" ~ i ~ "]");
        return v.length ? pre ~ "∏(" ~ i ~ "<" ~ n ~ "). (" ~ v ~ ")" : null;
    }

    /// The named view can spell out the case split used by displayed
    /// and average in the certificate. The scalar branch has already
    /// been checked for totality by checkedAlternatives.
    string conditionalMean(Arena a, ref FunctionSyntax syntax, FunctionResult result) {
        if (means.length && law.mean.length) return within(inCases(means,(ref const Report r) => r.law.mean,true));
        if (relation != "CheckedChoice" || !law.mean.length) return law.mean;
        auto value = result.bindings.node(probe.choice.integral.output);
        return branch(syntax.scalar.format(a,a.at(value.data)),true);
    }

    /// Instantiate an axis only after deciding what is being observed.
    string measure(string axis, bool numericBits = false, bool explicitCases = false) const @safe {
        import std.string : replace;
        import std.array : join;
        if (cases.length || domain.length) return within(inCases(cases,(ref const Report r) => r.measure(axis,numericBits),explicitCases));
        auto text = law.display;
        auto index = axis.length ? "[" ~ axis ~ "]" : "";
        if (indexed) return text.replace("@axis@",axis);
        if (!law.atoms.length) return text;
        string[] entries;
        foreach (atom; law.atoms) entries ~= point(atom,numericBits);
        return branch(entries.join(index ~ "+") ~ index,explicitCases);
    }
}

// The normalizer may handle signed weights internally. Keep the existing
// observer policy of refusing explicit negative scales, including inside
// discarded rows. This is a rejection filter, never a proof of positivity.
package bool hasNegativeScale(Arena a, FunctionResult result) {
    import qsym.ir : Number, Rational;
    auto b = result.bindings;
    uint[] pending = [result.reduction.output.id];
    bool[uint] seen;
    while (pending.length) {
        auto id = pending[$-1];
        pending.length--;
        if (id in seen) continue;
        seen[id] = true;
        auto n = b.node(b.at(id));
        if (n.op == BoundOp.distributionScale || n.op == BoundOp.distributionWeight) {
            auto w = b.node(b.at(n.a));
            if (w.op == BoundOp.lambda) w = b.node(b.at(w.a));
            Number q;
            if (w.op == BoundOp.scalar && b.literalNumber(a.at(w.data),q) && q.re < Rational(0))
                return true;
        }
        foreach (child; [n.a,n.b,n.c]) if (child != uint.max) pending ~= child;
    }
    return false;
}

/// A constant likelihood disappears on normalization. Keep the original
/// evidence. The inner report has to certify the mass of its law.
private Report normalizedScale(Arena a, FunctionResult result, string axis) {
    import qsym.ir : Rational;
    import qsym.orbit : Reader;
    import std.string : replace;
    auto b = result.bindings;
    if (b is null || result.exhausted || result.lowered || result.scalarOnly ||
        !b.integrateContinuous()) return Report.init;
    auto n = b.node(result.reduction.output);
    Rational q;
    auto reader = Reader(a,b);
    if (n.op != BoundOp.distributionScale || !reader.constant(n.a,q) || q <= Rational(0))
        return Report.init;
    result.reduction.output = b.at(n.b);
    auto inner = terminalReport(a,result,false,axis);
    bool conditioned = inner.relation == "Normalized" || inner.relation == "BoundedNormalized";
    if (inner.relation != "BoundedEq" && !conditioned || !inner.law.literal.length || inner.probe !is null) return Report.init;
    if (conditioned) {
        import std.string : isNumeric, split;
        auto parts = inner.law.mass.split("/");
        if (inner.terms is null || !parts.length || parts.length > 2 || !parts[0].isNumeric || !parts[$-1].isNumeric) return Report.init;
        q = q*(parts.length == 1 ? Rational(parts[0]) : Rational(parts[0])/Rational(parts[1]));
    }
    auto evidence = q.toString;
    auto law = inner.law;
    law.mass = law.successMass = evidence;
    if (auto t = inner.terms) {
        import qsym.openvalue : OpenEvaluation;
        import qsym.realterm : RealTerms, rationalForm;
        auto e = OpenEvaluation(a,b,new RealTerms,null);
        auto weight = e.term(n.a);
        auto own = t.own(inner.relation,law.literal);
        if (!own.length || !conditioned && !t.unit.length || !weight.form.number) return Report.init;
        auto form = rationalForm(weight.form.value);
        auto factor = e.shown(weight,form) ~ " " ~ e.reals.positive(form);
        auto report = inner;
        report.law = law;
        report.law.mean = report.leanMean = null;
        if (!conditioned) report.relation = "BoundedNormalized";
        report.terms = new ObservedTerms(conditioned ? "(Distribution." ~ inner.relation ~ ".scaled " ~ factor ~ "\n      " ~ own ~ ")" :
            "(Distribution.BoundedEq.normalize_scale_expr " ~ form.expression ~ " " ~ factor ~ "\n      " ~ own ~ "\n      " ~ t.unit ~ ")");
        report.terms.definitions = t.definitions;
        return report;
    }
    if (!inner.massTactic.length) return Report.init;
    law.mean = null;
    auto tactic = "apply Distribution.BoundedEq.normalize_scale_expr (" ~ evidence ~ ")" ~
        "\n  · qsym_collect_casts <;> norm_num\n  · norm_num" ~
        "\n  · " ~ inner.tactic.replace("\n","\n  ") ~
        "\n  · " ~ inner.massTactic.replace("\n","\n  ");
    return Report(law,"BoundedNormalized",tactic,null,inner.indexed);
}

// A terminal density can describe a marginal on bounded tests without
// being interchangeable with the sampler under a partial continuation.
// Preserve the intensional factors for all subsequent computations.
private Report presentMarginals(Arena a, FunctionResult r, Report rows) {
    import qsym.binding : BoundTerm;
    import std.array : join;
    auto proof = rows.composition;
    if (proof is null || !proof.cells.length || rows.relation == "Factored") return rows;
    foreach (c; proof.cells) {
        // Factors discarded at the exit still contribute to the mass
        // proof, but have no coordinate in the returned value.
        if (!c.axis.length || c.marginal.output == BoundTerm.init) continue;
        auto view = FunctionResult(r.bindings,c.marginal.input,c.marginal);
        auto obs = unnormalizedReport(a,view,false,null,false,c.axis);
        if ((obs.relation != "BoundedEq" && obs.relation != "TotalEq") ||
            !obs.law.literal.length || !obs.tactic.length && (obs.terms is null || !obs.terms.own(obs.relation,"factor").length) || obs.symbolicLaw ||
            obs.probe || obs.readings || obs.support || obs.guarded || obs.constant ||
            obs.scalarParameters.length || obs.law.coordinates.length) continue;
        auto shown = obs.measure(c.axis,true);
        if (!shown.length) continue;
        c.observer = new Report;
        *c.observer = obs;
        proof.factors[c.part] = c.prefix ~ shown ~ ")";
    }
    auto parts = proof.factors;
    rows.law.display = proof.jointPrefix.length ? proof.jointPrefix ~ parts.join("·") ~ ")" :
        parts.length == 1 ? parts[0] : "(" ~ parts.join(")·(") ~ ")";
    return rows;
}

/// A successful observation on a compact range keeps its original
/// certificate. If the range obscures the observation, try a bounded
/// expansion and use its proof only together with a successful report.
Report observeFinite(ref FunctionResult input, scope Report delegate(ref FunctionResult) observe,
                     bool allowPaths = true) {
    if (input.exhausted && input.bindings !is null && !input.lowered) {
        // A program with rows that are too long to be written out keeps the loops for them.
        auto compact = input;
        if (compact.bindings.compactFiniteRows(compact.reduction)) {
            auto report = observeFinite(compact,observe,allowPaths);
            if (report.available) { input = compact; return report; }
        }
    }
    auto alternative = input;
    auto report = observe(input);
    if (report.available && !report.tactics && report.law.atoms.length > 8 && !input.exhausted && !input.lowered && input.bindings !is null) {
        // Many rows can be the product of a few laws, if they are not written out.
        auto compact = input;
        auto pool = input.bindings.typePool, type = outcomeType(input,false);
        if (type != TypeId.init && pool.view(type).kind == TypeKind.distribution) type = pool.view(type).fields[0];
        if (type != TypeId.init && hasRows(input.bindings,type) && compact.bindings.compactFiniteRows(compact.reduction,0,true)) {
            auto shorter = observe(compact);
            if (shorter.available && !shorter.tactics && !shorter.law.atoms.length) { input = compact; return shorter; }
        }
    }
    if (report.available && !report.tactics || alternative.bindings is null || alternative.lowered || alternative.exhausted)
        return report;
    // The first report is kept if it has tactics, and the others have some, too.
    bool found(ref FunctionResult candidate) {
        auto expanded = observe(candidate);
        if (!expanded.available || report.available && expanded.tactics) return false;
        report = expanded;
        input = candidate;
        return true;
    }
    auto points = alternative;
    if (points.bindings.composePointRows(points.reduction) && found(points)) return report;
    auto choices = alternative, loops = alternative;
    if (alternative.bindings.expandFiniteChoices(alternative.reduction) && found(alternative)) return report;
    // Rows that were written out can be simpler as loops.
    if (loops.bindings.compactFiniteRows(loops.reduction,0,true) && found(loops)) return report;
    // Changing a bind over a mixture can expose the outcomes needed
    // by this observation. Only commit the new trace with its report.
    if (choices.bindings.exposeChoices(choices.reduction) && found(choices)) return report;
    // A finite counter can determine the path even with open state.
    // Keep compact symbolic answers ahead of speculative expansion.
    auto paths = choices;
    if (allowPaths && paths.bindings.expandShortPaths(paths.reduction) && found(paths)) return report;
    return report;
}

/// Prefer a report of the entire distribution. If the caller only asks for
/// a scalar, try its defining integrals even when inversion is unavailable.
Report queryReport(Arena a, ref FunctionResult result, bool markers, string axis, bool mean, bool errorOnly,
                   bool normalize = true, FunctionSyntax* syntax = null, bool nestedMarkers = false,
                   bool cumulative = false) {
    debug(cells) if (syntax !is null) { import std.stdio : stderr; () @trusted { try stderr.writeln("query: ",(*syntax).format(a,result)); catch (Exception e) stderr.writeln("query"); }(); }
    if (!markers) {
        import qsym.choiceproduct : choiceProduct;
        auto independent = choiceProduct(a,result,axis,normalize);
        if (independent.available) return independent;
    }
    if (markers && !cumulative) {
        import qsym.shiftedreport : shiftedReport;
        auto translated = shiftedReport(a,result);
        if (translated.available) return translated;
    }
    if (!errorOnly && syntax !is null) {
        import qsym.extremes : extremeReport;
        auto extreme = extremeReport(a,result,markers,normalize,syntax,mean);
        if (extreme.available && (!mean || extreme.law.mean.length)) return extreme;
    }
    // The ordered product is exact in any context. A terminal observation
    // can have a stronger analytic theorem directly on the transition
    // operator. Use its independently certified reduction if it succeeds.
    auto prefix = result;
    if (result.bindings !is null && result.bindings.beforePaths(prefix.reduction)) {
        auto analytic = queryReport(a,prefix,markers,axis,mean,errorOnly,normalize,syntax,nestedMarkers,cumulative);
        if (analytic.available && (!mean || analytic.law.mean.length)) {
            result = prefix;
            return analytic;
        }
    }
    if (syntax !is null) {
        import qsym.drawnreport : drawnReport;
        auto drawn = drawnReport(a,result,markers,normalize,syntax,axis,mean);
        if (drawn.available && (!mean || drawn.law.mean.length)) return drawn;
        import qsym.scanreport : scanReport;
        auto scanned = scanReport(a,result,markers,normalize,syntax,axis,mean);
        if (scanned.available && (!mean || scanned.law.mean.length)) return scanned;
        import qsym.rowproduct : rowProduct;
        auto rows = rowProduct(a,result,axis,normalize,*syntax,markers,mean);
        if (rows.available && (!mean || rows.meanFromLaw) && (!errorOnly || rows.relation != "Factored"))
            return presentMarginals(a,result,rows);
        // A short draw can be expanded before it joins another row.
        // Switch to the unexpanded proof only when it gives a complete
        // observation. Export must replay the same reduction we observed.
        auto alternative = result;
        if (markers && result.bindings !is null && !result.exhausted && !result.lowered &&
            result.bindings.compactFiniteRows(alternative.reduction)) {
            scanned = scanReport(a,alternative,markers,normalize,syntax,axis,mean);
            if (scanned.available && (!mean || scanned.law.mean.length)) {
                result.reduction = alternative.reduction;
                return scanned;
            }
            rows = rowProduct(a,alternative,axis,normalize,*syntax,markers,mean);
            if (rows.available && (!mean || rows.meanFromLaw) && (!errorOnly || rows.relation != "Factored")) {
                result.reduction = alternative.reduction;
                return presentMarginals(a,result,rows);
            }
        }
    }
    if (!errorOnly) {
        import qsym.partitionreport : spellChoices;
        auto candidate = result;
        auto mixed = spellChoices(candidate) ? zeroDensityReport(a,candidate,markers,normalize) : Report.init;
        if (mixed.available && (!mean || mixed.law.mean.length && mixed.provesMean)) {
            result = candidate;
            return mixed;
        }
    }
    auto report = normalize ? terminalReport(a,result,markers,axis,syntax,nestedMarkers) :
        unnormalizedReport(a,result,markers,syntax,nestedMarkers,axis);
    // A normalized law may already be known only on bounded probes.
    // If the requested moment is missing, try the scored draw before
    // falling back to a residual integral against that law.
    if (normalize && !cumulative && (!report.available || mean && !report.law.mean.length)) {
        import qsym.indexeduniform : indexedUniform;
        if (markers && syntax !is null) {
            auto uniform = indexedUniform(a,result,axis,*syntax);
            if (uniform.available) return uniform;
        }
        import qsym.weightedrange : weightedRange;
        auto range = weightedRange(a,result,markers,axis);
        if (range.available) return range;
        import qsym.quadraticscores : quadraticScores;
        auto scores = quadraticScores(a,result,markers,axis);
        if (scores.available) return scores;
    }
    if (!report.available && !cumulative) {
        import qsym.boxradius : boxRadius;
        auto radius = boxRadius(a,result,markers,axis,normalize);
        if (radius.available) return radius;
        import qsym.gaussiansections : gaussianSections;
        auto sections = gaussianSections(a,result,markers,axis,normalize);
        if (sections.available) return sections;
        if (markers && (!mean || normalize)) {
            import qsym.gaussianquotient : gaussianQuotient;
            auto quotient = gaussianQuotient(a,result,axis,mean);
            if (quotient.available) return quotient;
        }
    }
    if (markers && !cumulative && !report.available) {
        import qsym.gaussianjoint : gaussianJoint;
        auto joint = gaussianJoint(a,result,axis,normalize);
        if (joint.available) return joint;
    }
    // Signed variances split mass between the continuous law and a
    // failure marker. Reuse the checked draw for all four observations.
    if (markers && (!report.available || (cumulative && !report.pointView(axis,true).length))) {
        import qsym.variancescale : varianceScale;
        auto scale = varianceScale(a,result,axis,cumulative,normalize);
        if (scale.available) return scale;
    }
    // Keep a cell decomposition when one is already available. Otherwise
    // an alternating sum over the distinct endpoints works across signs.
    if (!markers && !report.available) {
        import qsym.intervalproduct : intervalProduct;
        auto box = intervalProduct(a,result);
        if (box.available) return box;
    }
    // Mean queries on marked laws require tests of inner measures,
    // which need not be total. Replay their scalar integrals directly.
    if (mean && report.probe !is null && report.probe.arguments.length)
        report = Report.init;
    // Identity is unbounded. A law on bounded terminal probes alone
    // is insufficient for its mean, so use the original score integral.
    import std.algorithm : among;
    if (mean && report.terms !is null && report.terms.conditioned && !report.law.mean.length) {
        // The mean can depend on more conditions on the parameters than the law.
        import qsym.choicereport : choiceReport;
        import qsym.densityreport : densityReport;
        auto choices = whole(choiceReport(a,result,markers,normalize,variables(syntax),true));
        report = choices.available ? choices : whole(densityReport(a,result,markers,normalize,variables(syntax),true));
    }
    if (mean && report.relation.among("BoundedEq","ImageEq","MarkedBoundedEq","BoundedNormalized","MarkedBoundedNormalized") && !report.provesMean)
        report = Report.init;
    if (report.law.literal.length) return report;
    if (mean && !errorOnly && !report.available) {
        import qsym.meanreport : meanReport;
        auto direct = meanReport(a,result,markers,normalize);
        if (direct.available) return direct;
        import qsym.roundreport : roundReport;
        auto rounds = roundReport(a,result,markers,normalize,syntax,true);
        if (rounds.available && rounds.law.mean.length && !rounds.limits.length) return rounds;
    }
    if (!mean && !errorOnly && normalize) {
        auto image = rowReport(a,result,true,markers);
        if (image.available) return image;
    }
    // Finite expansion may have consumed *all* recursive calls while
    // leaving open integrals. Retry that failed observation on the
    // compact operator. This covers small counts and large counts alike.
    if (!markers && !report.available && result.bindings !is null && !result.exhausted &&
        !result.lowered && result.bindings.integrateContinuous()) {
        auto compact = result;
        if (result.bindings.compactFiniteRows(compact.reduction,0,true)) {
            auto candidate = normalize ? terminalReport(a,compact,false,axis,syntax,nestedMarkers) :
                unnormalizedReport(a,compact,false,syntax,nestedMarkers,axis);
            if (candidate.available && (!mean || candidate.provesMean && candidate.law.mean.length)) {
                result = compact;
                return candidate;
            }
        }
    }
    if (!errorOnly && !report.available && syntax !is null) {
        import qsym.drawnreport : drawnReport;
        auto drawn = drawnReport(a,result,markers,normalize,syntax,axis,mean,false);
        if (drawn.available && (!mean || drawn.law.mean.length)) return drawn;
    }
    if (!mean && !errorOnly && !markers && !report.available && syntax !is null) {
        import qsym.retainedrows : retainedRows;
        auto rows = retainedRows(a,result,*syntax,axis,normalize);
        if (rows.available) return rows;
    }
    // Marginalize entire blocks of temporary draws in a path of comparisons.
    if (!errorOnly && !markers && !report.available) {
        import qsym.gaussiancomparison : gaussianComparisons;
        auto compared = gaussianComparisons(a,result,axis,normalize,mean);
        if (compared.available && (!mean || compared.law.mean.length)) return compared;
    }
    if (markers && normalize && !mean && !report.available) {
        import qsym.gaussiantrial : gaussianTrial;
        auto trial = gaussianTrial(a,result);
        if (trial.available) return trial;
    }
    if (!mean && !errorOnly && !report.available) {
        import qsym.jointfactors : jointFactors;
        auto paired = jointFactors(a,result,axis,markers);
        if (paired.available) return paired;
    }
    if (!markers && !mean && !errorOnly && !report.available) {
        import qsym.mellin : jointProduct;
        auto paired = jointProduct(a,result,axis,normalize);
        if (paired.available) return paired;
    }
    if (normalize && !mean && !errorOnly && !markers) {
        auto scaled = normalizedScale(a,result,axis);
        if (scaled.available) return scaled;
    }
    if (markers && syntax !is null) {
        auto choice = checkedAlternatives(a,*syntax,result,mean);
        if (choice.available) return choice;
        if (normalize) {
            import qsym.parametric : parametric;
            auto draw = parametric(a,*syntax,result,axis);
            if (draw.available) return draw;
            import qsym.parametricmoment : parametricMoment;
            auto moment = parametricMoment(a,*syntax,result,axis);
            if (moment.available) return moment;
        }
    }
    if (!mean && !markers && syntax !is null) {
        auto point = guardedPoint(a,*syntax,result,normalize);
        if (point.available) return point;
        if (!errorOnly) {
            auto constant = constantValue(a,*syntax,result,normalize);
            if (constant.available) return constant;
            if (normalize) {
                auto rows = supportedRows(a,result,true);
                if (rows.available) return rows;
                auto supported = pointSupport(a,result,true);
                if (supported.available) return supported;
            }
        }
    }
    if (!(mean || errorOnly)) {
        // A point with a symbolic payload cannot be printed as a closed
        // Lean literal. Keep the original endpoint and prove its mass.
        // An undefined payload cannot satisfy this test.
        if (syntax !is null) {
            auto exact = exactPoint(a,*syntax,result,normalize,markers,nestedMarkers);
            if (exact.available) return exact;
            auto common = commonRows(a,*syntax,result,normalize,markers);
            if (common.available) return common;
            if (!report.available) {
                import qsym.affinerows : affineRows;
                auto image = affineRows(a,result,*syntax,axis,markers,normalize);
                if (image.available) return image;
            }
        }
    }
    // A pushforward of unit-mass draws works for both raw and
    // normalized queries, including the early raw-law exit below.
    if (!cumulative && !report.available) {
        import qsym.rowimage : rowImage;
        auto image = rowImage(a,result,markers,mean,normalize);
        if (image.available) return image;
    }
    import qsym.statistics : statistics;
    import qsym.collected : outcomeType;
    import qsym.types : TypeKind;
    import qsym.ir : Rational;
    // On Bool, unlike larger carriers, the constant and indicator
    // scores span every total test. Only request the indicator where
    // it determines the complete law.
    bool booleanLaw, unitLaw;
    if (!(mean || errorOnly)) {
        auto carrier = outcomeType(result,markers);
        import qsym.types : TypeId;
        booleanLaw = carrier != TypeId.init && result.bindings.typePool.view(carrier).kind == TypeKind.boolean;
        unitLaw = carrier != TypeId.init && result.bindings.typePool.view(carrier).kind == TypeKind.unit;
        if (!normalize && !booleanLaw && !unitLaw) {
            if (syntax is null) return report;
            if (!markers) {
                auto raw = restrictedDensity(a,*syntax,result,axis);
                if (raw.available) return raw;
            }
            auto law = scoreLaw(a,*syntax,result,markers,axis,false);
            if (law.available) return law;
            auto b = result.bindings, root = b.node(result.reduction.output);
            while (root.op == BoundOp.distributionScale) root = b.node(b.at(root.b));
            if (root.op == BoundOp.distributionAdd) {
                auto mixture = mixtureReport(a,*syntax,result,markers,axis,statistics(a,result,markers,false,false),false);
                if (mixture.available) {
                    mixture.law.error = (mixture.readings.evidence-mixture.readings.surviving).toString;
                    return mixture;
                }
            }
            if (!markers) return law;
            return nullProjection(a,result,true,false);
        }
    }
    if (!mean && !errorOnly && !booleanLaw && syntax !is null) {
        auto retained = scoreLaw(a,*syntax,result,markers,axis,true);
        if (retained.available) return retained;
        if (!markers && normalize) {
            auto filtered = restrictedDensity(a,*syntax,result,axis,true);
            if (filtered.available) return filtered;
            import qsym.densityreport : densityReport;
            auto plain = whole(densityReport(a,result,false,true,variables(syntax),false,true,axis));
            if (plain.available) return plain;
        }
    }
    if (markers && !report.available && normalize && !cumulative && syntax !is null) {
        auto image = unitImage(a,*syntax,result,axis,mean);
        if (image.available) return image;
    }
    import qsym.statistics : tryStatistics;
    Statistics* attempted;
    auto r = tryStatistics(a,result,markers,mean || booleanLaw,normalize && !booleanLaw,mean && !errorOnly,attempted);
    if (r !is null && markers && !mean && !errorOnly && !report.available) {
        import qsym.conditionalvariance : conditionalVariance;
        auto joint = conditionalVariance(a,result,axis,r);
        if (joint.available) return joint;
    }
    if (r is null && booleanLaw && normalize)
        r = statistics(a,result,markers,false,normalize);
    if (r is null && !errorOnly && markers && syntax !is null && (mean || booleanLaw)) {
        import qsym.eventlaw : guardedEvent;
        auto event = guardedEvent(a,result,*syntax,axis,normalize);
        if (event.available && !hasNegativeScale(a,result)) return event;
    }
    if (r is null && mean && !errorOnly && normalize && !hasNegativeScale(a,result)) {
        auto zero = centeredMean(a,result,markers,attempted);
        if (zero.available) return zero;
    }
    if (r is null || normalize && mean && r.surviving.zero) return report;
    if (unitLaw && (!normalize || !r.evidence.zero)) {
        // On a singleton carrier the mass determines every total test.
        import qsym.collected : Points;
        Points points;
        if (!r.surviving.zero) points.add("()","()",r.surviving);
        auto law = points.render("Unit",r.evidence,r.evidence-r.surviving,normalize);
        if (!law.literal.length) return Report.init;
        if (!axis.length) {
            law.display = (normalize ? r.surviving/r.evidence : r.surviving).toString;
            law.atoms = null;
        }
        report = Report(law,"UnitProjection");
    } else if (booleanLaw && (!normalize || !r.evidence.zero)) {
        import qsym.collected : Points;
        import qsym.binding : BoundTerm;
        if (r.integral.output == BoundTerm.init || hasNegativeScale(a,result)) return report;
        if (r.symbolic) {
            if (syntax is null) return report;
            report = booleanWeights(a,result,*syntax,*r,normalize);
            if (!report.complement) return Report.init;
        } else {
            if (r.moment < Rational(0) || r.moment > r.surviving) return report;
            Points points;
            if (r.surviving > r.moment) points.add("(false)","(false)",r.surviving-r.moment);
            if (!r.moment.zero) points.add("(true)","(true)",r.moment);
            auto law = points.render("Bool",r.evidence,r.evidence-r.surviving,normalize);
            if (!law.literal.length) return report;
            report = Report(law,"BooleanProjection");
        }
    } else if (!(mean || errorOnly) && syntax !is null && !r.surviving.zero && !r.evidence.zero) {
        // Discharge null atomic summands before projecting a full mixture.
        // Removing an arbitrary zero-scaled continuous component would
        // change the domain of partial integrals.
        if (r.evidence.one && r.surviving.one) report = directDensity(a,*syntax,result,markers,axis);
        if (report.density == BoundTerm.init)
            report = mixtureReport(a,*syntax,result,markers,axis,r,normalize);
        if (report.density == BoundTerm.init) return Report.init;
    } else if (!(mean || errorOnly) && markers && r.surviving.zero && !r.evidence.zero) {
        return nullProjection(a,result,true,normalize,r);
    } else if (!(mean || errorOnly)) {
        // Projecting a measure with zero evidence selects the empty law.
        // Even signed kernels have this query semantics. Do not conclude
        // anything about their unnormalized action on nonconstant tests.
        if (!r.evidence.zero || hasNegativeScale(a,result)) return report;
        auto b = result.bindings, empty = result;
        empty.reduction.output = b.distribution(b.empty(),BoundOp.distributionZero,[],
                                                 b.typePool.view(b.type(result.reduction.output)).fields[0]);
        auto law = markers ? checkedCollected(a,empty) : collected(a,empty);
        if (!law.literal.length) law = productCollected(a,empty,markers);
        if (!law.literal.length) return report;
        report = Report(law,"ZeroEvidence");
    }
    report.readings = r;
    if (!r.integralOnly)
        report.law.error = !normalize ? (r.evidence-r.surviving).toString : r.evidence.zero ? "1" : ((r.evidence-r.surviving)/r.evidence).toString;
    if (r.moments.length) {
        import qsym.product : productCarrier;
        import qsym.productmean : describeMoments;
        auto ty = outcomeType(result,markers), b = result.bindings;
        report.law.leanType = productCarrier(a,b,ty);
        describeMoments(report.law,b.typePool,ty,normalize ? r.surviving : Rational(1),r.moments);
        if (!report.law.leanType.length || !report.law.mean.length) return Report.init;
    } else if (mean) {
        auto kind = result.bindings.typePool.view(outcomeType(result,markers)).kind;
        report.law.score = kind == TypeKind.boolean ? "fun x => if x then 1 else 0" : "fun x => (x : ℝ)";
        if (r.symbolic) {
            if (syntax is null) return Report.init;
            auto view = result;
            view.reduction = r.division;
            view.outputAxis = null;
            report.law.mean = syntax.format(a,view);
        } else report.law.mean = (normalize ? r.moment/r.surviving : r.moment).toString;
    }
    return report;
}

// Compute the complement on raw masses. The common evidence factor
// is applied to both events, including in a checked observation.
private Report booleanWeights(Arena a, FunctionResult result, ref FunctionSyntax syntax,
                              ref Statistics r, bool normalize) {
    import qsym.ir : Rational;
    auto b = result.bindings, x = r.division.output, ctx = b.empty(), one = a.real_(1);
    auto minus = b.primitive(a.mul(one,one,true),[x,b.scalar(ctx,a.real_(-1))]);
    auto rest = b.primitive(a.add(one,one,true),[b.scalar(ctx,a.real_(r.surviving)),minus]);
    auto reduction = b.normalize(rest,4096,true);
    if (reduction.exhausted || b.node(reduction.output).op != BoundOp.scalar) return Report.init;
    auto factor = normalize ? Rational(1) / r.evidence : Rational(1);
    auto prefix = factor.one ? "" : factor.toString ~ "·";
    Collected law;
    law.leanType = "Bool";
    law.mass = r.evidence.toString;
    law.successMass = r.surviving.toString;
    law.values = ["(false)","(true)"];
    result.outputAxis = null;
    foreach (i,weight; [reduction,r.division]) {
        result.reduction = weight;
        auto shown = prefix ~ "(" ~ syntax.format(a,result) ~ ")·";
        law.factors ~= shown;
        law.atoms ~= shown ~ "δ" ~ law.values[i];
    }
    law.display = law.atoms[0] ~ "+" ~ law.atoms[1];
    auto report = Report(law,"BooleanProjection");
    report.complement = new BindingResult;
    *report.complement = reduction;
    return report;
}

// A rejected branch has zero evidence. The live branch can already be
// reported as a unit atom. A missing test is neither of these cases.
private Report guardedPoint(Arena a, ref FunctionSyntax syntax, FunctionResult result, bool normalize) {
    import qsym.ir : Op;
    if (result.bindings is null || result.scalarOnly || result.lowered || result.exhausted) return Report.init;
    auto b = result.bindings, n = b.node(result.reduction.output);
    if (n.op != BoundOp.conditional) return Report.init;
    auto test = b.at(n.a), predicate = b.node(test);
    if (predicate.op != BoundOp.scalar) return Report.init;
    bool live = b.node(b.at(n.c)).op == BoundOp.distributionZero;
    if (!live && b.node(b.at(n.b)).op != BoundOp.distributionZero) return Report.init;
    auto atom = b.at(live ? n.b : n.c);
    if (b.node(atom).op != BoundOp.distributionDirac) return Report.init;
    auto domain = b.normalize(b.defined(test),4096,true);
    if (domain.exhausted || domain.output != b.scalar(b.empty(),a.boolean(true))) return Report.init;
    auto branch = result;
    branch.reduction.output = atom;
    auto report = exactPoint(a,syntax,branch,normalize);
    if (report.readings is null) return Report.init;
    report.guarded = new GuardedPoint(test,atom,live,domain,report.readings.total);
    report.readings = null;
    auto p = a.at(predicate.data), node = a.view(p);
    auto opposite = node.op == Op.not_ ? a.at(node.a) : a.not_(p);
    auto reduced = b.normalize(b.scalar(b.empty(),opposite),4096,true);
    if (!reduced.exhausted && b.node(reduced.output).op == BoundOp.scalar)
        opposite = a.at(b.node(reduced.output).data);
    auto retain = "[" ~ syntax.scalar.format(a,live ? p : opposite) ~ "]";
    auto reject = "[" ~ syntax.scalar.format(a,live ? opposite : p) ~ "]";
    auto factor = retain ~ "·";
    report.law.display = report.law.atoms[0] = factor ~ report.law.display;
    report.law.coordinates[0].factor = report.law.factors[0] = factor;
    report.law.error = normalize ? reject : "0";
    report.law.mass = report.law.successMass = retain;
    report.relation = normalize ? "Guarded" : "TotalEq";
    return report;
}

// A marker lift is the bind of a law with precisely x ↦ δ(δ(x)).
// In a terminal observation only, a unit scale on the lifted law may be
// dropped. A different continuation might reject or fail on some inputs.
private uint successSource(Arena a, FunctionResult result, uint id) {
    import qsym.ir : Number;
    auto b = result.bindings, n = b.node(b.at(id));
    if (n.op == BoundOp.distributionScale) {
        auto w = b.node(b.at(n.a));
        Number v;
        if (w.op != BoundOp.scalar || !b.literalNumber(a.at(w.data),v) || !v.re.one) return uint.max;
        n = b.node(b.at(n.b));
    }
    if (n.op != BoundOp.distributionBind) return uint.max;
    auto body = b.node(b.at(n.b));
    if (body.op != BoundOp.lambda) return uint.max;
    foreach (_; 0 .. 2) {
        body = b.node(b.at(body.a));
        if (body.op != BoundOp.distributionDirac) return uint.max;
    }
    auto arg = b.node(b.at(body.a));
    return arg.op == BoundOp.variable && arg.data == 0 ? n.a : uint.max;
}

/// A checked observation with a symbolic guard can carry an entire finite
/// law in its success branch. Keep a single guard for the whole law, also
/// when taking point probabilities or a cumulative distribution.
private Report checkedAlternatives(Arena a, ref FunctionSyntax syntax, FunctionResult result, bool mean) {
    import qsym.scoreprobe : checkedChoice;
    import qsym.collected : outcomeType;
    import qsym.ir : Op;
    import qsym.types : TypeId;
    auto b = result.bindings;
    if (b is null || !b.integrateDiscrete() || result.exhausted ||
        outcomeType(result,true) == TypeId.init || (!syntax.scalar.variables.length && !syntax.functions.length) ||
        hasNegativeScale(a,result)) return Report.init;
    auto probe = new ObservationProbe;
    BoundTerm[] points, weights;
    if (!checkedChoice(a,b,result.reduction.output,probe,points,weights)) return Report.init;
    string display(BoundTerm x) {
        if (b.node(x).op == BoundOp.scalar) return syntax.scalar.format(a,a.at(b.node(x).data));
        auto view = result;
        view.reduction.output = x;
        view.outputAxis = null;
        return syntax.format(a,view);
    }
    auto p = probe.choice.test;
    probe.choice.condition = display(p);
    auto complement = b.normalize(b.primitive(a.not_(a.boolean(false)),[p]),4096,true);
    if (complement.exhausted) return Report.init;
    Report report;
    report.relation = "CheckedChoice";
    report.probe = probe;
    report.symbolicLaw = true;
    report.law.error = "[" ~ display(complement.output) ~ "]";
    if (mean) {
        import qsym.statistics : numericScore;
        import qsym.ir : Sort;
        auto item = outcomeType(result,true);
        Sort sort;
        if (!b.typePool.scalarSort(item,sort) || sort == Sort.complex) return Report.init;
        auto trace = probe.choice;
        auto score = b.lambda(numericScore(a,b,item,sort));
        auto weighted = b.distribution(b.empty(),BoundOp.distributionWeight,[score,trace.kept]);
        trace.integral = b.normalize(b.distribution(b.empty(),BoundOp.distributionMass,[weighted]),4096,true);
        auto m = trace.integral.output;
        if (trace.integral.exhausted || b.node(m).op != BoundOp.scalar) return Report.init;
        trace.integralDomain = b.normalize(b.defined(m),4096,true);
        if (trace.integralDomain.exhausted || trace.integralDomain.output != b.scalar(b.empty(),a.boolean(true)))
            return Report.init;
        report.law.score = sort == Sort.boolean ? "fun x => if x then 1 else 0" : "fun x => (x : ℝ)";
        auto value = b.primitive(a.mask(a.boolean(false),a.real_(0)),[p,m]);
        report.law.mean = display(value);
    }
    foreach (i,x; points) {
        string factor;
        if (weights[i] != BoundTerm.init) {
            auto w = a.at(b.node(weights[i]).data);
            factor = syntax.scalar.format(a,w);
            if (a.view(w).op == Op.add) factor = "(" ~ factor ~ ")";
            factor ~= "·";
        }
        auto term = a.at(b.node(x).data);
        auto value = "(" ~ syntax.scalar.format(a,term) ~ ")";
        report.law.values ~= value;
        report.law.factors ~= factor;
        report.law.atoms ~= factor ~ "δ" ~ value;
    }
    return report;
}

/// A marked observation can hide the retained input behind multiple binds.
/// Use the residual integral against an arbitrary score to recover its
/// density. The conditioning mass is established by a separate reduction.
private Report scoreLaw(Arena a, ref FunctionSyntax syntax, FunctionResult result,
                        bool markers, string axis, bool normalize) {
    import qsym.collected : outcomeType;
    import qsym.ir : Sort, Rational;
    import qsym.scoreprobe : scoreDensity;
    import qsym.statistics : statistics;
    auto b = result.bindings;
    if (!axis.length || !b.integrateContinuous() || outcomeType(result,markers) != b.scalarType(Sort.real_) ||
        hasNegativeScale(a,result)) return Report.init;
    auto proof = scoreDensity(a,b,result.reduction.output,markers);
    if (proof is null) return Report.init;
    result.reduction.output = proof.density;
    result.outputAxis = axis;
    auto shown = syntax.format(a,result);
    if (!shown.length) return Report.init;
    Report report;
    if (normalize) {
        // Keep the normalized weight of a punctured row under its
        // support mask, using the same positive-mass proof as below.
        auto integral = proof.offset == BoundTerm.init ? statistics(a,result,false,false) : null;
        if (integral !is null) {
            if (integral.evidence.zero) return Report.init;
            report.law.mass = integral.evidence.toString;
            proof.mass = integral.total;
            if (!integral.evidence.one)
                shown = (Rational(1)/integral.evidence).toString ~ "·" ~ shown;
        } else {
            // Normalize underneath the integral only after establishing a
            // strictly positive normalizer. Keep the domain mask in qsym.
            import qsym.factorreport : positiveNormalizer;
            auto total = b.distribution(b.empty(),BoundOp.distributionMass,[proof.density]);
            auto mass = b.normalize(total,4096,true);
            auto z = b.node(mass.output);
            if (mass.exhausted || z.op != BoundOp.scalar) return Report.init;
            report.law.mass = positiveNormalizer(a,b,z.data);
            if (!report.law.mass.length) return Report.init;
            auto entry = b.at(b.node(proof.weight).a);
            auto factor = b.scalar(b.context(entry),a.mask(a.nonzero(a.at(z.data)),a.inv(a.at(z.data))));
            auto product = b.primitive(a.mul(a.real_(1),a.real_(1),true),[entry,factor]);
            auto weighted = b.distribution(b.empty(),BoundOp.distributionWeight,
                [b.lambda(product),b.at(b.node(proof.density).b)]);
            auto trace = b.normalize(weighted,4096,true);
            if (trace.exhausted || b.node(trace.output).op != BoundOp.distributionWeight) return Report.init;
            proof.mass = mass;
            proof.normalized = trace;
            result.reduction = trace;
            shown = syntax.format(a,result);
        }
    }
    report.law.display = shown;
    report.law.leanType = "ℝ";
    report.relation = "ScoreDensity";
    report.probe = new ObservationProbe(proof.probe);
    report.probe.continuous = proof;
    report.density = proof.density;
    return report;
}

/// A zero first moment needs a positive mass, but does not require
/// the exact value of its reciprocal. The checked case must additionally
/// prove that the total and surviving masses agree.
private Report centeredMean(Arena a, FunctionResult result, bool markers, Statistics* attempted) {
    import qsym.statistics : massReduction;
    import qsym.collected : outcomeType;
    import qsym.factorreport : positiveNormalizer;
    import qsym.ir : Sort, Number;
    auto b = result.bindings;
    if (outcomeType(result,markers) != b.scalarType(Sort.real_) ||
        !b.integrateContinuous() || !b.integrateDiscrete() || result.exhausted) return Report.init;
    auto ctx = b.empty(), original = result.reduction.output;
    auto total = massReduction(b,original,attempted);
    auto z = b.node(total.output);
    if (total.exhausted || z.op != BoundOp.scalar) return Report.init;
    auto evidence = positiveNormalizer(a,b,z.data);
    if (!evidence.length) return Report.init;
    auto live = original, success = total;
    if (markers) {
        auto inner = b.push(ctx,b.typePool.distribution(b.scalarType(Sort.real_)));
        live = b.distribution(ctx,BoundOp.distributionBind,[original,b.lambda(b.variable(inner,0))]);
        success = massReduction(b,live,attempted);
        if (success.exhausted || success.output != total.output) return Report.init;
    }
    auto axis = b.push(ctx,b.scalarType(Sort.real_));
    auto score = b.distribution(ctx,BoundOp.distributionWeight,[b.lambda(b.variable(axis,0)),live]);
    auto moment = massReduction(b,score,attempted);
    Number x;
    auto v = b.node(moment.output);
    if (moment.exhausted || v.op != BoundOp.scalar || !b.literalNumber(a.at(v.data),x) || !x.zero)
        return Report.init;
    auto stats = new Statistics;
    stats.total = total;
    stats.success = success;
    stats.integral = moment;
    stats.marked = markers;
    Report report;
    report.readings = stats;
    report.relation = "CenteredMean";
    report.law.mass = evidence;
    report.law.mean = "0";
    report.law.error = "0";
    report.law.score = "fun x => (x : ℝ)";
    return report;
}

/// A zero signed mass alone says nothing about the action on other tests.
/// Instead integrate the nonnegative success mass of the terminal rows
/// against Lebesgue measure with the original density removed. If it is
/// zero for every enclosing argument, no outer source can make these
/// successes visible. The scalar reduction checks all exceptional rows.
private Report nullProjection(Arena a, FunctionResult result, bool markers, bool normalize, Statistics* stats = null) {
    import qsym.collected : Points, outcomeType;
    import qsym.statistics : statistics;
    import qsym.ir : Sort;
    import std.conv : text;
    auto b = result.bindings;
    if (b is null || !b.integrateContinuous() || result.exhausted || result.scalarOnly || result.lowered)
        return Report.init;
    import qsym.product : productCarrier;
    import qsym.types : TypeId;
    auto ty = outcomeType(result,markers);
    if (ty == TypeId.init) return Report.init;
    auto carrier = productCarrier(a,b,ty);
    if (!carrier.length) return Report.init;
    auto dt = b.typePool.distribution(ty);
    bool realChart = ty == b.scalarType(Sort.real_);
    auto tree = result.reduction.output;
    if (!markers) {
        auto bind = b.node(tree);
        if (bind.op != BoundOp.distributionBind || b.type(b.at(bind.a)) != b.typePool.distribution(dt))
            return Report.init;
        auto fn = b.node(b.at(bind.b));
        if (fn.op != BoundOp.lambda) return Report.init;
        auto arg = b.node(b.at(fn.a));
        if (arg.op != BoundOp.variable || arg.data != 0) return Report.init;
        tree = b.at(bind.a);
    }

    uint budget = 256;
    string witness(uint id) {
        if (!budget) return null;
        --budget;
        auto n = b.node(b.at(id));
        switch (n.op) {
        case BoundOp.distributionDirac:
            auto payload = b.node(b.at(n.a));
            if (payload.op == BoundOp.distributionZero) return ".fail";
            if (payload.op == BoundOp.distributionDirac) return "(.point _)";
            return null;
        case BoundOp.distributionZero: return ".reject";
        case BoundOp.conditional:
        case BoundOp.distributionAdd:
            bool branch = n.op == BoundOp.conditional;
            auto left = witness(branch ? n.b : n.a);
            auto right = witness(branch ? n.c : n.b);
            return left.length && right.length ?
                (branch ? "(.branch _ " : "(.add ") ~ left ~ " " ~ right ~ ")" : null;
        default: return null;
        }
    }

    string steps, closing, applied = "@probe@";
    for (uint depth; depth < 32; ++depth) {
        auto bind = b.node(tree);
        if (bind.op != BoundOp.distributionBind) return Report.init;
        auto source = b.node(b.at(bind.a)), kernel = b.node(b.at(bind.b));
        if (kernel.op != BoundOp.lambda) return Report.init;
        auto row = b.at(kernel.a);
        if (b.node(row).op == BoundOp.distributionBind) {
            auto name = text("outer",depth);
            steps ~= "(Distribution.NullProjection.rows _ _ fun " ~ name ~ " => ";
            closing ~= ")";
            applied = "(Distribution.NullProjection.specialize " ~ applied ~ " " ~ name ~ ")";
            tree = row;
            continue;
        }
        if (source.op != BoundOp.distributionWeight ||
            b.node(b.at(source.b)).op != BoundOp.distributionLebesgue ||
            b.node(b.at(source.a)).op != BoundOp.lambda) return Report.init;
        auto proof = witness(kernel.a);
        if (!proof.length) return Report.init;
        if (stats is null) stats = statistics(a,result,markers,false,normalize);
        if (stats is null || !stats.surviving.zero) return Report.init;
        auto inner = b.context(row), ctx = b.context(tree);
        auto project = b.lambda(b.variable(b.push(inner,dt),0));
        auto payload = b.distribution(inner,BoundOp.distributionBind,[row,project]);
        auto score = b.lambda(b.distribution(inner,BoundOp.distributionMass,[payload]));
        auto base = b.distribution(ctx,BoundOp.distributionLebesgue,[]);
        auto probe = b.distribution(ctx,BoundOp.distributionMass,
            [b.distribution(ctx,BoundOp.distributionWeight,[score,base])]);
        auto zero = b.scalar(ctx,a.real_(0));
        foreach (_; 0 .. depth) {
            probe = b.lambda(probe);
            zero = b.lambda(zero);
        }
        auto check = b.normalize(probe,4096,true);
        if (check.exhausted || check.output != zero) return Report.init;
        steps ~= "(Distribution.NullProjection." ~ (realChart ? "realDensity" : "density") ~ " _ _ (fun _ => " ~ proof ~ ") (" ~
            applied ~ ".trans (congrArg some Int.cast_zero)))" ~ closing;
        Points points;
        auto law = points.render(carrier,stats.evidence,stats.evidence,normalize);
        auto report = Report(law,"NullProjection",steps);
        report.probe = new ObservationProbe(check);
        report.probedTree = b.distribution(b.empty(),BoundOp.distributionZero,[],ty);
        report.readings = stats;
        return report;
    }
    return Report.init;
}

/// A real kernel can return a constant up to a null set of exceptional
/// rows. Probe the entire complement of a proposed point in each row.
/// The caller may observe the normalized law on total tests only. Neither
/// the row nor the original bind can be replaced inside another program.
private Report pointSupport(Arena a, FunctionResult result, bool normalize) {
    import qsym.ir : Sort, Number, Rational;
    auto b = result.bindings, ctx = b.empty(), rt = b.scalarType(Sort.real_);
    auto law = result.reduction.output, bind = b.node(law);
    if (!b.integrateContinuous() || bind.op != BoundOp.distributionBind ||
        b.type(law) != b.typePool.distribution(rt) || hasNegativeScale(a,result)) return Report.init;
    auto source = b.node(b.at(bind.a)), kernel = b.node(b.at(bind.b));
    if (kernel.op != BoundOp.lambda || source.op != BoundOp.distributionWeight ||
        b.node(b.at(source.b)).op != BoundOp.distributionLebesgue ||
        b.node(b.at(source.a)).op != BoundOp.lambda) return Report.init;

    // Closed atoms only propose witnesses. A second distinct atom might
    // still occur on a null or unreachable path.
    Rational[] candidates;
    uint budget = 256;
    string proof(uint id) {
        if (!budget) return null;
        --budget;
        auto n = b.node(b.at(id));
        switch (n.op) {
        case BoundOp.distributionDirac:
            auto point = b.node(b.at(n.a));
            Number value;
            import std.algorithm : canFind;
            if (point.op == BoundOp.scalar && candidates.length < 4 &&
                b.literalNumber(a.at(point.data),value) && !candidates.canFind(value.re))
                candidates ~= value.re;
            return "(.point _)";
        case BoundOp.distributionZero: return ".reject";
        case BoundOp.conditional:
        case BoundOp.distributionAdd:
            bool branch = n.op == BoundOp.conditional;
            auto left = proof(branch ? n.b : n.a);
            auto right = proof(branch ? n.c : n.b);
            return left.length && right.length ?
                (branch ? "(.branch _ " : "(.add ") ~ left ~ " " ~ right ~ ")" : null;
        default: return null;
        }
    }
    auto witness = proof(kernel.a);
    if (!witness.length || !candidates.length) return Report.init;
    auto row = b.at(kernel.a), inner = b.context(row), pair = b.push(inner,rt);
    auto one = a.real_(1), zero = a.real_(0);
    foreach (candidate; candidates) {
        auto point = a.real_(candidate);
        auto neg = b.primitive(a.mul(one,one,true),[b.scalar(pair,a.real_(-1)),b.scalar(pair,point)]);
        auto delta = b.primitive(a.add(one,one,true),[b.variable(pair,0),neg]);
        auto away = b.primitive(a.nonzero(one),[delta]);
        auto test = b.lambda(b.primitive(a.mask(a.boolean(true),one),[away,b.scalar(pair,one)]));
        auto residual = b.distribution(inner,BoundOp.distributionWeight,[test,row]);
        auto score = b.lambda(b.distribution(inner,BoundOp.distributionMass,[residual]));
        auto base = b.distribution(ctx,BoundOp.distributionLebesgue,[]);
        auto outside = b.distribution(ctx,BoundOp.distributionWeight,[score,base]);
        auto off = b.normalize(b.distribution(ctx,BoundOp.distributionMass,[outside]),4096,true);
        if (off.exhausted || off.output != b.scalar(ctx,zero)) continue;
        auto total = b.distribution(ctx,BoundOp.distributionMass,[law]);
        auto positive = b.normalize(b.primitive(a.lt(zero,one),[b.scalar(ctx,zero),total]),4096,true);
        if (positive.exhausted || positive.output != b.scalar(ctx,a.boolean(true))) return Report.init;
        result.reduction.output = b.distribution(ctx,BoundOp.distributionDirac,[b.scalar(ctx,point)]);
        auto display = collected(a,result);
        if (!display.literal.length) return Report.init;
        // These fields describe the original evidence, which is only known
        // to be strictly positive and need not be a rational.
        display.mass = display.successMass = null;
        auto report = Report(display,"Normalized",witness);
        auto castPoint = "((" ~ candidate.toString ~ " : " ~ (candidate.integral ? "ℤ" : "ℚ") ~ ") : ℝ)";
        report.support = new PointSupport(off,positive,null,castPoint,"(" ~ candidate.toString ~ ")");
        if (!normalize) {
            auto mass = b.normalize(total,4096,true);
            if (mass.exhausted || b.node(mass.output).op != BoundOp.scalar) return Report.init;
            import qsym.text : Syntax;
            Syntax syntax;
            auto term = a.at(b.node(mass.output).data);
            // A scalar containing free parameters needs the caller's name
            // environment. Keep it in the original observation for now.
            import qsym.ir : Op;
            foreach (id; a.viewPostorder(term))
                if (a.view(a.at(id)).op == Op.variable) return Report.init;
            auto factor = term == one ? "" : "(" ~ syntax.format(a,term) ~ ")·";
            report.law.display = factor ~ display.display;
            report.law.atoms = [report.law.display];
            report.law.factors = [factor];
            report.law.mean = null;
            report.probedTree = b.distribution(ctx,BoundOp.distributionScale,[mass.output,result.reduction.output]);
            report.relation = "TotalEq";
            report.support.evidence = new BindingResult;
            *report.support.evidence = mass;
        }
        return report;
    }
    return Report.init;
}

/// That a real literal evaluates to a number, in the form that is shown.
package string literalValue(Arena a, FunctionResult result, Term t, string shown) {
    import qsym.statisticsproof : StatisticsProofs;
    return StatisticsProofs(a,result).scalarAs(t,shown);
}

/// Check which point each terminal row can return. The tests-only
/// witness allows intermediate binds if the caller can establish that
/// the entire mass is finite. The stronger witness needs no such premise.
package string rowSupport(FunctionResult result, uint root, bool testsOnly,
                          scope string delegate(uint,uint) atom, Arena arena = null) {
    auto b = result.bindings;
    uint budget = 256;
    string witness(uint id, uint depth) {
        if (!budget) return null;
        --budget;
        auto n = b.node(b.at(id));
        switch (n.op) {
            case BoundOp.distributionDirac:
                return atom(n.a,depth);
            case BoundOp.distributionZero: return ".reject";
            case BoundOp.conditional:
            case BoundOp.distributionAdd:
                auto branch = n.op == BoundOp.conditional;
                auto left = witness(branch ? n.b : n.a,depth), right = witness(branch ? n.c : n.b,depth);
                return left.length && right.length ?
                    (branch ? "(.branch _ " : "(.add ") ~ left ~ " " ~ right ~ ")" : null;
            case BoundOp.distributionScale:
                if (arena !is null && testsOnly && b.node(b.at(n.b)).op == BoundOp.distributionDirac) {
                    import qsym.ir : Number;
                    Number q;
                    auto w = b.node(b.at(n.a));
                    if (w.op == BoundOp.scalar && b.literalNumber(arena.at(w.data),q) && q.re.zero) {
                        auto zero = literalValue(arena,result,arena.at(w.data),"0");
                        if (zero.length) return "(.zeroPoint " ~ zero ~ " _)";
                    }
                }
                auto row = witness(n.b,depth);
                return row.length ? "(.scale _ " ~ row ~ ")" : null;
            case BoundOp.distributionIntegral:
            case BoundOp.distributionSum:
            case BoundOp.distributionRange: {
                // Only the terminal observer can use a support argument.
                // The original kernel and its mass calculation stay intact.
                bool bounded = n.op == BoundOp.distributionRange;
                auto fn = b.at(bounded ? n.b : n.a), k = b.node(fn);
                if (!testsOnly || k.op != BoundOp.lambda) return null;
                auto inside = witness(k.a,depth+1);
                if (!inside.length) return null;
                import qsym.ir : Sort;
                auto rule = bounded ? ".bounded _" :
                    n.op == BoundOp.distributionIntegral ? ".reals" :
                    b.typePool.view(b.type(fn)).fields[0] == b.scalarType(Sort.natural) ?
                    ".naturals" : ".integers";
                return "(" ~ rule ~ " _ (fun _ => " ~ inside ~ "))";
            }
            case BoundOp.distributionBind:
                auto f = b.node(b.at(n.b));
                if (!testsOnly || f.op != BoundOp.lambda) return null;
                auto body = witness(f.a,depth+1);
                import qsym.ir : Sort;
                auto onReals = b.type(b.at(id)) == b.typePool.distribution(b.scalarType(Sort.real_));
                auto bind = onReals ? ".realRows" : ".bindRows";
                return body.length ? "(" ~ bind ~ " _ _ (fun _ => " ~ body ~ "))" : null;
            default: return null;
        }
    }
    return witness(root,0);
}

/// A common return point after any number of draws and rejections.
/// Only the final mass needs to be finite. In particular a row need
/// not be normalized, and its guard can depend on every earlier draw.
private Report supportedRows(Arena a, FunctionResult result, bool normalize) {
    import qsym.ir : Sort, Number, Rational;
    import qsym.collected : outcomeType;
    import qsym.factorreport : positive;
    import qsym.text : Syntax;
    auto b = result.bindings, law = result.reduction.output;
    if (outcomeType(result,false) != b.scalarType(Sort.real_) ||
        b.node(law).op != BoundOp.distributionBind || hasNegativeScale(a,result)) return Report.init;
    Rational value;
    bool found;
    auto support = rowSupport(result,law.id,true,(id,depth) {
        auto scalar = b.node(b.at(id));
        Number x;
        if (scalar.op != BoundOp.scalar || !b.literalNumber(a.at(scalar.data),x) ||
            x.re.words > 64 || found && value != x.re) return null;
        found = true;
        value = x.re;
        auto known = literalValue(a,result,a.at(scalar.data),"(" ~ x.re.toString ~ ")");
        return known.length ? "(.point " ~ known ~ ")" : null;
    });
    if (!found || !support.length) return Report.init;
    auto mass = b.normalize(b.distribution(b.empty(),BoundOp.distributionMass,[law]),4096,true);
    if (mass.exhausted) return Report.init;
    auto w = b.node(mass.output);
    if (w.op != BoundOp.scalar) return Report.init;
    uint size = 256;
    auto literal = positive(a,b,w.data,size);
    if (!literal.length) return Report.init;
    auto point = value.toString;
    Syntax syntax;
    auto coeff = syntax.format(a,a.at(w.data));
    auto factor = normalize || coeff == "1" ? "" : "(" ~ coeff ~ ")·";
    auto atom = "δ(" ~ point ~ ")";
    auto shown = "δᵐ (" ~ point ~ ")";
    auto display = Collected(factor ~ atom,"ℝ",
        "some (" ~ (normalize ? "" : "(" ~ literal ~ ") •ᵐ ") ~ shown ~ ")",
        literal,null,null,"0",literal);
    display.values = ["(" ~ point ~ ")"];
    display.factors = [factor];
    display.atoms = [display.display];
    import qsym.statisticsproof : Reading, StatisticsProofs;
    auto evidence = StatisticsProofs(a,result).massAs(Reading("@probe@",mass.output),literal);
    if (!evidence.length) return Report.init;
    auto report = Report(display,normalize ? "Normalized" : "TotalEq");
    report.terms = new ObservedTerms("(Distribution.TestsAt." ~ (normalize ? "normalized " : "raw ") ~ "(" ~ point ~ ") (" ~ literal ~ ") " ~
        (normalize ? Closed.positive(literal) ~ " " : "") ~ evidence ~ " " ~ support ~ ")");
    if (!normalize) report.terms.failure = "(Distribution.Reported.wholeMass " ~ evidence ~ " " ~ Closed.nonnegative(literal) ~ ")";
    report.probe = new ObservationProbe(mass);
    auto atomLaw = b.distribution(b.empty(),BoundOp.distributionDirac,[b.scalar(b.empty(),a.real_(value))]);
    report.probedTree = b.distribution(b.empty(),BoundOp.distributionScale,[mass.output,atomLaw]);
    return report;
}

/// A common payload may depend on global parameters, contain other measures,
/// or return a tuple. Only the local binders have to disappear. Check the
/// resulting point and the mass of the entire kernel separately. In
/// particular, no source draw is assumed to have unit mass.
private Report commonRows(Arena a, ref FunctionSyntax syntax, FunctionResult result, bool normalize, bool markers) {
    import qsym.collected : outcomeType;
    import qsym.types : TypeId;
    auto b = result.bindings;
    if (outcomeType(result,markers) == TypeId.init || b.dependent || b.telescope) return Report.init;
    auto root = result.reduction.output, op = b.node(root).op;
    if (op != BoundOp.distributionBind && op != BoundOp.distributionAdd &&
        op != BoundOp.distributionScale && op != BoundOp.conditional &&
        op != BoundOp.distributionRange && op != BoundOp.distributionSum &&
        op != BoundOp.distributionIntegral) return Report.init;
    auto ctx = b.empty();
    BoundTerm point;
    auto rows = rowSupport(result,root.id,true,(id,depth) {
        auto value = b.at(id);
        if (markers) {
            auto marker = b.node(value);
            if (marker.op != BoundOp.distributionDirac) return null;
            value = b.at(marker.a);
        }
        BoundTerm[] discard;
        foreach (i; 0 .. depth) {
            if (b.depends(value,i)) return null;
            discard ~= b.bottom(ctx,b.type(b.variable(b.context(value),i)));
        }
        auto closed = depth ? b.substitute(value,ctx,discard) : value;
        if (point != BoundTerm.init && point != closed) return null;
        point = closed;
        return markers ? "(.point (congrArg Distribution.diracValue hpoint))" : "(.point hpoint)";
    },a);
    if (point == BoundTerm.init || !rows.length || hasNegativeScale(a,result)) return Report.init;
    auto row = b.distribution(ctx,BoundOp.distributionDirac,[point]);
    return pointWithMass(a,syntax,result,normalize,root,row,BoundTerm.init,rows,markers);
}

/// For a kernel returning only its input, the retained weight is the
/// mass of the row. This holds on total test functions, not as a rewrite
/// inside an arbitrary expression with partial observations.
private Report restrictedDensity(Arena a, ref FunctionSyntax syntax, FunctionResult result,
                                string axis, bool normalize = false) {
    import qsym.ir : Number, Rational, Sort;
    auto b = result.bindings;
    import qsym.collected : outcomeType;
    if (!axis.length || !b.integrateContinuous() || outcomeType(result,false) != b.scalarType(Sort.real_) ||
        hasNegativeScale(a,result)) return Report.init;
    auto bind = b.node(result.reduction.output);
    if (bind.op != BoundOp.distributionBind) return Report.init;
    auto source = b.node(b.at(bind.a)), kernel = b.node(b.at(bind.b));
    if (kernel.op != BoundOp.lambda || source.op != BoundOp.distributionWeight ||
        b.node(b.at(source.b)).op != BoundOp.distributionLebesgue ||
        b.node(b.at(source.a)).op != BoundOp.lambda) return Report.init;
    bool testsOnly = normalize;
    string point(uint id, uint depth) {
        auto v = b.node(b.at(id));
        if (v.op != BoundOp.variable || v.data != depth) return null;
        return testsOnly ? "(.point rfl)" : "(.self _)";
    }
    auto witness = rowSupport(result,kernel.a,testsOnly,&point);
    if (!witness.length && !testsOnly) {
        testsOnly = true;
        witness = rowSupport(result,kernel.a,testsOnly,&point);
    }
    if (!witness.length) return Report.init;
    BindingResult mass;
    string evidence;
    Number literal;
    uint symbolic = uint.max;
    if (testsOnly) {
        auto total = b.distribution(b.empty(),BoundOp.distributionMass,[result.reduction.output]);
        mass = b.normalize(total,4096,true);
        auto value = b.node(mass.output);
        if (mass.exhausted || value.op != BoundOp.scalar) return Report.init;
        if (b.literalNumber(a.at(value.data),literal)) {
            if (literal.words > 256 || literal.re < Rational(0) || normalize && literal.re.zero)
                return Report.init;
            evidence = literal.re.toString;
        } else {
            import qsym.factorreport : positive;
            uint budget = 64;
            evidence = positive(a,b,value.data,budget);
            if (!evidence.length) return Report.init;
            symbolic = value.data;
        }
    }
    auto body = b.at(kernel.a), inner = b.context(body);
    auto retained = b.distribution(inner,BoundOp.distributionMass,[body]);
    BoundTerm weighted;
    if (normalize) {
        // Put the inverse evidence under the integral before simplifying.
        // An independent likelihood can cancel against the normalizer.
        auto mul = a.mul(a.real_(1),a.real_(1),true);
        auto input = b.at(b.node(b.at(source.a)).a);
        auto numerator = b.primitive(mul,[input,retained]);
        // The positive-factor proof justifies the reciprocal. Keep the
        // nonzero mask in the expression while reducing the weighted row.
        auto factor = b.scalar(inner,symbolic == uint.max ?
            a.real_(Rational(1)/literal.re) : a.mask(a.nonzero(a.at(symbolic)),a.inv(a.at(symbolic))));
        auto f = b.lambda(b.primitive(mul,[numerator,factor]));
        weighted = b.distribution(b.empty(),BoundOp.distributionWeight,[f,b.at(source.b)]);
    } else {
        weighted = b.distribution(b.empty(),BoundOp.distributionWeight,[b.lambda(retained),b.at(bind.a)]);
    }
    auto trace = b.normalize(weighted,4096,true);
    auto weight = b.node(trace.output);
    if (trace.exhausted || weight.op != BoundOp.distributionWeight ||
        b.node(b.at(weight.b)).op != BoundOp.distributionLebesgue) return Report.init;
    result.reduction = trace;
    result.outputAxis = axis;
    auto shown = syntax.format(a,result);
    if (!shown.length) return Report.init;
    Report report;
    report.law.display = shown;
    report.law.leanType = "ℝ";
    report.tactic = witness;
    report.restriction = new RetainedDensity;
    report.restriction.weighted = trace;
    if (testsOnly) {
        report.restriction.mass = mass;
        report.restriction.symbolicMass = symbolic != uint.max;
        report.law.mass = evidence;
    }
    return report;
}


/// Collect only at a terminal observation. Finite sums of weighted
/// densities and atoms need no common dominating measure. Preserve each
/// density as an independent integral, even if its coefficient is zero.
/// Two opposite components may both diverge on a given test.
private Report mixtureReport(Arena a, ref FunctionSyntax syntax, FunctionResult result,
                             bool markers, string axis, Statistics* stats, bool normalize) {
    import qsym.collected : outcomeType;
    import qsym.ir : Number, Rational, Sort;
    import qsym.uniformreport : Interval, interval;
    auto b = result.bindings;
    if (!axis.length || !b.integrateContinuous() || outcomeType(result,markers) != b.scalarType(Sort.real_) ||
        stats is null || normalize && stats.evidence.zero || hasNegativeScale(a,result)) return Report.init;
    auto ctx = b.empty();
    auto start = normalize ? stats.evidence.inverse : Rational(1);
    string shown;
    uint budget = 256;
    bool continuous, split;
    // The factor that a component gets is a literal of the language again.
    enum spread = "Distribution.Reported.Spread.", outcomes = "Distribution.Reported.Outcomes.";
    string leaf(Rational factor, string same) {
        return factor.one ? "(" ~ spread ~ "one " ~ same ~ ")" : "(" ~ spread ~ "leaf " ~
            literalValue(a,result,a.real_(factor),"(" ~ factor.toString ~ ")") ~ " " ~ same ~ ")";
    }
    bool visit(uint id, Rational factor, out BoundTerm outLaw, out string proof) {
        if (!budget || factor.words > 64) return false;
        --budget;
        auto n = b.node(b.at(id));
        if (n.op == BoundOp.distributionScale) {
            auto w = b.node(b.at(n.a));
            Number q;
            if (w.op != BoundOp.scalar || !b.literalNumber(a.at(w.data),q) ||
                !q.im.zero || q.words > 64 || q.re < Rational(0)) return false;
            if (!visit(n.b,factor*q.re,outLaw,proof)) return false;
            proof = "(" ~ spread ~ "scale " ~ literalValue(a,result,a.at(w.data),"(" ~ q.re.toString ~ ")") ~ " " ~
                Closed.equal("(" ~ factor.toString ~ ") * (" ~ q.re.toString ~ ")","(" ~ (factor*q.re).toString ~ ")") ~ " " ~ proof ~ ")";
            return true;
        }
        if (n.op == BoundOp.distributionAdd) {
            split = true;
            BoundTerm l,r;
            string left, right;
            if (!visit(n.a,factor,l,left) || !visit(n.b,factor,r,right)) return false;
            proof = "(" ~ spread ~ (l == BoundTerm.init ? "right " : r == BoundTerm.init ? "left " : "add ") ~ left ~ " " ~ right ~ ")";
            outLaw = l == BoundTerm.init ? r : r == BoundTerm.init ? l :
                b.distribution(ctx,BoundOp.distributionAdd,[l,r]);
            return true;
        }
        if (n.op == BoundOp.distributionZero) {
            proof = "(" ~ spread ~ "null " ~ (markers ? outcomes ~ "none_" : "(" ~ outcomes ~ "same _)") ~ ")";
            return true;
        }
        auto same = "(" ~ outcomes ~ "same _)";
        if (markers) {
            if (n.op == BoundOp.distributionDirac) {
                id = n.a;
                n = b.node(b.at(id));
                if (n.op == BoundOp.distributionZero) {
                    proof = "(" ~ spread ~ "null " ~ outcomes ~ "failure)";
                    return true;
                }
                if (n.op != BoundOp.distributionDirac) return false;
                same = "(" ~ outcomes ~ "point _)";
            } else {
                id = successSource(a,result,id);
                if (id == uint.max) return false;
                n = b.node(b.at(id));
                same = "(" ~ outcomes ~ "drawn _)";
            }
        }
        outLaw = b.at(id);
        proof = leaf(factor,same);
        if (!factor.one)
            outLaw = b.distribution(ctx,BoundOp.distributionScale,[b.scalar(ctx,a.real_(factor)),outLaw]);
        string item;
        if (n.op == BoundOp.distributionDirac) {
            auto value = b.node(b.at(n.a));
            Number q;
            if (value.op != BoundOp.scalar || !b.literalNumber(a.at(value.data),q) ||
                !q.im.zero || q.words > 64) return false;
            item = "δ(" ~ q.re.toString ~ ")[" ~ axis ~ "]";
        } else if (n.op == BoundOp.distributionWeight &&
                   b.node(b.at(n.b)).op == BoundOp.distributionLebesgue) {
            continuous = true;
            Interval box;
            if (interval(a,b,id,box)) {
                factor = factor/box.width;
                item = "[" ~ box.lo.toString ~ "≤" ~ axis ~ "∧" ~ axis ~ "≤" ~ box.hi.toString ~ "]·λ[" ~ axis ~ "]";
            } else {
                auto view = result;
                view.reduction.output = b.at(id);
                view.outputAxis = axis;
                item = syntax.format(a,view);
            }
        } else return false;
        if (shown.length) shown ~= "+";
        if (!factor.one) shown ~= factor.toString ~ "·";
        shown ~= item;
        return true;
    }
    BoundTerm law;
    string proof;
    if (!visit(result.reduction.output.id,start,law,proof) || !continuous || !split || law == BoundTerm.init)
        return Report.init;
    auto output = Report(Collected(shown,"ℝ",null,stats.evidence.toString,null,null,"0",stats.surviving.toString),
                         "Mixture",proof,null,true);
    output.density = law;
    output.readings = stats;
    return output;
}

package struct NullCut { string side; uint id; }

// Only terminal tests can discard a zero-weight point. Check the
// complete finite summand, including the domain of every atom.
package BoundTerm stripNullSummands(Arena a, FunctionResult result, bool markers, out NullCut[] cuts) @safe {
    auto b = result.bindings;
    auto live = result.reduction.output;
    bool empty(uint id) {
        import qsym.collected : literalAtoms;
        import qsym.finite : WeightedAtom;
        import qsym.ir : Rational;
        auto part = result;
        part.reduction.output = b.at(id);
        WeightedAtom[] atoms;
        Rational mass, failure;
        return literalAtoms(a,part,markers,atoms,mass,failure) && mass.zero;
    }
    while (b.node(live).op == BoundOp.distributionAdd && cuts.length < 16) {
        auto n = b.node(live);
        if (empty(n.b)) { live = b.at(n.a); cuts ~= NullCut("right",n.b); }
        else if (empty(n.a)) { live = b.at(n.b); cuts ~= NullCut("left",n.a); }
        else break;
    }
    return live;
}

// Restore the erased branches on total tests, checking the value and the
// mass of each summand before applying either side of add_null.
package string restoreNullSummands(Arena a, FunctionResult result, bool markers,
                                   NullCut[] cuts, string proof) @safe {
    auto b = result.bindings;
    foreach_reverse (cut; cuts) {
        import qsym.finiteproof : vanishes;
        auto part = result;
        part.reduction.output = b.at(cut.id);
        auto empty = vanishes(a,part,Collected(null,"ℝ"),markers);
        if (!empty.length) return null;
        proof = "(Distribution.add_null_" ~ cut.side ~ " " ~
            (cut.side == "left" ? empty ~ " " ~ proof : proof ~ " " ~ empty) ~ ")";
    }
    return proof;
}

// Prove integrability before changing coordinates. The source need
// not belong to a particular distribution family. Its mass and first
// moment are ordinary scalar queries in the original coordinate.
private Report unitImage(Arena a, ref FunctionSyntax syntax, FunctionResult result,
                         string axis, bool mean) {
    import qsym.ir : Rational, Sort;
    import qsym.openvalue : OpenEvaluation, OpenValue;
    import qsym.realterm : RealTerms, rationalForm;
    import qsym.statistics : statistics;
    import qsym.scoreprobe : AffineReturn;
    auto b = result.bindings;
    if (!axis.length || b is null || !b.integrateContinuous() || result.exhausted ||
        outcomeType(result,true) != b.scalarType(Sort.real_)) return Report.init;
    NullCut[] outer;
    auto live = b.node(stripNullSummands(a,result,true,outer));
    if (live.op != BoundOp.distributionBind) return Report.init;
    auto source = b.at(live.a), kernel = b.node(b.at(live.b));
    auto law = b.typePool.distribution(b.scalarType(Sort.real_));
    if (b.type(source) != law || kernel.op != BoundOp.lambda) return Report.init;
    auto tag = b.node(b.at(kernel.a));
    if (tag.op != BoundOp.distributionDirac) return Report.init;
    auto atom = b.node(b.at(tag.a));
    if (atom.op != BoundOp.distributionDirac) return Report.init;
    Rational c, d;
    auto e = OpenEvaluation(a,b,new RealTerms,["x"]);
    auto y = e.term(atom.a);
    if (!y.plain || y.kind != OpenValue.Kind.real_ || !y.form.poly.affine(0,c,d) ||
        c.zero || (c.one && d.zero)) return Report.init;
    auto form = e.reals.added(e.reals.multiplied(rationalForm(c),e.variables[0].form),rationalForm(d));
    if (form.poly.key != y.form.poly.key || hasNegativeScale(a,result)) return Report.init;
    auto prior = result;
    prior.reduction.output = source;
    auto r = statistics(a,prior,false,mean);
    if (r is null || !r.evidence.one || r.symbolic) return Report.init;
    // Only total tests may ignore a null summand. Check the success
    // projection and its null terms independently of the marked law.
    auto ctx = b.empty(), success = b.push(ctx,law);
    auto bare = b.normalize(b.distribution(ctx,BoundOp.distributionBind,
        [source,b.lambda(b.at(tag.a))]),4096,true);
    auto project = b.normalize(b.distribution(ctx,BoundOp.distributionBind,
        [result.reduction.output,b.lambda(b.variable(success,0))]),4096,true);
    if (bare.exhausted || project.exhausted) return Report.init;
    auto view = result;
    view.reduction = project;
    view.outputAxis = axis;
    NullCut[] inner;
    auto density = stripNullSummands(a,view,false,inner);
    if (density != bare.output || b.node(density).op != BoundOp.distributionWeight ||
        b.node(b.at(b.node(density).b)).op != BoundOp.distributionLebesgue) return Report.init;
    auto hd = restoreNullSummands(a,result,true,outer,"(fun _ => rfl)");
    auto he = restoreNullSummands(a,view,false,inner,"(fun _ => rfl)");
    view.reduction = bare;
    auto shown = syntax.format(a,view);
    if (!hd.length || !he.length || !shown.length) return Report.init;
    auto avg = c*r.moment+d;
    auto report = Report(Collected(shown,"ℝ",null,"1","id",mean ? avg.toString : null,"0","1"),
                         "UnitImage",null,null,true);
    report.readings = r;
    report.probe = new ObservationProbe(bare,project);
    report.density = density;
    auto slope = "(" ~ c.toString ~ ")", shift = "(" ~ d.toString ~ ")";
    // Elaborate the arithmetic first. In particular a rational literal
    // needs its numeric proof before unifying the map with a lambda.
    auto affine = "(fun x => Known.of (Known.shown " ~ e.reals.list ~ " " ~ y.form.term ~ " " ~ form.term ~
        " " ~ y.proof ~ " rfl) rfl)";
    auto average = mean ? Closed.equal(slope ~ "*(" ~ r.moment.toString ~ ")+" ~ shift,avg.toString) : null;
    report.probe.image = new AffineReturn(source,b.lambda(b.at(atom.a)),slope,shift,affine,hd,he,average);
    return report;
}

// A unit density may be returned directly or mapped into success
// markers. Arithmetic at a boundary sometimes leaves a finite summand
// of mass zero. Check the entire summand before discarding it.
private Report directDensity(Arena a, ref FunctionSyntax syntax, FunctionResult result,
                             bool markers, string axis) {
    import qsym.collected : outcomeType;
    import qsym.ir : Sort;
    auto b = result.bindings;
    if (!axis.length || !b.integrateContinuous() || outcomeType(result,markers) != b.scalarType(Sort.real_) ||
        hasNegativeScale(a,result)) return Report.init;
    NullCut[] cuts;
    auto live = stripNullSummands(a,result,markers,cuts);
    auto id = markers ? successSource(a,result,live.id) : live.id;
    if (id == uint.max || markers && b.node(live).op != BoundOp.distributionBind) return Report.init;
    auto weight = b.node(b.at(id));
    if (weight.op != BoundOp.distributionWeight || b.node(b.at(weight.b)).op != BoundOp.distributionLebesgue)
        return Report.init;
    result.reduction.output = b.at(id);
    result.outputAxis = axis;
    auto shown = syntax.format(a,result);
    if (!shown.length) return Report.init;
    auto proof = restoreNullSummands(a,result,markers,cuts,"(fun _ => rfl)");
    if (!proof.length) return Report.init;
    auto report = Report(Collected(shown,"ℝ",null,"1",null,null,"0","1"),"UnitDensity",proof,null,true);
    report.density = result.reduction.output;
    return report;
}

private Report exactPoint(Arena a, ref FunctionSyntax syntax, FunctionResult result, bool normalize,
                          bool markers = false, bool nestedMarkers = false) {
    import qsym.collected : outcomeType, PointDisplay;
    import qsym.functional : unaryCall;
    import qsym.statistics : statistics;
    import qsym.types : TypeId;
    auto ty = outcomeType(result,markers);
    if (ty == TypeId.init) return Report.init;
    auto b = result.bindings, n = b.node(result.reduction.output);
    if (n.op != BoundOp.distributionDirac) return Report.init;
    auto point = n.a;
    if (markers) {
        auto marker = b.node(b.at(point));
        if (marker.op != BoundOp.distributionDirac) return Report.init;
        point = marker.a;
    }
    auto payload = b.at(point);
    import qsym.types : TypeKind;
    if (markers && b.typePool.view(ty).kind == TypeKind.distribution) {
        if (!nestedMarkers) return Report.init;
        point = successSource(a,result,point);
        if (point == uint.max) return Report.init;
    }
    auto stats = statistics(a,result,markers,false);
    if (stats is null || !stats.evidence.one || !stats.surviving.one) return Report.init;
    auto view = result;
    view.reduction.output = b.at(point);
    view.outputAxis = null;
    auto value = syntax.format(a,view);
    auto measure = unaryCall("δ",value);
    auto law = Collected(measure,null,null,"1",null,null,"0","1");
    law.atoms = [measure];
    law.factors = [""];
    law.values = ["(" ~ value ~ ")"];
    law.coordinates = [PointDisplay("",point)];
    auto report = Report(law,normalize ? "Normalized" : "TotalEq");
    report.readings = stats;
    if (payload != view.reduction.output) report.taggedPayload = payload;
    return report;
}

// The function is a point in the outer measure. At every argument its
// result is an optional law. Collecting a constant finite body preserves
// that law's original mass and never treats an inner failure as an outer one.
private Report closureReport(Arena a, FunctionResult result, bool markers, bool normalize) {
    import qsym.collected : outcomeType;
    import qsym.types : TypeId, TypeKind;
    auto ty = outcomeType(result,markers);
    if (ty == TypeId.init) return Report.init;
    auto b = result.bindings, pool = b.typePool, arrow = pool.view(ty);
    if (arrow.kind != TypeKind.function_ || pool.view(arrow.fields[1]).kind != TypeKind.distribution)
        return Report.init;
    auto point = b.node(result.reduction.output);
    if (point.op != BoundOp.distributionDirac) return Report.init;
    if (markers) {
        point = b.node(b.at(point.a));
        if (point.op != BoundOp.distributionDirac) return Report.init;
    }
    auto fn = b.node(b.at(point.a));
    if (fn.op != BoundOp.lambda || b.depends(b.at(fn.a),0)) return Report.init;
    auto body = result, dom = arrow.fields[0];
    body.reduction.output = b.substitute(b.at(fn.a),b.empty(),[b.bottom(b.empty(),dom)]);
    // The ordinary collectors check every point, including zero-weight
    // occurrences. A partial constant body must stay a partial function.
    auto law = collected(a,body,false);
    auto element = pool.view(arrow.fields[1]).fields[0];
    if (!law.literal.length && pool.view(element).kind == TypeKind.unit)
        law = productCollected(a,body,false,false);
    import qsym.nested : NestedObservation;
    auto observed = NestedObservation(law,"id");
    observed.leaf = law.leanType;
    if (!law.literal.length) observed = observeNested(a,body,false,false,false);
    law = observed.law;
    auto key = observed.key;
    if (!law.literal.length) return Report.init;

    // Keep the existing binder hints for an already compact presentation.
    // The preceding collectors bound expansion of this finite tree.
    size_t size(uint id) {
        auto n = b.node(b.at(id));
        if (n.op == BoundOp.distributionAdd) return 1 + size(n.a) + size(n.b);
        if (n.op == BoundOp.distributionScale) return 1 + size(n.b);
        return 1;
    }
    auto compact = law.atoms.length ? 2*law.atoms.length - 1 : 1;
    foreach (factor; law.factors) if (factor.length) ++compact;
    if (size(body.reduction.output.id) <= compact) return Report.init;

    FunctionSyntax syntax;
    syntax.pool = pool;
    string image = law.display;
    if (compact != 1 || image == "0")
        image = "Λ(x1:" ~ syntax.typeName(element) ~ "). " ~ Report(law).measure("x1");
    auto fnText = "λ(x:" ~ syntax.typeName(dom) ~ "). " ~ image;
    auto shown = "δ(" ~ fnText ~ ")";
    auto carrier = "(Binding.Ty.denote " ~ b.leanType(dom) ~ " → Option (Distribution.D " ~ law.leanType ~ "))";
    auto literal = "some (δᵐ (fun _ => " ~ law.literal ~ "))";
    auto outer = Collected(shown,carrier,literal,"1",null,null,"0","1");
    outer.atoms = [shown];
    outer.values = ["(" ~ fnText ~ ")"];
    outer.factors = [""];
    key = "(Distribution.kernelView " ~ key ~ ")";
    if (markers) key = "(Distribution.lawView " ~ key ~ ")";
    auto report = Report(outer,(normalize ? "ViewNormalized " : "ViewEq ") ~ key);
    import qsym.finiteproof : closureTerms;
    report.terms = closureTerms(a,result,body.reduction.output,observed,outer,markers,normalize);
    return report;
}

/// The names of the parameters of a program.
private const(Parameter)[] variables(FunctionSyntax* syntax) { return syntax is null ? null : syntax.scalar.variables; }
// One that holds for all parameters.
private Report whole(Report r) { return r.limits.length ? Report.init : r; }
/// For some of the parameters, if nothing is found for all of them.
Report limitedReport(Arena a, FunctionResult result, bool markers, bool normalize, bool mean, ref FunctionSyntax syntax) {
    import qsym.choicereport : choiceReport;
    import qsym.densityreport : densityReport;
    if (!syntax.scalar.variables.length || result.bindings is null || result.exhausted) return Report.init;
    import qsym.roundreport : roundReport;
    auto rounds = roundReport(a,result,markers,normalize,&syntax,mean);
    if (rounds.available) return rounds;
    auto choices = choiceReport(a,result,markers,normalize,syntax.scalar.variables,mean);
    return choices.available ? choices : densityReport(a,result,markers,normalize,syntax.scalar.variables,mean);
}

private Report markedDensity(Arena a, FunctionResult result, bool normalize = true, string axis = "@axis@", const(Parameter)[] parameters = null) {
    if (normalize) {
        import qsym.gaussianpolar : gaussianPolar;
        auto polar = gaussianPolar(a,result,axis);
        if (polar.available) return polar;
    }
    import qsym.exponentialvariance : exponentialVariance;
    auto mixture = exponentialVariance(a,result,axis,normalize);
    if (mixture.available) return mixture;
    import qsym.gammavariance : gammaVariance;
    auto gamma = gammaVariance(a,result,axis,normalize);
    if (gamma.available) return gamma;
    import qsym.sweepreport : sweepReport;
    auto sweep = sweepReport(a,result,true,normalize);
    if (sweep.available) return sweep;
    if (normalize) {
        import qsym.partitionreport : partitionReport;
        auto marked = partitionReport(a,result,true);
        if (marked.available) return marked;
    }
    import qsym.normalreport : normalReport;
    auto normal = normalReport(a,result,true,normalize,axis);
    if (normal.available) return normal;
    import qsym.radialprojection : radialProjection;
    auto projected = radialProjection(a,result,normalize);
    if (projected.available) return projected;
    import qsym.splinereport : splineReport;
    auto checked = splineReport(a,result,true);
    if (checked.terms !is null) {
        auto report = Report(checked.law,"MarkedBoundedEq",null,null,true);
        report.terms = checked.terms;
        if (!normalize) report.terms.mean = null; // the moments give the raw integral
        return report;
    }
    auto beside = sweepReport(a,result,true,normalize,true);
    if (beside.available) return beside;
    import qsym.cylinder : cylinderReport;
    auto cells = cylinderReport(a,result,true,normalize);
    if (cells.available) return cells;
    import qsym.densityreport : densityReport;
    auto density = whole(densityReport(a,result,true,normalize,parameters));
    if (density.available) return density;
    import qsym.cylinderrow : cylinderRows;
    return cylinderRows(a,result,true,normalize,axis);
}

/// Return a law as one point, observing its contents on bounded measurable
/// tests. Preserve *all* inner weights. An enclosing normalization acts
/// only on the outer computation, never on a component of the result.
private Report nestedDensity(Arena a, FunctionResult result, bool normalize) {
    import qsym.collected : outcomeType;
    import qsym.ir : Number, Rational, Sort;
    import std.string : replace;
    auto b = result.bindings;
    auto point = b.node(result.reduction.output);
    if (point.op != BoundOp.distributionDirac) return Report.init;
    auto marker = b.node(b.at(point.a));
    if (marker.op != BoundOp.distributionDirac) return Report.init;
    result.reduction.output = b.at(marker.a);
    if (outcomeType(result,true) != b.scalarType(Sort.real_)) return Report.init;

    uint budget = 128, leaves;
    string shown;
    // The proof for a part is a tactic. It is also a term where the reports
    // on all leaves have terms.
    static struct Terms { string value, evaluation, law; }
    string definitions;
    bool visit(uint id, Rational weight, out string literal, out string proof, out Terms terms) {
        import qsym.evaluation : Evaluation;
        import qsym.realterm : RealTerms;
        import std.conv : text;
        auto closed = Evaluation(a,b,new RealTerms);
        if (!budget || weight.words > 64) return false;
        --budget;
        auto n = b.node(b.at(id));
        if (n.op == BoundOp.distributionAdd) {
            string left,right,p,q;
            Terms s,t;
            if (!visit(n.a,weight,left,p,s) || !visit(n.b,weight,right,q,t)) return false;
            if (s.law.length && t.law.length) terms = Terms("(Distribution.addValue " ~ s.value ~ " " ~ t.value ~ ")",
                "(congrArg₂ Distribution.addValue " ~ s.evaluation ~ " " ~ t.evaluation ~ ")","(Distribution.MarkedBoundedEq.add " ~ s.law ~ " " ~ t.law ~ ")");
            literal = "Distribution.addValue (" ~ left ~ ") (" ~ right ~ ")";
            proof = "apply Distribution.MarkedBoundedEq.add\n  · " ~ p.replace("\n","\n  ") ~
                    "\n  · " ~ q.replace("\n","\n  ");
            return true;
        }
        if (n.op == BoundOp.distributionScale) {
            auto w = b.node(b.at(n.a));
            Number q;
            if (w.op != BoundOp.scalar || !b.literalNumber(a.at(w.data),q) ||
                !q.im.zero || q.words > 64 || q.re < Rational(0)) return false;
            string inner,step;
            Terms t;
            if (!visit(n.b,weight*q.re,inner,step,t)) return false;
            auto factor = closed.scalar(a.at(w.data));
            if (t.law.length) terms = Terms("(Distribution.scaleValue (some (" ~ q.re.toString ~ ")) " ~ t.value ~ ")",
                "(congrArg₂ Distribution.scaleValue " ~ factor.proof ~ " " ~ t.evaluation ~ ")","(Distribution.MarkedBoundedEq.scale rfl " ~ t.law ~ ")");
            literal = "Distribution.scaleValue (some (" ~ q.re.toString ~ ")) (" ~ inner ~ ")";
            proof = "apply Distribution.MarkedBoundedEq.scale\n  · qsym_collect_casts\n    norm_num\n  " ~ step;
            return true;
        }
        string item;
        if (n.op == BoundOp.distributionDirac) {
            auto tag = b.node(b.at(n.a));
            if (tag.op != BoundOp.distributionDirac) return false;
            auto v = b.node(b.at(tag.a));
            Number q;
            if (v.op != BoundOp.scalar || !b.literalNumber(a.at(v.data),q) ||
                !q.im.zero || q.words > 64) return false;
            item = "δ(" ~ q.re.toString ~ ")[x]";
            literal = "some (δᵐ (" ~ q.re.toString ~ "))";
            proof = "qsym_marked_point";
            terms = Terms("(some (.dirac (.dirac (" ~ q.re.toString ~ "))))","(Known.dirac (Known.dirac " ~ closed.scalar(a.at(v.data)).proof ~ "))",
                "(Distribution.MarkedBoundedEq.point rfl)");
        } else {
            auto component = result;
            component.reduction.output = b.at(id);
            auto leaf = markedDensity(a,component,false);
            // A TotalEq over the successful samples would not justify testing
            // the marked law. Require a certificate on the actual markers.
            bool all = leaf.relation == "TotalEq" && leaf.terms !is null && leaf.terms.claim.length;
            if (leaf.relation != "MarkedBoundedEq" && !all || leaf.law.error != "0" ||
                !leaf.law.literal.length || leaf.symbolicLaw) return false;
            item = leaf.measure("x");
            literal = leaf.law.literal;
            proof = leaf.tactic;
            if (leaf.terms !is null) {
                auto t = leaf.terms.renamed(text("_",leaves++));
                if (!t.value.length && !t.claim.length) return false;
                // In a nested proof the result alone need not determine
                // the continuation used under a bind. Supply the leaf
                // to the claim before elaborating its evaluation.
                import std.algorithm.searching : canFind;
                if (!t.value.length && t.claim.canFind("@answer@")) {
                    import qsym.readable : readableLeaf;
                    auto name = text("leaf",leaves-1);
                    auto declaration = readableLeaf(a,b,id,name);
                    if (declaration.length) {
                        t.definitions ~= "\n" ~ declaration;
                        t.claim = t.claim.replace("@answer@","((" ~ name ~ " γ).evalDirect ξ ρ)");
                    }
                }
                terms = t.value.length ? Terms("(" ~ t.value ~ ")","(" ~ t.evaluation ~ ")",t.law) : Terms("_","rfl",t.claimed(t.law));
                if (all) terms.law = "(Distribution.TotalEq.markedBounded " ~ terms.law ~ ")";
                definitions ~= t.definitions;
                proof = "exact " ~ (t.value.length ? t.own(leaf.relation,literal) : terms.law);
            }
        }
        if (shown.length) shown ~= "+";
        if (!weight.one) shown ~= weight.toString ~ "·";
        shown ~= item;
        return true;
    }
    string literal,proof;
    Terms terms;
    // The parts of a sum can share one density.
    import qsym.sweepreport : sweepReport;
    auto sweep = sweepReport(a,result,true,false,true);
    if (sweep.available && sweep.law.error == "0") {
        shown = sweep.measure("x");
        literal = sweep.law.literal;
        terms = Terms("(" ~ sweep.terms.value ~ ")","(" ~ sweep.terms.evaluation ~ ")",sweep.terms.law);
        definitions = sweep.terms.definitions;
    } else if (!visit(result.reduction.output.id,Rational(1),literal,proof,terms)) return Report.init;
    auto value = "(Λ(x:ℝ). " ~ shown ~ ")";
    auto law = Collected("δ" ~ value,"(Distribution.D (Distribution.D ℝ))",
        "Distribution.diracValue (Distribution.withFailure (" ~ literal ~ ") 0)","1",null,null,"0","1");
    law.atoms = [law.display];
    law.values = [value];
    law.factors = [""];
    auto relation = (normalize ? "ViewNormalized " : "ViewEq ") ~
        "(Distribution.lawView Distribution.markedView)";
    auto tactic = "rw [Binding.Expr.evalDirect_eq]\n  refine (Distribution.checkedBoundedPoint ?_ ?_ ?_)." ~
        (normalize ? "1" : "2") ~ "\n  · first | rfl | (qsym_collect_casts; rfl)\n  · rfl\n  " ~ proof;
    if (terms.law.length) {
        auto report = Report(law,relation);
        report.terms = new ObservedTerms("(Distribution.returnedLaw (k := " ~ terms.value ~ ") " ~ terms.evaluation ~ " rfl rfl\n      " ~ terms.law ~ ")." ~ (normalize ? "1" : "2"));
        report.terms.definitions = definitions;
        return report;
    }
    auto report = Report(law,relation,tactic);
    report.definitions = definitions;
    return report;
}

private Report nestedReport(Arena a, FunctionResult result, bool markers, bool normalize,
                            FunctionSyntax* syntax, bool nestedMarkers) {
    auto observed = observeNested(a,result,markers,nestedMarkers,normalize,syntax);
    auto law = observed.law;
    if (!law.literal.length) {
        if (markers && nestedMarkers && result.bindings !is null &&
            result.bindings.integrateContinuous()) {
            auto inner = nestedDensity(a,result,normalize);
            if (inner.available) return inner;
        }
        return closureReport(a,result,markers,normalize);
    }
    import qsym.finiteproof : finiteEvidence, nestedTerms;
    bool empty = normalize && law.mass == "0";
    Report report;
    if (observed.key == "id") {
        report = Report(law,normalize && !empty ? "Normalized" : "TotalEq");
        report.leanMean = law.mean.length ? observed.leanMean : null;
        if (law.mean.length) law.mean = observed.leanMean;
        report.finite = finiteEvidence(a,result,law,markers,normalize);
    } else {
        report = Report(law,empty ? "TotalEq" : (normalize ? "ViewNormalized " : "ViewEq ") ~ observed.key);
        report.terms = nestedTerms(a,result,observed,markers,nestedMarkers,normalize);
    }
    report.symbolicLaw = observed.symbolic;
    return report;
}

/// Only a checked-outcome query may treat a distribution-valued point
/// as a success or failure marker. In ordinary queries it is a value.
Report terminalReport(Arena a, FunctionResult result, bool markers = false, string axis = "@axis@",
                      FunctionSyntax* syntax = null, bool nestedMarkers = false) {
    import qsym.logcoordinates : logCoordinates;
    auto logs = logCoordinates(a,result,markers);
    if (logs.available) return logs;
    auto law = markers ? checkedCollected(a,result) : collected(a,result);
    if (!law.literal.length) law = productCollected(a,result,markers);
    if (law.literal.length) return finiteReport(a,result,law,markers,true);
    if (result.bindings is null || !result.bindings.integrateDiscrete()) return Report.init;
    if (markers && syntax !is null && syntax.scalar.variables.length) {
        // A number that the program only compares.
        import qsym.choicereport : choiceReport;
        auto point = whole(choiceReport(a,result,markers,true,variables(syntax)));
        if (point.available) return point;
    }
    if (syntax !is null) {
        import qsym.roundreport : roundReport;
        auto rounds = whole(roundReport(a,result,markers,true,syntax));
        if (rounds.available) return rounds;
    }
    import qsym.seriesreport : orbitReport, seriesReport;
    auto series = seriesReport(a,result,markers,true,axis,syntax);
    if (series.available) return series;
    import qsym.countingreport : countingReport;
    auto counts = countingReport(a,result,markers,true,axis);
    if (counts.available) return counts;
    auto layered = nestedReport(a,result,markers,true,syntax,nestedMarkers);
    if (layered.available) return layered;
    import qsym.quadraticdensity : quadraticDensity;
    auto quadraticLaw = quadraticDensity(a,result,markers);
    if (quadraticLaw.available) return quadraticLaw;
    auto remainder = zeroDensityReport(a,result,markers,true);
    if (remainder.law.literal.length) return remainder;
    import qsym.factorreport : factorReport;
    auto sharedLaw = factorReport(a,result,markers);
    if (sharedLaw.literal.length) {
        // Compare the original weights with the reported probabilities times
        // their common mass. The stripping pass only proposes the result.
        import qsym.finiteproof : finiteEvidence;
        auto report = Report(sharedLaw,"Normalized");
        report.finite = finiteEvidence(a,result,sharedLaw,markers,true);
        if (report.finite !is null) return report;
    }
    import qsym.relative : relativeWeights;
    auto relative = relativeWeights(a,result,markers);
    if (relative.available) return relative;
    import qsym.choicereport : choiceReport;
    auto choices = whole(choiceReport(a,result,markers,true,variables(syntax)));
    if (choices.available) return choices;
    import qsym.splinereport : splineReport;
    import qsym.partitionreport : partitionReport;
    if (markers) {
        if (result.bindings.integrateContinuous()) {
            auto marked = markedDensity(a,result,true,axis,variables(syntax));
            if (marked.available) return marked;
        }
        return probeReport(a,result,true);
    }
    auto orbit = orbitReport(a,result,true,axis);
    if (orbit.available) return orbit;
    if (!result.bindings.integrateContinuous()) return probeReport(a,result,false,true,syntax);
    import qsym.cubicimage : cubicImage;
    auto cubic = cubicImage(a,result,axis);
    if (cubic.available) return cubic;
    import qsym.sweepreport : sweepReport;
    auto sweep = sweepReport(a,result,false,true);
    if (sweep.available) return sweep;
    import qsym.normalreport : normalReport;
    auto normal = normalReport(a,result,false,true,axis);
    if (normal.available) return normal;
    import qsym.uniformreport : uniformReport;
    auto uniform = uniformReport(a,result);
    if (uniform.terms !is null) {
        auto report = Report(uniform.law,uniform.relation,null,null,true);
        report.terms = uniform.terms;
        return report;
    }
    auto partition = partitionReport(a,result);
    if (partition.available) return partition;
    import qsym.cylinderrow : cylinderRows;
    auto drawn = cylinderRows(a,result,false,true,axis);
    if (drawn.available) return drawn;
    import qsym.smoothreport : smoothReport;
    auto smoothed = smoothReport(a,result,axis);
    if (smoothed.available) return smoothed;
    import qsym.mellin : productDensity;
    auto productLaw = productDensity(a,result,syntax);
    if (productLaw.available) return productLaw;
    import qsym.gaussianwalk : countedGaussian;
    auto walk = countedGaussian(a,result,syntax);
    if (walk.available) return walk;
    import qsym.splinereport : countedSpline;
    auto iteration = countedSpline(a,result,axis,syntax);
    if (iteration.available) return iteration;
    import qsym.lazywalk : countedLazy;
    auto lazyLaw = countedLazy(a,result,axis,syntax);
    if (lazyLaw.available) return lazyLaw;
    auto spline = splineReport(a,result,false,axis);
    if (spline.terms !is null) {
        auto report = Report(spline.law,"BoundedEq",null,null,true);
        report.terms = spline.terms;
        return report;
    }
    auto beside = sweepReport(a,result,false,true,true);
    if (beside.available) return beside;
    import qsym.cylinder : cylinderReport;
    auto cells = cylinderReport(a,result,false,true);
    if (cells.available) return cells;
    import qsym.quadraticproduct : quadraticProduct;
    auto quadratic = quadraticProduct(a,result);
    if (quadratic.available) return quadratic;
    import qsym.densityreport : densityReport;
    auto density = whole(densityReport(a,result,false,true,variables(syntax),false,false,axis));
    if (density.available) return density;
    import qsym.gaussianradius : gaussianRadius;
    auto radius = gaussianRadius(a,result);
    if (radius.available) return radius;
    auto row = rowReport(a,result);
    return row.available ? row : probeReport(a,result,false,true,syntax);
}

/// A singleton vector introduces no second coordinate. Lift an existing
/// scalar density through each actual constructor in the return path.
private Report rowReport(Arena a, FunctionResult result, bool normalized = false, bool markers = false) {
    import qsym.collected : outcomeType;
    import qsym.types : TypeId, TypeKind;
    auto b = result.bindings;
    auto outcome = outcomeType(result,markers);
    if (outcome == TypeId.init || !b.integrateContinuous()) return Report.init;
    auto row = b.typePool.view(outcome);
    if (row.kind != TypeKind.vector || !row.dimension.constant || row.length != 1) return Report.init;
    NullCut[] cuts;
    auto input = result;
    if (normalized) input.reduction.output = stripNullSummands(a,input,markers,cuts);
    // A single bind can introduce several dimensions. Preserve bind
    // boundaries to replay exactly the maps that occur in the source.
    size_t[] layers;
    for (;;) {
        auto draw = b.node(input.reduction.output);
        if (draw.op != BoundOp.distributionBind) break;
        auto cont = b.node(b.at(draw.b));
        if (cont.op != BoundOp.lambda) break;
        auto point = b.node(b.at(cont.a));
        if (point.op != BoundOp.distributionDirac) break;
        if (markers && !layers.length) {
            point = b.node(b.at(point.a));
            if (point.op != BoundOp.distributionDirac) break;
        }
        auto field = b.node(b.at(point.a));
        size_t depth;
        while (field.op == BoundOp.vectorCons && b.node(b.at(field.b)).op == BoundOp.vectorNil) {
            field = b.node(b.at(field.a));
            ++depth;
        }
        if (field.op != BoundOp.variable || field.data || !depth || (!normalized && depth != 1)) break;
        input.reduction.output = b.at(draw.a);
        layers ~= depth;
    }
    if (!layers.length) return Report.init;
    auto ty = b.typePool.view(b.type(input.reduction.output));
    if (ty.kind != TypeKind.distribution || b.typePool.view(ty.fields[0]).kind != TypeKind.real_)
        return Report.init;
    auto scalar = terminalReport(a,input);
    if (!scalar.law.density.length) return Report.init;
    if (normalized) {
        if (scalar.relation != "Normalized" || !scalar.law.literal.length ||
            scalar.probe !is null || scalar.symbolicLaw || scalar.readableLaw) return Report.init;
    } else if (scalar.relation != "BoundedEq") return Report.init;
    string entry = scalar.tactic, unit = scalar.massTactic, own, mass;
    if (scalar.terms !is null) {
        own = scalar.terms.own(scalar.relation,scalar.law.literal);
        mass = scalar.terms.unit;
        if (!own.length) return Report.init;
        entry = "exact " ~ own;
        unit = mass.length ? "exact " ~ mass : null;
        if (!normalized) own = "(Distribution.ImageEq.ofReal " ~ own ~ ")";
    }
    if (!normalized && !unit.length) return Report.init;
    auto law = Collected(scalar.law.display,"ℝ",scalar.law.literal,"1",null,null,"0","1");
    string tactic;
    foreach_reverse (i, depth; layers) {
        auto map = "Distribution.ImageEq.singleton";
        auto domain = law.leanType;
        foreach (j; 0..depth) law.leanType = "(Fin 1 → " ~ law.leanType ~ ")";
        if (normalized) {
            auto rule = markers && !i ? "checked_eval" : "normalized_eval";
            tactic = "apply Distribution.ImageEq." ~ rule ~ "\n  · rfl\n  " ~ tactic;
            own = "(Distribution.ImageEq." ~ rule ~ " rfl " ~ own ~ ")";
            map = "x";
            foreach (j; 0..depth) map = "Distribution.ImageEq.singleton (" ~ map ~ ")";
            map = "(fun x : " ~ domain ~ " => " ~ map ~ ")";
        } else {
            tactic ~= "apply Distribution.ImageEq.row_eval\n  ";
            own = "(Distribution.ImageEq.row_eval " ~ own ~ ")";
            mass = "(Distribution.ImageEq.image_unit _ " ~ mass ~ ")";
        }
        law.literal = "Distribution.ImageEq.image " ~ map ~ " (" ~ law.literal ~ ")";
    }
    if (normalized) {
        foreach_reverse (cut; cuts)
            tactic = "apply Distribution.Normalized.add_null_" ~ cut.side ~ "\n  · qsym_collect\n  " ~ tactic;
        law.mass = law.successMass = scalar.law.mass;
    }
    if (scalar.terms !is null && !cuts.length) {
        auto report = Report(law,normalized ? "Normalized" : "ImageEq",null,null,true);
        report.terms = new ObservedTerms(own);
        if (!normalized) report.terms.unit = mass;
        report.terms.definitions = scalar.terms.definitions;
        return report;
    }
    auto report = normalized ? Report(law,"Normalized",tactic ~ entry,null,true) :
        Report(law,"ImageEq",tactic ~ "apply Distribution.ImageEq.ofReal\n  " ~ entry,null,true,
                  "simp only [Distribution.ImageEq.image_mass]\n  " ~ unit);
    if (scalar.terms !is null) report.definitions = scalar.terms.definitions;
    return report;
}

private bool constantRow(FunctionResult result, out BoundTerm source, out BoundTerm row,
                         BoundTerm* predicate = null) {
    auto b = result.bindings;
    if (b is null || result.scalarOnly || result.lowered || result.exhausted) return false;
    auto n = b.node(result.reduction.output);
    auto graph = n.op == BoundOp.distributionPushforwardOn && predicate !is null;
    if (n.op != BoundOp.distributionBind && !graph) return false;
    auto fn = b.node(b.at(n.b));
    if (fn.op != BoundOp.lambda || b.depends(b.at(fn.a),0)) return false;
    auto ty = b.typePool.view(b.type(b.at(n.b))).fields[0];
    row = b.substitute(b.at(fn.a),b.empty(),[b.bottom(b.empty(),ty)]);
    if (graph) {
        // The graph itself still carries the source parameter and weight.
        // Recover its mass directly, without undoing the graph reduction.
        source = result.reduction.output;
        *predicate = b.at(n.a);
        row = b.distribution(b.empty(),BoundOp.distributionDirac,[row]);
    } else source = b.at(n.a);
    return true;
}

// A constant kernel may return a value depending on the surrounding
// parameters. Recover the source mass and the point's definedness
// independently. Neither proof requires enumerating the source's support.
private Report constantValue(Arena a, ref FunctionSyntax syntax, FunctionResult result, bool normalize) {
    BoundTerm source, row, predicate;
    if (!constantRow(result,source,row,&predicate)) return Report.init;
    return pointWithMass(a,syntax,result,normalize,source,row,predicate);
}

private Report pointWithMass(Arena a, ref FunctionSyntax syntax, FunctionResult result, bool normalize,
                             BoundTerm source, BoundTerm row, BoundTerm predicate,
                             string rows = null, bool markers = false) {
    import qsym.collected : PointDisplay, outcomeType;
    import qsym.statistics : statistics;
    import qsym.types : TypeId, TypeKind;
    import qsym.ir : Number;
    auto ty = outcomeType(result,markers), b = result.bindings;
    if (ty == TypeId.init) return Report.init;
    // Follow an inner law only for the explicit pushforward view. A
    // common-row proof keeps its payload, including all scales, intact.
    bool nested = !rows.length && b.typePool.view(ty).kind == TypeKind.distribution;
    BoundTerm scale;
    auto n = b.node(row);
    if (n.op != BoundOp.distributionDirac) return Report.init;
    auto sourceView = result, rowView = result;
    sourceView.reduction.output = source;
    rowView.reduction.output = row;
    auto mass = statistics(a,sourceView,false,false);
    if (mass is null || mass.evidence.zero || markers && !normalize && !mass.evidence.one) return Report.init;
    auto defined = statistics(a,rowView,false,false);
    if (defined is null || !defined.evidence.one) return Report.init;
    auto point = b.at(n.a), d = b.node(point);
    if (nested && d.op == BoundOp.distributionScale) {
        auto w = b.node(b.at(d.a));
        Number q;
        if (w.op == BoundOp.scalar && b.literalNumber(a.at(w.data),q) && q.re.one) {
            scale = b.at(d.a);
            point = b.at(d.b);
        }
    }
    rowView.reduction.output = point;
    rowView.outputAxis = null;
    auto value = syntax.format(a,rowView);
    auto m = mass.evidence.toString;
    auto factor = normalize || mass.evidence.one ? "" : m ~ "·";
    import qsym.functional : unaryCall;
    auto shown = factor ~ unaryCall("δ",value);
    auto law = Collected(shown,null,null,m,null,null,"0",m);
    law.values = ["(" ~ value ~ ")"];
    law.atoms = [shown];
    law.factors = [factor];
    law.coordinates = [PointDisplay(factor,point.id)];
    auto relation = nested ? (normalize ? "ViewNormalized" : "ViewEq")
                           : (normalize ? "Normalized" : "TotalEq");
    auto report = Report(law,relation);
    report.constant = new ConstantValue(source,scale,predicate,mass.total,defined.total,rows);
    return report;
}

/// Bind a finite program which ignores the sampled value. The discarded
/// program need not be a probability measure. Replay its mass computation
/// and change only the terminal observation, preserving intensional laws.
private Report constantReport(Arena a, FunctionResult result, bool markers, bool normalize) {
    import qsym.statistics : statistics;
    import qsym.binding : BoundTerm;
    BoundTerm source, row;
    if (!constantRow(result,source,row)) return Report.init;
    auto b=result.bindings, ctx=b.empty();
    auto input=result;
    input.reduction.output=source;
    auto stats=statistics(a,input,false,false);
    if (stats is null) return Report.init;
    auto weight=b.scalar(ctx,a.real_(stats.evidence));
    auto tree=b.distribution(ctx,BoundOp.distributionScale,[weight,row]);
    result.reduction.output=tree;
    auto law=markers ? checkedCollected(a,result,normalize) : collected(a,result,normalize);
    if (!law.literal.length) law=productCollected(a,result,markers,normalize);
    if (!law.literal.length) return Report.init;
    auto report=Report(law,normalize && law.mass!="0"?"Normalized":"TotalEq");
    report.probe=new ObservationProbe(stats.total);
    report.probedTree=tree;
    import qsym.finiteproof : constantTerms;
    report.terms=constantTerms(a,result,row,stats.total.output,law,markers,normalize);
    return report.terms is null ? Report.init : report;
}

/// A probe reading is useful even when no finite presentation can replace
/// the kernel itself. The same finite collector checks the reconstructed
/// leaves, their carrier and signs. The trace proves the law for all tests.
private Report probeReport(Arena a, FunctionResult result, bool markers, bool normalize = true, FunctionSyntax* syntax = null) {
    import qsym.finite : probeSupport, scoreQuery, WeightedAtom;
    import qsym.collected : outcomeType;
    import qsym.types : TypeId;
    import qsym.ir : Rational;
    if (outcomeType(result,markers) == TypeId.init || !result.bindings.integrateDiscrete()) return Report.init;
    auto b = result.bindings, ctx = b.empty(), law = result.reduction.output;
    auto constant=constantReport(a,result,markers,normalize);
    if (constant.law.literal.length) return constant;
    WeightedAtom[] atoms;
    auto proof = new ObservationProbe;
    bool flatten;
    if (!probeSupport(a,b,law,markers,atoms,&proof.trace,flatten)) {
        if (!b.integrateContinuous() || hasNegativeScale(a,result)) return Report.init;
        if (flatten || !totalSupport(a,b,markers,proof,atoms,law)) {
            // Flattening is tested only at a total score on the final
            // result. Probe the outer measure before bind distributes
            // over its summands. Each encountered inner measure must be
            // empty or a closed Dirac, making its integral a real value.
            import qsym.ir : Sort;
            auto input = result.reduction.input;
            if (markers || input == BoundTerm.init || b.node(input).op != BoundOp.distributionBind ||
                normalize && b.type(law) != b.typePool.distribution(b.scalarType(Sort.real_))) return Report.init;
            auto source = b.at(b.node(input).a), fn = b.node(b.at(b.node(input).b));
            if (fn.op != BoundOp.lambda || b.type(source) != b.typePool.distribution(b.type(law)) ||
                b.node(b.at(fn.a)).op != BoundOp.variable || b.node(b.at(fn.a)).data != 0)
                return Report.init;
            if (b.containsFixed(source.id)) return Report.init;
            proof = new ObservationProbe;
            proof.flatInput = true;
            // The source has not been normalized. Give this query the
            // ordinary mass budget instead of the short speculative one.
            proof.trace = b.normalize(b.lambda(scoreQuery(b,source)),4096,true);
            if (proof.trace.exhausted || !totalSupport(a,b,true,proof,atoms)) return Report.init;
        }
    }
    // The order of summands in the reduced linear form is unrelated
    // to the order of its support. Use the same coordinate ordering
    // as the total-score path when every point is concrete.
    if (!markers && !flatten && !proof.arguments.length && atoms.length > 1 && b.hasContinuous(law.id)) {
        import qsym.product : ProductPrinter;
        import std.algorithm : cmp, sort;
        auto printer = ProductPrinter(a,b);
        Rational[][uint] coordinates;
        bool known = true;
        foreach (atom; atoms) {
            string shown, literal;
            Rational[] values;
            if (!printer.point(b.node(atom.dirac).a,shown,literal,values)) {
                known = false;
                break;
            }
            coordinates[atom.dirac.id] = values;
        }
        if (known) sort!((x,y) => cmp(coordinates[x.dirac.id],coordinates[y.dirac.id]) < 0)(atoms);
    }
    // Coalesce identical test applications before building the display
    // tree. Its size should reflect the number of points, not the number
    // of paths to each point. Retain a zero coefficient and the first
    // occurrence order. The proof still checks the full probe reduction.
    size_t[uint] positions;
    size_t count;
    foreach (atom; atoms) {
        if (atom.weight < Rational(0)) return Report.init;
        if (auto index = atom.dirac.id in positions) {
            auto weight = atoms[*index].weight + atom.weight;
            if (weight.words > 512) return Report.init;
            atoms[*index].weight = weight;
        } else {
            positions[atom.dirac.id] = count;
            atoms[count++] = atom;
        }
    }
    auto tree = b.distribution(ctx,BoundOp.distributionZero,[],b.typePool.view(b.type(law)).fields[0]);
    foreach_reverse (atom; atoms[0..count]) {
        auto coeff = b.scalar(ctx,a.real_(atom.weight));
        auto term = b.distribution(ctx,BoundOp.distributionScale,[coeff,atom.dirac]);
        tree = b.distribution(ctx,BoundOp.distributionAdd,[term,tree]);
    }
    result.reduction.output = tree;
    auto finite = markers ? checkedCollected(a,result,normalize) : collected(a,result,normalize);
    if (!finite.literal.length) finite = productCollected(a,result,markers,normalize);
    bool parameters;
    if (!finite.literal.length && !markers && syntax !is null && !flatten && proof.trace.output != BoundTerm.init) {
        import qsym.scoreprobe : parameterPoints;
        finite = parameterPoints(a,b,atoms[0..count],*syntax,normalize);
        parameters = true;
    }
    if (!finite.literal.length) return Report.init;
    auto report = Report(finite,normalize && finite.mass != "0" ? "Normalized" : "TotalEq");
    report.symbolicLaw = parameters;
    report.probe = proof;
    report.probedTree = tree;
    import qsym.finiteproof : probeTerms;
    report.terms = probeTerms(a,result,proof,finite,markers,normalize,flatten || proof.flatInput);
    if (report.terms is null) return Report.init;
    return report;
}

private Report zeroDensityReport(Arena a, FunctionResult result, bool markers, bool normalize) {
    import qsym.finiteproof : finiteEvidence;
    import qsym.zerodensity : zeroDensityCollected, nullPruning;
    BoundTerm kept;
    auto law = zeroDensityCollected(a,result,markers,normalize,kept);
    if (!law.literal.length) return Report.init;
    auto pruning = nullPruning(a,result,markers);
    if (!pruning.length) return Report.init;
    auto report = Report(law,normalize && law.mass != "0" ? "Normalized" : "TotalEq");
    auto finite = result;
    finite.reduction.output = kept;
    report.finite = finiteEvidence(a,finite,law,markers,normalize,pruning);
    // Show the pruned support for the successful outcomes only. The
    // source reduction itself must still preserve partial observations.
    if (!markers && !normalize) report.probedTree = kept;
    if (report.finite is null) return Report.init;
    return report;
}

/// A successful projection can itself be an unnormalized density.
Report successReport(Arena a, FunctionResult result) {
    auto report = unnormalizedReport(a,result);
    if (report.available) return report;

    // The same two total tests also determine the unnormalized
    // successful part. Keep the reduction that was given to us.
    import qsym.collected : outcomeType;
    import qsym.types : TypeKind, TypeId;
    auto carrier = outcomeType(result,false);
    if (carrier == TypeId.init || result.bindings.typePool.view(carrier).kind != TypeKind.boolean)
        return Report.init;
    auto view = result;
    report = queryReport(a,view,false,"",false,false,false);
    if (report.relation != "BooleanProjection" || view.reduction.output != result.reduction.output)
        return Report.init;
    report.successView = report.measure("");
    return report;
}

/// Projection or unnormalized observation. Retain the original mass and
/// prove equality on all total scores without conditioning on survival.
Report unnormalizedReport(Arena a, FunctionResult result, bool markers = false,
                          FunctionSyntax* syntax = null, bool nestedMarkers = false, string axis = "@axis@") {
    import qsym.logcoordinates : logCoordinates;
    auto logs = logCoordinates(a,result,markers);
    if (logs.available) return logs;
    auto law = markers ? checkedCollected(a,result,false) : collected(a,result,false);
    if (!law.literal.length) law = productCollected(a,result,markers,false);
    if (!law.literal.length) {
        if (markers && syntax !is null && syntax.scalar.variables.length && result.bindings !is null && result.bindings.integrateDiscrete()) {
            import qsym.choicereport : choiceReport;
            auto point = whole(choiceReport(a,result,markers,false,variables(syntax)));
            if (point.available) return point;
        }
        if (syntax !is null && result.bindings !is null && result.bindings.integrateDiscrete()) {
            import qsym.roundreport : roundReport;
            auto rounds = whole(roundReport(a,result,markers,false,syntax));
            if (rounds.available) return rounds;
        }
        import qsym.seriesreport : orbitReport, seriesReport;
        auto series = seriesReport(a,result,markers,false,axis);
        if (series.available) return series;
        import qsym.countingreport : countingReport;
        auto counts = countingReport(a,result,markers,false,axis);
        if (counts.available) return counts;
        auto layered = nestedReport(a,result,markers,false,syntax,nestedMarkers);
        if (layered.available) return layered;
        import qsym.quadraticdensity : quadraticDensity;
        auto quadraticLaw = quadraticDensity(a,result,markers);
        if (quadraticLaw.available) return quadraticLaw;
        auto remainder = zeroDensityReport(a,result,markers,false);
        if (remainder.law.literal.length) return remainder;
        import qsym.choicereport : choiceReport;
        auto choices = whole(choiceReport(a,result,markers,false,variables(syntax)));
        if (choices.available) return choices;
        // A transport preserves mass, including off-support failure
        // markers. The same witness is valid before normalization.
        if (markers && result.bindings !is null && result.bindings.integrateContinuous()) {
            auto marked = markedDensity(a,result,false,axis,variables(syntax));
            if (marked.available) return marked;
        }
        if (!markers) {
            auto orbit = orbitReport(a,result,false,axis);
            if (orbit.available) return orbit;
        }
        if (!markers && result.bindings !is null && result.bindings.integrateContinuous()) {
            import qsym.cubicimage : cubicImage;
            auto cubic = cubicImage(a,result,axis);
            if (cubic.available) return cubic;
            import qsym.sweepreport : sweepReport;
            auto sweep = sweepReport(a,result,false,false);
            if (sweep.available) return sweep;
            import qsym.normalreport : normalReport;
            auto normal = normalReport(a,result,false,false,axis);
            if (normal.available) return normal;
            import qsym.cylinderrow : cylinderRows;
            auto drawn = cylinderRows(a,result,false,false,axis);
            if (drawn.available) return drawn;
            import qsym.splinereport : splineReport;
            import qsym.smoothreport : smoothReport;
            auto smoothed = smoothReport(a,result,axis);
            if (smoothed.available) return smoothed;
            import qsym.mellin : productDensity;
            auto productLaw = productDensity(a,result,syntax);
            if (productLaw.available) return productLaw;
            import qsym.gaussianwalk : countedGaussian;
            auto walk = countedGaussian(a,result,syntax);
            if (walk.available) return walk;
            import qsym.splinereport : countedSpline;
            auto iteration = countedSpline(a,result,axis,syntax);
            if (iteration.available) return iteration;
            import qsym.lazywalk : countedLazy;
            auto lazyLaw = countedLazy(a,result,axis,syntax);
            if (lazyLaw.available) return lazyLaw;
            auto spline = splineReport(a,result,false,axis);
            if (spline.terms !is null) {
                auto report = Report(spline.law,"BoundedEq",null,null,true);
                report.terms = spline.terms;
                return report;
            }
            auto beside = sweepReport(a,result,false,false,true);
            if (beside.available) return beside;
            import qsym.cylinder : cylinderReport;
            auto cells = cylinderReport(a,result,false,false);
            if (cells.available) return cells;
            import qsym.quadraticproduct : quadraticProduct;
            auto quadratic = quadraticProduct(a,result);
            if (quadratic.available) return quadratic;
            import qsym.densityreport : densityReport;
            auto density = whole(densityReport(a,result,false,false,variables(syntax),false,false,axis));
            if (density.available) return density;
            import qsym.gaussianradius : gaussianRadius;
            auto radius = gaussianRadius(a,result);
            if (radius.available) return radius;
            auto row = rowReport(a,result);
            if (row.available) return row;
            auto rows = supportedRows(a,result,false);
            if (rows.available) return rows;
            auto supported = pointSupport(a,result,false);
            if (supported.available) return supported;
            auto absent = nullProjection(a,result,false,false);
            if (absent.available) return absent;
        }
        return probeReport(a,result,markers,false,syntax);
    }
    return finiteReport(a,result,law,markers,false);
}

/// The report of a closed finite law. The tactics are only for points or
/// weights that `finiteEvidence` does not read.
private Report finiteReport(Arena a, FunctionResult result, Collected law, bool markers, bool normalize) {
    import qsym.finiteproof : finiteEvidence;
    bool unit = normalize && law.mass != "0";
    auto mean = !law.mean.length ? null : unit ? "qsym_mean (" ~ law.successMass ~ ")" :
        "unfold Distribution.RawIntegral\n  qsym_collect_casts\n  qsym_collect_pairing";
    auto report = Report(law,unit ? "Normalized" : "TotalEq",
                         unit ? "qsym_normalize (" ~ law.mass ~ ")" : "qsym_collect",mean);
    report.finite = finiteEvidence(a,result,law,markers,normalize);
    return report;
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
    assert(b.pointView("x") == "1/2·[x=1]+1/2·[x=0]");
    assert(b.pointView("x",true) == "1/2·[1≤x]+1/2·[0≤x]");
    assert(b.measure("v") == "1/2·δ(true)[v]+1/2·δ(false)[v]");
    auto pair = check("addD(scaleD(1/4,δ((false,true))),scaleD(1/4,δ((true,false))))");
    assert(pair.measure("x,y") == "1/2·δ(false,true)[x,y]+1/2·δ(true,false)[x,y]");
    assert(check("δ(())").measure("") == "δ()");
    auto value = "δ(δ((2:ℕ)))";
    assert(check(value).measure("r") == "δ(δ(2))[r]");
    assert(check(value,true).measure("r") == "δ(2)[r]");
    assert(check("δ(zeroD(ℕ))",true).measure("r") == "0");
    // Two finite ranges, 196 paths but only 14 possible observations.
    auto repeated = check("sumD(λ(i:ℕ).if i<14 then sumD(λ(j:ℕ).if j<14 then " ~
        "scaleD((j:ℝ)+1,δ(i)) else zeroD(ℕ)) else zeroD(ℕ))");
    assert(repeated.law.values.length == 14 && repeated.law.mass == "1470");
    assert(repeated.law.mean == "13/2");
    auto empty = check("zeroD(𝔹^2)");
    assert(empty.relation == "TotalEq" && empty.measure("x,y") == "0");
    assert(empty.law.error == "1" && !empty.provesMean);
    FunctionSyntax projectionSyntax;
    auto projected = unnormalizedReport(a,projectionSyntax.run(a,"zeroD(𝔹^2)"));
    assert(projected.relation == "TotalEq" && projected.law.mass == "0");
    assert(projected.law.error == "0" && projected.measure("x,y") == "0");
}

unittest {
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    Report observe(string term, bool normalize = true) {
        FunctionSyntax syntax;
        syntax.declare("u:ℝ");
        syntax.declare("v:ℝ");
        auto result = syntax.run(a,term);
        return queryReport(a,result,false,"x",false,false,normalize,&syntax);
    }
    foreach (term; ["if u≠v then if u=v then δ(6) else zeroD(ℕ) else δ(5)",
                    "if u=v then δ(5) else if u=v then δ(3) else zeroD(ℕ)",
                    "if u=v then if u≠v then δ(3) else δ(5) else zeroD(ℕ)"]) {
        auto law = observe(term);
        assert(law.measure("x") == "[u=v]·δ(5)[x]");
        assert(law.law.error == "[u≠v]");
        assert(observe(term,false).law.error == "0");
    }
    // A partial predicate cannot certify a zero-or-unit law, and a partial
    // payload matters only where it is reached.
    assert(!observe("if (1/u)=0 then δ(5) else zeroD(ℕ)").available);
    assert(observe("if u≠v then δ(1/v) else zeroD(ℝ)").measure("x") == "guard(u=0∨v≠0,[u≠v∧v≠0]·δ(v⁻¹)[x])");
}

unittest {
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    Report checked(string term) {
        FunctionSyntax syntax;
        auto result = syntax.run(a,term);
        return queryReport(a,result,true,"r",false,false,true,&syntax,true);
    }
    auto point = checked("δ(δ(λ(x:ℝ).δ(x)))");
    assert(point.measure("r") == "δ(λ(x:ℝ). δ(x))[r]" && point.law.error == "0");
    auto raw = "bindD(lebesgueD(),λ(x:ℝ).δ(δ(x)))";
    foreach (term; [raw,"scaleD(1," ~ raw ~ ")"]) {
        auto lifted = checked("δ(δ(" ~ term ~ "))");
        assert(lifted.measure("r") == "δ(Λ(x:ℝ). λ[x])[r]");
        assert(lifted.law.error == "0");
    }
    // A changed payload, a possible fault, or a partial value cannot be
    // reported by dropping the continuation.
    assert(!checked("δ(δ(bindD(lebesgueD(),λ(x:ℝ).δ(δ(x+1)))))").available);
    assert(!checked("δ(δ(bindD(lebesgueD(),λ(x:ℝ).δ(zeroD(ℝ)))))").available);
    assert(!checked("δ(δ(1/0))").available);
}

unittest {
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    Report returned(string term, bool normalize = true, bool nested = true) {
        FunctionSyntax syntax;
        auto result = syntax.run(a,"δ(δ(" ~ term ~ "))");
        return queryReport(a,result,true,"r",false,false,normalize,&syntax,nested);
    }
    auto unit = "weightD(λ(t:ℝ).[0≤t∧t≤1],lebesgueD())";
    auto shifted = "bindD(" ~ unit ~ ",λ(x:ℝ).δ(δ(x+1)))";
    auto same = "bindD(" ~ unit ~ ",λ(x:ℝ).δ(δ(x)))";
    auto joined = returned("scaleD(1/2,addD(" ~ same ~ "," ~ shifted ~ "))");
    assert(joined.measure("r") == "δ(Λ(x:ℝ). 1/2·([0≤x∧x≤2]+[x=1])·λ[x])[r]");
    auto mixture = "addD(scaleD(1/3," ~ shifted ~ "),scaleD(2/3,δ(δ((7:ℝ)))))";
    auto report = returned(mixture);
    assert(report.measure("r") == "δ(Λ(x:ℝ). 1/3·[1≤x∧x≤2]·λ[x]+2/3·δ(7)[x])[r]");
    assert(report.relation == "ViewNormalized (Distribution.lawView Distribution.markedView)");
    assert(returned(mixture,false).relation == "ViewEq (Distribution.lawView Distribution.markedView)");
    // Keep the mass of the inner measure and group every term of its density.
    auto draws = "bindD(" ~ unit ~ ",λ(x:ℝ).bindD(" ~ unit ~ ",λ(y:ℝ).δ(δ(x+y))))";
    assert(returned("scaleD(1/2," ~ draws ~ ")").measure("r") ==
        "δ(Λ(x:ℝ). 1/2·([0≤x∧x≤2]·x+[1≤x∧x≤2]·(-2·(x-1)))·λ[x])[r]");
    // The leaves of a sum have proofs of their own.
    auto both = returned("addD(scaleD(1/2," ~ draws ~ "),scaleD(1/2," ~ draws ~ "))");
    assert(both.terms !is null && both.terms.law.length);
    assert(!returned("addD(" ~ shifted ~ ",δ(zeroD(ℝ)))").available);
    assert(!returned("scaleD(-1," ~ shifted ~ ")").available);
    assert(!returned(mixture,true,false).available);
}

unittest {
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    FunctionSyntax syntax;
    auto unit = "weightD(λ(t:ℝ).[0≤t∧t≤1],lebesgueD())";
    auto nullSet = syntax.run(a,"bindD(" ~ unit ~ ",λ(t:ℝ).if t≠0 then zeroD(ℝ) else δ(t))");
    auto conditioned = queryReport(a,nullSet,false,"x",false,false);
    assert(conditioned.measure("x") == "0" && conditioned.law.error == "1");
    assert(!queryReport(a,nullSet,false,"x",true,false).available);
    auto signed = syntax.run(a,"addD(δ(true),scaleD(-1,δ(false)))");
    assert(!queryReport(a,signed,false,"x",false,false).available);
    auto missing = syntax.run(a,"scaleD(1/0,δ(false))");
    assert(!queryReport(a,missing,false,"x",false,false).available);
    auto result = syntax.run(a,"δ(zeroD(Empty))");
    auto report = terminalReport(a,result,true);
    assert(report.law.display == "0" && report.law.mass == "1" && report.law.error == "1");
    assert(!report.law.mean.length);
    auto empty = syntax.run(a,"zeroD(Empty)");
    auto raw = unnormalizedReport(a,empty);
    assert(raw.law.display == "0" && raw.law.mass == "0" && raw.law.error == "0");
}

unittest {
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    Report closure(string body, bool checked = false) {
        FunctionSyntax syntax;
        auto fn = "λ(t:ℝ)." ~ body;
        auto term = checked ? "δ(δ(" ~ fn ~ "))" : "δ(" ~ fn ~ ")";
        return closureReport(a,syntax.run(a,term),checked,true);
    }
    assert(closure("0·δ(1)+1/3·δ(2)+1/6·δ(2)").measure("r") ==
           "δ(λ(x:ℝ). Λ(x1:ℕ). 1/2·δ(2)[x1])[r]");
    assert(closure("1·δ(δ(3))+0·δ(zeroD(ℕ))",true).measure("r") ==
           "δ(λ(x:ℝ). δ(δ(3)))[r]");
    assert(closure("0·δ(2)").measure("r") == "δ(λ(x:ℝ). Λ(x1:ℕ). 0)[r]");
    assert(!closure("δ(t)+0·δ((1:ℝ))").available);
    assert(!closure("δ((2:ℝ))+0·δ(1/0)").available);
    assert(!closure("δ((2:ℝ))+0·δ(1/t)").available);
    assert(!closure("δ(1)+(-1)·δ(1)").available);
}

unittest {
    import qsym.ir : Session;
    import qsym.observationproof : SourceEmbedding, observationCertificate;
    import std.algorithm : canFind;
    auto session = Session.open(), a = session.arena;
    FunctionSyntax syntax;
    // Nothing says that the weight is not negative.
    auto result = syntax.run(a,"scaleD(exp(-1)-1/3,δ((3:ℕ)))");
    auto raw = queryReport(a,result,false,"x",true,false,false,&syntax);
    assert(raw.readings && raw.readings.integralOnly && raw.law.mean == "3·exp(-1)-1");
    auto proof = observationCertificate(a,syntax,result,raw,true,SourceEmbedding.init,false,true);
    assert(proof.canFind("Distribution.RawIntegral") && !proof.canFind("theorem reportedError"));
    auto ratio = queryReport(a,result,false,"x",true,false,true,&syntax);
    assert(!ratio.readings || !ratio.readings.integralOnly);
}

unittest {
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    FunctionSyntax syntax;
    Report filter(string body) {
        auto result = syntax.run(a,"bindD(weightD(λ(x:ℝ).[0≤x]*exp(-x),lebesgueD()),λ(t:ℝ)." ~ body ~ ")");
        // The first ones have formulas for their densities, too.
        auto kept = restrictedDensity(a,syntax,result,"x");
        return kept.available ? kept : queryReport(a,result,false,"x",false,false,false,&syntax);
    }
    assert(filter("if t<1 then δ(t) else zeroD(ℝ)").restriction !is null);
    assert(filter("if t<1 then δ(t+1) else zeroD(ℝ)").restriction is null);
    assert(filter("if t<1 then δ(2) else zeroD(ℕ)").restriction is null);
    auto box = "weightD(λ(y:ℝ).[0≤y∧y≤1],lebesgueD())";
    auto nested = "bindD(" ~ box ~ ",λ(y:ℝ).if y<t then ";
    assert(filter(nested ~ "δ(t) else zeroD(ℝ))").restriction !is null);
    // Returning the inner draw does not retain t. A divergent mass
    // cannot be removed by a zero score either.
    assert(filter(nested ~ "δ(y) else zeroD(ℝ))").restriction is null);
    assert(filter("bindD(lebesgueD(),λ(y:ℝ).δ(t))").restriction is null);
}

unittest {
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    auto prior = "weightD(λ(x:ℝ).[0≤x]*exp(-2*x),lebesgueD())";
    Report law(string step, bool normalize = true) {
        FunctionSyntax syntax;
        auto term = "bindD(" ~ prior ~ ",λ(x:ℝ)." ~ step ~ ")";
        auto result = syntax.run(a,term);
        return queryReport(a,result,true,"p",false,false,normalize,&syntax);
    }
    auto keep = "scaleD(x,δ(δ(x)))";
    auto raw = law(keep,false);
    assert(raw.measure("p") == "([0≤p]·(p·exp(-2·p)))·λ[p]",raw.measure("p"));
    auto conditioned = law(keep);
    assert(conditioned.measure("p") == "4·" ~ raw.measure("p"),conditioned.measure("p"));
    // The second score cannot be dropped when there is a positive failure
    // component. Nor may a non-identity response be read as the input.
    assert(law("addD(" ~ keep ~ ",scaleD(1-x,δ(zeroD(ℝ))))").relation != "ScoreDensity");
    assert(law("scaleD(x,δ(δ(x+1)))").relation != "ScoreDensity");
}

unittest {
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    Report law(string success, string failure = "δ(zeroD(ℕ))", string guard = "0≤p∧p≤1") {
        FunctionSyntax syntax;
        syntax.declare("p:ℝ");
        auto result = syntax.run(a,"if " ~ guard ~ " then " ~ success ~ " else " ~ failure);
        return queryReport(a,result,true,"r",false,false,true,&syntax);
    }
    auto live = "addD(scaleD(1-p,δ(δ(5))),scaleD(p,δ(δ(7))))";
    auto report = law(live);
    assert(report.relation == "Normalized",report.relation);
    assert(report.measure("r") == "[0≤p∧p≤1]·((-p+1)·δ(5)[r]+p·δ(7)[r])",report.measure("r"));
    assert(report.measure("r",true,true) == "if 0≤p∧p≤1 then (-p+1)·δ(5)[r]+p·δ(7)[r] else 0");
    assert(report.law.error == "[p<0∨1<p]");
    assert(report.pointView("r",true) == "[0≤p∧p≤1]·((-p+1)·[5≤r]+p·[7≤r])");
    assert(report.pointView("r") == "[0≤p∧p≤1]·((-p+1)·[r=5]+p·[r=7])");
    assert(law("scaleD(p,δ(δ(5)))").relation != "CheckedChoice");
    assert(law(live,"δ(δ(42))").relation != "CheckedChoice");
    assert(law(live,"δ(zeroD(ℕ))","1/p<0").relation != "CheckedChoice");
}

unittest {
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    Report scaled(string q, string denominator = "sqrt(2*π)") {
        FunctionSyntax syntax;
        auto body = "weightD(λ(t:ℝ).exp(-t^2/2)/" ~ denominator ~ ",lebesgueD())";
        return normalizedScale(a,syntax.run(a,"scaleD(" ~ q ~ "," ~ body ~ ")"),"x");
    }
    auto half = scaled("1/2");
    assert(half.relation == "Normalized" && half.law.mass == "1/2");
    assert(half.measure("x") == "(sqrt(2·π)⁻¹·exp(-1/2·x^2))·λ[x]");
    assert(!scaled("0").available && !scaled("-1").available);
    // The parts of a program with terms for their proofs.
    Report factor(string body) {
        FunctionSyntax syntax;
        return normalizedScale(a,syntax.run(a,"scaleD(1/3," ~ body ~ ")"),"x");
    }
    auto unit = "weightD(λ(t:ℝ).[0≤t∧t≤1],lebesgueD())";
    auto draw = factor(unit);
    assert(draw.relation == "Normalized" && draw.law.mass == "1/3" && draw.terms !is null);
    auto sum = factor("bindD(" ~ unit ~ ",λ(x:ℝ).bindD(" ~ unit ~ ",λ(y:ℝ).δ(x+y)))");
    assert(sum.relation == "BoundedNormalized" && sum.law.mass == "1/3" && sum.terms !is null);
    auto mixed = factor("bindD(" ~ unit ~ ",λ(x:ℝ).addD(scaleD(1/3,δ(x)),scaleD(2/3,δ((3:ℝ)))))");
    assert(mixed.measure("x") == "2/3·δ(3)[x]+1/3·[0≤x∧x≤1]·λ[x]" && mixed.terms !is null,mixed.measure("x"));
    assert(!scaled("1/2","sqrt(π)").available);
}

unittest {
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    Report common(string term, bool marked = false, bool normalize = true) {
        FunctionSyntax syntax;
        auto result = syntax.run(a,term);
        return commonRows(a,syntax,result,normalize,marked);
    }
    auto unit = "weightD(λ(t:ℝ).[0≤t∧t≤1],lebesgueD())";
    string draws(string x) {
        return "bindD(" ~ unit ~ ",λ(t:ℝ).bindD(" ~ unit ~ ",λ(u:ℝ).δ(" ~ x ~ ")))";
    }
    assert(common(draws("17")).law.display == "δ(17)");
    assert(!common(draws("t")).available && !common(draws("u")).available);
    assert(!common(draws("1/0")).available);
    auto fault = "δ(zeroD(ℕ))";
    auto branches = "addD(δ(δ(17)),scaleD(";
    assert(common(branches ~ "0," ~ fault ~ "))",true).law.display == "δ(17)");
    assert(!common(branches ~ "1," ~ fault ~ "))",true).available);
}
