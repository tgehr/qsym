module qsym.observationproof;

import qsym.functional : FunctionSyntax, FunctionResult;
import qsym.ir : Arena;
import qsym.readable : readableLean;
import qsym.report : Report;
import qsym.productmean : averageDefinition, meanCertificate;
import std.conv : text;
import std.exception : enforce;
import std.string : startsWith;

/// A frontend supplies its own semantics as Lean declarations. Its input
/// must agree definitionally with evaluation of the original binding term.
/// These are generated Lean fragments, never literal CLI arguments.
struct SourceEmbedding {
    string model;
    string namespaceName = "QSym.ObservationProof";
    string openNames;
    string declarations;
    string run;
    string translationProof = "rfl";
    bool probes;
}

/// For a residual query prove equality of partial values. This is stronger
/// than comparing printed text, but does not assume the result is defined.
struct ProjectedObservation {
    import qsym.formatquery : Query;
    FunctionResult query;
    Query kind;
    uint axis;

    string specification(FunctionResult result, string run, bool checked, bool raw) {
        import qsym.collected : outcomeType;
        import qsym.ir : Sort;
        auto b = result.bindings;
        auto ty = outcomeType(result,checked);
        auto bind = ty == b.scalarType(Sort.real_) ?
            "Distribution.GraphFibre.realBindValue" : "Distribution.bindValue";
        auto expr = "let d := " ~ run ~ "\n     ";
        if (kind == Query.error) {
            expr ~= "let v := " ~ (checked
                ? "Distribution.massValue (Distribution.weightValue (some fun y =>\n       Value.mask (Value.not (Value.nonzero (Distribution.massValue (some y)))) (some ((1 : ℤ) : ℝ))) d)"
                : "some ((0 : ℤ) : ℝ)") ~ "\n     ";
        } else {
            expr ~= "let success := " ~ (checked ? bind ~ " d (some some)" : "d") ~ "\n     ";
            if (kind == Query.measure) expr ~= "let v := success\n     ";
            else {
                // A product mean is a product of scores of the same sample.
                // Evaluate each score on the source law, retaining all partial
                // casts and projections. The shape is that of the *result*.
                import qsym.types : TypeId, TypeKind;
                auto types = b.typePool;
                string coordinate(TypeId t, TypeId output, string x) {
                    auto v = types.view(t);
                    if (v.kind == TypeKind.tuple || v.kind == TypeKind.vector) {
                        auto target = types.view(output);
                        string[] values;
                        while (v.kind == TypeKind.tuple) {
                            values ~= coordinate(v.fields[0],target.kind == TypeKind.vector ? target.fields[0] : target.fields[values.length],
                                "(" ~ x ~ ").map Prod.fst");
                            x = "(" ~ x ~ ").map Prod.snd";
                            v = types.view(types.tuple(v.fields[1..$]));
                        }
                        foreach (i; 0 .. v.length) {
                            auto item = target.kind == TypeKind.vector ? target.fields[0] : target.fields[values.length];
                            values ~= coordinate(v.fields[0],item,text("Tensor.getValue (",x,") (some ",i,")"));
                        }
                        string pack(TypeId shape, size_t first) {
                            auto u = types.view(shape);
                            if (u.kind == TypeKind.tuple)
                                return "Tensor.pairValue (" ~ values[first] ~ ")\n       (" ~
                                    pack(types.tuple(u.fields[1..$]),first+1) ~ ")";
                            string row = "Tensor.nilValue";
                            foreach_reverse(i; first .. values.length)
                                row = "Tensor.consValue (" ~ values[i] ~ ")\n       (" ~ row ~ ")";
                            return row;
                        }
                        return pack(output,0);
                    }
                    Sort sort;
                    enforce(types.scalarSort(t,sort) && sort != Sort.complex,
                            "a projection certificate needs a numeric score");
                    auto score = x;
                    if (sort == Sort.boolean) score = "Value.mask (" ~ x ~ ") (some ((1 : ℤ) : ℝ))";
                    if (sort == Sort.natural) score = "Functions.castNZ.apply (" ~ score ~ ")";
                    if (sort == Sort.natural || sort == Sort.integer)
                        score = "Functions.castZQ.apply (" ~ score ~ ")";
                    if (sort != Sort.boolean && sort != Sort.real_)
                        score = "Functions.castQR.apply (" ~ score ~ ")";
                    if (kind == Query.cdf) score = "Value.mask (Value.le (" ~ score ~ ") (some (ξ.real " ~
                        text(axis) ~ "))) (some ((1 : ℤ) : ℝ))";
                    auto moment = "Distribution.massValue (Distribution.weightValue\n" ~
                        "       (some fun x => " ~ score ~ ") success)";
                    return kind == Query.mean && !raw ?
                        "Value.mul (" ~ moment ~ ") (Value.inv (Distribution.massValue success))" : moment;
                }
                expr ~= "let v := " ~ coordinate(ty,b.type(query.original),"some x") ~ "\n     ";
            }
        }
        if (raw || kind == Query.mean) return expr ~ "v";
        return expr ~ "let z := Distribution.massValue d\n     Binding.conditionalValue (Value.nonzero z)\n       " ~
            (kind == Query.measure ? "(Distribution.scaleValue (Value.inv z) v) Distribution.zeroValue" :
            "(Value.mul v (Value.inv z)) " ~ (kind == Query.error ? "(some ((1 : ℤ) : ℝ))" : "(some ((0 : ℤ) : ℝ))"));
    }
}

/// Export the binding reduction and terminal observation in one auditable
/// file. Without a frontend the source is the original typed qsym syntax.
string observationCertificate(Arena arena, ref FunctionSyntax syntax, FunctionResult result,
                              Report report, bool expectation, SourceEmbedding input = SourceEmbedding.init,
                              bool checked = false, bool unnormalized = false, bool failureQuery = false, ProjectedObservation* directQuery = null,
                              bool cumulative = false) {
    enforce(!expectation || report.composition !is null || report.rowLength.length || report.meanTactic.length || (report.readings !is null || report.relation == "CheckedChoice") && report.law.mean.length,"no certified conditional mean available");
    auto certificate=syntax.exportCertificate(arena,result);
    auto endpoint=readableLean(arena,result);

    enum header="import QSym\n";
    enforce(certificate.startsWith(header),"unrecognized qsym certificate header");
    auto law=report.law;
    auto ns=input.namespaceName;
    if(!input.run.length) {
        auto original=readableLean(arena,result,true);
        input.declarations=original.definition;
        input.run="((original γ).evalDirect ξ ρ)";
    }

    string code=header ~ "\n/- The original program, answer and displayed result precede the reduction trace.\n" ~
        "   See sourceSound and any terminal theorems at the end of this file. -/\n" ~ input.model;
    code~="\nnamespace " ~ ns ~ "\n" ~ input.openNames ~ "open scoped Distribution\n" ~
          "attribute [local semireducible] Rat.add Rat.mul Rat.sub Rat.inv\nset_option linter.unusedVariables false\nset_option maxRecDepth 8192\nset_option maxHeartbeats 8000000\n\n" ~
          "/- Input semantics -/\n" ~ input.declarations ~
          "\n/- The simplified qsym expression, before any terminal observation. -/\n" ~ endpoint.definition;
    auto guard = report.guarded;
    auto args=" (γ : Binding.Globals) (ξ : Env) (ρ : Binding.Env [])";
    auto live = guard !is null && guard.live ? "true" : "false";
    string endpointFor(string name, typeof(guard.test) term) {
        auto view=result;
        view.reduction.output=term;
        return "\nnamespace " ~ name ~ "\n" ~ readableLean(arena,view).definition ~ "end " ~ name ~ "\n";
    }
    import qsym.binding : BoundTerm;
    foreach (i,mass; report.factorMass)
        code ~= endpointFor(text("Factor",i),result.bindings.at(result.bindings.node(mass.input).a));
    if (report.composition !is null) foreach (cell; report.composition.cells) {
        code ~= "\nnamespace " ~ cell.name ~ "\n" ~ endpointFor("Kernel",cell.marked) ~
            "noncomputable def draw (ξ : Env) : Option (Distribution.D (Distribution.D " ~ cell.carrier ~ ")) :=\n" ~
            "  (Kernel.answer Binding.Globals.choose).evalDirect ξ (fun {_} _ => none)\n" ~
            "noncomputable def live (ξ : Env) := Distribution.bindValue (draw ξ) (some some)\n";
        if (cell.marginal.output != BoundTerm.init) {
            code ~= endpointFor("Projected",cell.marginal.input) ~ endpointFor("Marginal",cell.marginal.output);
            if (cell.observer !is null && report.relation != "Factored")
                code ~= "noncomputable def factor : Option (Distribution.D " ~ cell.carrier ~ ") :=\n  " ~
                    cell.observer.law.literal ~ "\n";
        }
        if (expectation && cell.score.length) {
            if (cell.stats.symbolic) code ~= endpointFor("Mean",cell.stats.division.output);
            code ~= "noncomputable def mean (ξ : Env) : ℝ := " ~ cell.average ~ "\n";
        }
        code ~= "end " ~ cell.name ~ "\n";
    }
    if (guard !is null) {
        code ~= endpointFor("Test",guard.test) ~ endpointFor("Atom",guard.atom);
        auto active = "(Test.answer γ).evalDirect ξ ρ = some " ~ live;
        code ~= "\nnoncomputable def displayed" ~ args ~ " :=\n  if " ~ active ~
            " then (Atom.answer γ).evalDirect ξ ρ else Distribution.zeroValue\n" ~
            "noncomputable def errorProbability" ~ args ~ " : ℝ := " ~
            (unnormalized ? "0" : "if " ~ active ~ " then 0 else 1") ~ "\n";
    }
    // A symbolic point carries its coordinates in qsym syntax, even
    // when there is no closed numeral for a literal Lean presentation.
    auto point = report.readings !is null && law.coordinates.length;
    import qsym.binding : BoundOp;
    bool scaled;
    auto lifted = report.taggedPayload != BoundTerm.init;
    auto value = "((Atom.answer γ).evalDirect ξ ρ)";
    if (point) {
        enforce(law.coordinates.length == 1, "invalid symbolic point observation");
        if (lifted) {
            auto payload = result.bindings.node(report.taggedPayload);
            scaled = payload.op == BoundOp.distributionScale;
            if (scaled) code ~= endpointFor("UnitScale",result.bindings.at(payload.a));
            value = "(Distribution.tagSuccess " ~ value ~ ")";
        }
        code ~= endpointFor("Atom",result.bindings.at(law.coordinates[0].value));
        code ~= "\nnoncomputable def displayed" ~ args ~ " :=\n  " ~
            "Distribution.diracValue " ~ value ~ "\n";
    }
    if (report.restriction !is null)
        code ~= endpointFor("Density",report.restriction.weighted.output) ~
            "\nnoncomputable def displayed" ~ args ~ " := (Density.answer γ).evalDirect ξ ρ\n";
    auto checkedLaw = report.probe is null ? null : report.probe.choice;
    if (checkedLaw !is null) {
        enforce(checked,"a conditional checked law needs a marked query");
        auto active = "(Test.answer γ).evalDirect ξ ρ = some true";
        code ~= endpointFor("Test",checkedLaw.test) ~ endpointFor("Kept",checkedLaw.kept) ~
            "\nnoncomputable def displayed" ~ args ~ " :=\n  if " ~ active ~
            " then (Kept.answer γ).evalDirect ξ ρ else Distribution.zeroValue\n" ~
            "noncomputable def errorProbability" ~ args ~ " : ℝ := if " ~ active ~ " then 0 else 1\n";
    }
    auto scored = report.relation == "ScoreDensity";
    auto normalizedScore = scored && report.probe.continuous.normalized.output != BoundTerm.init;
    if (normalizedScore) {
        code ~= endpointFor("Density",report.probe.continuous.normalized.output) ~
            "\nnoncomputable def displayed" ~ args ~ " := (Density.answer γ).evalDirect ξ ρ\n";
    } else if (scored) {
        auto scale = unnormalized ? "" :
            "Distribution.scaleValue (some ((" ~ law.mass ~ " : ℝ)⁻¹)) ";
        code ~= endpointFor("Density",report.density) ~
            "\nnoncomputable def displayed" ~ args ~ " := " ~ scale ~ "((Density.answer γ).evalDirect ξ ρ)\n";
    }
    if (report.relation == "UnitDensity" || report.relation == "Mixture")
        code ~= endpointFor("Density",report.density) ~
            "\nnoncomputable def displayed" ~ args ~ " := (Density.answer γ).evalDirect ξ ρ\n";
    auto weights = report.complement !is null;
    if (weights) {
        auto r = report.readings;
        auto scale = unnormalized || r.evidence.one ? "" : "((" ~ r.evidence.toString ~ " : ℝ)⁻¹) •ᵐ ";
        code ~= endpointFor("TrueWeight",r.division.output) ~ endpointFor("FalseWeight",report.complement.output) ~
            "\nnoncomputable def displayed" ~ args ~ " : Option (Distribution.D Bool) := do\n" ~
            "  let no ← (FalseWeight.answer γ).evalDirect ξ ρ\n" ~
            "  let yes ← (TrueWeight.answer γ).evalDirect ξ ρ\n" ~
            "  return " ~ scale ~ "(no •ᵐ δᵐ false +ᵐ yes •ᵐ δᵐ true)\n";
    }
    auto constant = report.constant;
    auto nestedPoint = constant !is null && report.relation.startsWith("View");
    import qsym.cumulative : Cumulative, simplifyCDF;
    Cumulative spline;
    if (directQuery !is null) {
        import qsym.formatquery : Query;
        if (directQuery.kind == Query.cdf)
            spline = simplifyCDF(arena,syntax,directQuery.query,directQuery.axis);
        code ~= endpointFor("Displayed",directQuery.query.reduction.output);
        if (spline.value.length)
            code ~= "\nnoncomputable def cumulativeValue (ξ : Env) : ℝ :=\n  " ~ spline.value ~ "\n";
    }
    if (constant !is null) {
        code ~= endpointFor("InputLaw",constant.source) ~ endpointFor("Atom",result.bindings.at(law.coordinates[0].value));
        if (constant.scale != BoundTerm.init) code ~= endpointFor("UnitScale",constant.scale);
        if (constant.predicate != BoundTerm.init) code ~= endpointFor("Domain",constant.predicate);
        auto output = "(Distribution.diracValue " ~ value ~ ")";
        if (unnormalized && !checked) output = "Distribution.scaleValue (some (" ~ law.mass ~ ")) " ~ output;
        code ~= "\nnoncomputable def displayed" ~ args ~ " :=\n  " ~ output ~ "\n";
    }
    bool jointMarked = report.relation == "JointFactors.Marked" ||
        report.relation == "ConditionalVariance.Marked";
    auto rawPoint = report.support !is null && report.support.evidence !is null;
    if (rawPoint)
        code ~= endpointFor("RetainedMass",report.support.evidence.output) ~
            "\nnoncomputable def displayed" ~ args ~ " : Option (Distribution.D ℝ) :=\n  " ~
            "Distribution.scaleValue ((RetainedMass.answer γ).evalDirect ξ ρ) (" ~ law.literal ~ ")\n";
    else if (report.relation == "JointDensity" || jointMarked ||
             report.relation == "JointRegionConditional" ||
             report.relation == "JointRegionDensity 1")
        code ~= "\nnoncomputable def displayed : (" ~ law.leanType ~ ") → ℝ :=\n  " ~ law.literal ~ "\n";
    else if(law.literal.length)
        code~=(report.readableLaw ? "\nopen scoped QSym.Readable in" : "") ~
            "\nnoncomputable def displayed" ~ (report.symbolicLaw ? " (ξ : Env)" : "") ~
            " : Option (Distribution.D " ~ law.leanType ~ ") :=\n  " ~ law.literal ~ "\n";
    if (report.readings !is null && report.readings.integralOnly)
        enforce(expectation && unnormalized && !checked && !failureQuery, "a raw integral cannot certify the total mass");
    auto partial = report.relation == "PartialLaw";
    auto event = report.relation == "GuardedEvent";
    if (event) {
        import qsym.eventlaw : eventDefinitions;
        code ~= eventDefinitions(report.readings.guardedEvent,args,expectation,cumulative,&endpointFor);
    } else if (partial) {
        enforce(!checked && !unnormalized, "partial law needs unmarked normalization");
        code ~= "noncomputable def errorProbability (ξ : Env) : Option ℝ := " ~ report.leanError ~ "\n";
    } else if(report.readings !is null && !report.readings.integralOnly ||
       law.literal.length && report.relation != "Factored" && (checked || failureQuery || !unnormalized && law.mass=="0"))
        code ~= report.leanError.length ?
            "noncomputable def errorProbability (ξ : Env) : ℝ := " ~ report.leanError ~ "\n" :
            "noncomputable def errorProbability : ℝ := " ~ law.error ~ "\n";
    bool symbolic = expectation && report.readings !is null && report.readings.symbolic;
    if (symbolic) {
        code ~= endpointFor("Average",report.readings.division.output);
        code ~= "\nnoncomputable def average" ~ args ~ " : Option ℝ := (Average.answer γ).evalDirect ξ ρ\n";
    } else if (expectation && checkedLaw !is null) {
        code ~= endpointFor("Average",checkedLaw.integral.output) ~
            "\nnoncomputable def average" ~ args ~ " : Option ℝ :=\n" ~
            "  if (Test.answer γ).evalDirect ξ ρ = some true then (Average.answer γ).evalDirect ξ ρ else some 0\n";
    } else if (expectation && partial) {
        code ~= "\nnoncomputable def average (ξ : Env) : Option ℝ := " ~ report.leanMean ~ "\n";
    } else if (expectation && report.composition !is null) {
        code ~= "\nnoncomputable def average (ξ : Env) : " ~ report.composition.averageType ~ " :=\n  " ~
            report.composition.average ~ "\n";
    } else if (expectation && report.rowLength == "0" && !report.leanMean.length) {
        code ~= "\nnoncomputable def average : Fin 0 → ℝ := Fin.elim0\n";
    } else if (expectation && report.rowLength.length) {
        code ~= "\nnoncomputable def average (ξ : Env) : Fin " ~ report.rowLength ~ " → ℝ :=\n" ~
            "  fun i => " ~ report.leanMean ~ " i.val\n";
    } else if(expectation && !event) code~=averageDefinition(law,report.leanMean);
    code~="\nend " ~ ns ~ "\n\n/- qsym reduction steps -/\n" ~ certificate[header.length..$];
    import qsym.binding : BindingResult;
    string replay(string name, BindingResult reduction, bool direct = false) {
        import std.string : replace;
        auto proof = result.bindings.exportLean(reduction);
        enforce(proof.startsWith(header),"unrecognized observation certificate header");
        proof = proof[header.length..$];
        foreach(prefix; ["BindingScalar","BindingCertificate","BindingRank","Linear","Spectral"])
            proof = proof.replace("QSym." ~ prefix,"QSym." ~ name ~ "." ~ prefix);
        code ~= "\n/- Observation reduction: " ~ name ~ " -/\n" ~ proof;
        auto sound = "((" ~ name ~ ".BindingCertificate.reduction γ).soundDirect ξ ρ)";
        // The statistics builder supplies a product for the scale,
        // or a sum with a negated term for the complement. Expose just
        // those operations. Lean should not have to unfold the closed
        // moment to infer the arguments of Value.mul and Value.add.
        if (name == "Divide" || name == "Complement") {
            string value(uint id) {
                return text("((",name,".BindingCertificate.t",id," γ).evalDirect ξ ρ)");
            }
            auto b = result.bindings, top = b.node(reduction.input);
            auto factors = name == "Divide" ? top : b.node(b.at(top.b));
            auto lhs = "Value.mul " ~ value(factors.a) ~ " " ~ value(factors.b);
            if (name == "Complement") lhs = "Value.add " ~ value(top.a) ~ " (" ~ lhs ~ ")";
            sound = "(show " ~ lhs ~ " = _ from " ~ sound ~ ")";
        }
        // Expand the closed scalar syntax so the cast domains in the
        // arithmetic proof are visible without unfolding the reduction DAG.
        auto scalar = result;
        scalar.reduction = reduction;
        auto term = readableLean(arena,scalar);
        code ~= "namespace QSym." ~ name ~ "\n" ~ term.definition ~ term.witness ~ "end QSym." ~ name ~ "\n";
        if (direct || name == "Retained" || name == "Positive" || name == "Projection" || name == "Replay" || name == "Rows" || name == "Product" || name == "Reweight" || name == "Coefficients" || name == "Probe" || name == "DefinedTest" || name == "AverageDomain" || name == "Divide" || name == "Complement") return sound;
        return sound ~ " " ~ name ~ ".answer_eq " ~ name ~ ".answer";
    }
    if (report.composition !is null) foreach (cell; report.composition.cells) {
        if (cell.marginal.output == BoundTerm.init) continue;
        import std.string : replace;
        auto name = cell.name;
        auto reduced = replay(name ~ "View",cell.marginal,true);
        code ~= "\nnamespace " ~ ns ~ "." ~ name ~ "\nset_option maxRecDepth 8192\nset_option maxHeartbeats 8000000\n" ~
            "theorem projected" ~ args ~ " : Distribution.TotalEq (live ξ) ((Marginal.answer γ).evalDirect ξ ρ) := by\n" ~
            "  have view : (Projected.answer γ).evalDirect ξ ρ = (Marginal.answer γ).evalDirect ξ ρ := " ~ reduced ~
            "\n  rw [← view]\n  unfold live draw Kernel.answer Projected.answer\n  qsym_cell_marginal\n#qsym_check_axioms projected\n";
        if (cell.observer !is null && report.relation != "Factored") {
            auto obs = cell.observer;
            auto bounded = obs.relation == "BoundedEq";
            code ~= "theorem marginal (ξ : Env) : Distribution." ~ obs.relation ~ " (live ξ) factor := by\n" ~
                "  let γ := Binding.Globals.choose\n  let ρ : Binding.Env [] := fun {_} _ => none\n" ~
                "  have h : Distribution." ~ obs.relation ~ " ((Marginal.answer γ).evalDirect ξ ρ) factor := by\n" ~
                "    unfold Marginal.answer factor\n    " ~ obs.tactic.replace("\n","\n  ") ~ "\n" ~
                (bounded ? "  intro f hf hb\n  exact (projected γ ξ ρ f).trans (h f hf hb)" :
                 "  intro f\n  exact (projected γ ξ ρ f).trans (h f)") ~ "\n#qsym_check_axioms marginal\n";
        }
        code ~= "end " ~ ns ~ "." ~ name ~ "\n";
    }
    // Factor mass and score reductions quantify over the full scalar
    // environment, so they specialize at every index of every row.
    if (report.composition !is null && report.relation != "Factored")
        foreach (cell; report.composition.cells) {
            auto stats = cell.stats;
            auto name = cell.name, prelude = "\nnamespace " ~ ns ~ "." ~ name ~ "\n" ~
                "set_option maxRecDepth 8192\nset_option maxHeartbeats 8000000\n";
            auto setup = "  let γ := Binding.Globals.choose\n  let ρ : Binding.Env [] := fun {_} _ => none\n";
            auto mass = replay(name ~ "Mass",stats.total);
            import qsym.ir : Sort;
            auto realCell = result.bindings.type(cell.marked) == result.bindings.typePool.distribution(
                result.bindings.typePool.distribution(result.bindings.scalarType(Sort.real_)));
            string proof = "\ntheorem unit (ξ : Env) : Distribution.massValue (live ξ) = some 1 := by\n" ~ setup ~
                (realCell ? "  unfold live\n  rw [← Distribution.GraphFibre.realBind_mass]\n" : "") ~
                "  qsym_stat " ~ mass ~ "\n#qsym_check_axioms unit\n";
            if (cell.observer !is null && cell.observer.relation == "BoundedEq") {
                enum ip = "Distribution.IndependentProduct.";
                auto n = cell.length, env = cell.environment("j");
                auto rowArgs = n ~ " " ~ cell.family();
                proof ~= "\ntheorem events (ξ : Env) (s : ℕ → Set ℝ) (hs : ∀ j < " ~ n ~ ", MeasurableSet (s j))\n" ~
                    "    (p : ℕ → ℝ) (hp : ∀ j < " ~ n ~ ", Distribution.RawIntegral factor\n" ~
                    "      ((s j).indicator (fun _ => (1:ℝ))) (p j)) :\n" ~
                    "    Distribution.RawIntegral (" ~ ip ~ "cellProduct " ~ rowArgs ~ ") (" ~ ip ~
                    "rectangle " ~ n ~ " s) (∏ j ∈ Finset.range " ~ n ~ ", p j) :=\n  " ~
                    ip ~ "cell_events " ~ rowArgs ~ " (fun _ => factor) (fun j _ => marginal " ~ env ~
                    ") s hs p hp (fun j _ => unit " ~ env ~ ")\n#qsym_check_axioms events\n";
            }
            if (expectation && cell.score.length) {
                auto moment = replay(name ~ "Moment",stats.integral,stats.symbolic);
                proof ~= "\ntheorem moment (ξ : Env) : Distribution.RawIntegral (live ξ) " ~ cell.score ~
                    " (mean ξ) := by\n" ~ setup ~ (realCell ? "  apply Distribution.IndependentProduct.cell_real_moment\n" : "") ~
                    "  apply Distribution.rawIntegral_of_mass\n  unfold mean\n";
                if (!realCell)
                    proof ~= "  first | rw [Distribution.nat_score] | rw [Distribution.int_score] | rw [Distribution.rat_score] | rw [Distribution.bool_score]\n";
                if (stats.symbolic) {
                    auto domain = replay(name ~ "Domain",stats.domain,true);
                    auto measureValue = replay(name ~ "Value",stats.division,true);
                    proof ~= "  have hd : Binding.definedValue ((Mean.answer γ).evalDirect ξ ρ) = some true := " ~ domain ~
                        "\n  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp (Option.some.inj hd)\n" ~
                        "  have hs : _ = (Mean.answer γ).evalDirect ξ ρ := " ~ measureValue ~
                        "\n  change _ = some (((Mean.answer γ).evalDirect ξ ρ).getD 0)\n  rw [hv, Option.getD_some]\n" ~
                        "  refine Distribution.measurement_unit (hs.trans hv) ?_ ?_\n  · exact " ~ moment ~
                        "\n  · qsym_collect_casts\n    qsym_collect_pairing\n";
                } else proof ~= "  qsym_stat " ~ moment ~ "\n";
                proof ~= "#qsym_check_axioms moment\n";
            }
            code ~= prelude ~ proof ~ "end " ~ ns ~ "." ~ name ~ "\n";
        }
    if (report.support !is null) {
        auto outside = replay("Outside",report.support.outside);
        auto positive = replay("Positive",report.support.positive);
        report.tactic = "refine Distribution.PointRow.normalized _ _ _ " ~ report.support.point ~
            " (by norm_num) ?_ ?_ ?_\n  · intro t; exact " ~ report.tactic ~
            "\n  · qsym_stat " ~ outside ~ "\n  · exact " ~ positive;
        if (rawPoint) {
            auto evidence = replay("Retained",*report.support.evidence);
            report.tactic = "refine Distribution.Normalized.recover ?_ " ~ evidence ~ "\n  " ~ report.tactic;
        }
    }
    string linear, densityMass, checkedMean;
    foreach (i,mass; report.factorMass) {
        auto proof = replay(text("FactorMass",i),mass);
        linear ~= text("  have m",i," : Distribution.massValue ((Factor",i,
            ".answer γ).evalDirect ξ ρ) = some 1 := by\n    qsym_stat ",proof,
            "\n  unfold Factor",i,".answer at m",i,"\n");
    }
    if (report.scalarParameters.length) {
        import qsym.domain : simplifyDomain;
        import qsym.ir : Sort;
        import qsym.simplify : Options, DensityMode;
        import qsym.proof : exportDomainLean, ScalarClaims;
        import qsym.readable : readableScalar;
        import std.string : indexOf, replace;
        // Expose lookup bodies before rewriting certified parameters.
        auto rewrites = report.composition !is null ? ", Readable.vector" : "";
        foreach (i, count; report.scalarParameters) {
            auto resultDomain = simplifyDomain(arena,count,[],Options(DensityMode.preserve,true));
            enforce(!resultDomain.exhausted && resultDomain.output == arena.boolean(true),
                "uncertified scalar parameter");
            auto proof = exportDomainLean(arena,count,resultDomain,ScalarClaims.refinement);
            auto start = proof.indexOf(header);
            enforce(start >= 0,"unrecognized domain certificate header");
            bool realPoint = arena.sort(count) == Sort.real_;
            bool size = arena.sort(count) == Sort.natural;
            auto name = text(realPoint ? "Location" : size ? "Length" : "Value",i);
            code ~= proof[start+header.length..$]
                .replace("QSym.Certificate","QSym." ~ name ~ ".Certificate")
                .replace("QSym.DomainCertificate","QSym." ~ name ~ ".DomainCertificate");
            if (realPoint || size) {
                auto lemma = realPoint ? "Uniform.Spline.eval_location" : "IndependentProduct.eval_scalarLength";
                linear ~= text("  have h",name," := Distribution.",lemma," ξ ",
                    readableScalar(arena,count.id)," ((",name,".DomainCertificate.domain_iff ξ).mpr rfl)\n");
            } else {
                linear ~= text("  obtain ⟨_, h",name,"⟩ := (show Expr.Defined ξ ",
                    readableScalar(arena,count.id)," from (",name,".DomainCertificate.domain_iff ξ).mpr rfl)\n");
            }
            rewrites ~= ", h" ~ name;
        }
        linear ~= "  simp only [Binding.Expr.evalDirect_eq, Binding.Expr.eval, Binding.Env.cons" ~ rewrites ~ "]\n";
    }
    auto absent = report.relation == "NullProjection";
    if (absent) {
        linear = "    have nullProbe := " ~ replay("Probe",report.probe.trace) ~ "\n";
    } else if (report.probe !is null) {
        auto probe = report.probe;
        linear = "  have probeProof : _ = (Probe.answer γ).evalDirect ξ ρ := " ~
                 replay("Probe",probe.trace) ~ "\n";
        if (checkedLaw !is null) {
            auto test = replay("DefinedTest",checkedLaw.domain);
            auto mass = replay("BranchMass",checkedLaw.mass);
            auto other = replay("Replay",checkedLaw.replay);
            linear ~= "  have hd : Binding.definedValue ((Test.answer γ).evalDirect ξ ρ) = some true := " ~ test ~ "\n" ~
                "  have hm : Distribution.massValue ((Kept.answer γ).evalDirect ξ ρ) = some 1 := by\n" ~
                "    qsym_stat " ~ mass ~ "\n";
            if (expectation) {
                auto domain = replay("AverageDomain",checkedLaw.integralDomain);
                auto moment = replay("CheckedMoment",checkedLaw.integral);
                checkedMean = linear ~
                    "  have hdom : Binding.definedValue ((Average.answer γ).evalDirect ξ ρ) = some true := " ~ domain ~ "\n" ~
                    "  refine Distribution.checked_mean ((answer γ).evalDirect ξ ρ) _ _ (" ~ law.score ~ ") _ hd hm hdom " ~
                    "?_ (probeProof.trans (" ~ other ~ ").symm)\n  qsym_stat " ~ moment ~ "\n";
            }
            linear ~= "  exact (Distribution.checked_scores ((answer γ).evalDirect ξ ρ) _ _ hd hm " ~
                "(probeProof.trans (" ~ other ~ ").symm))." ~ (unnormalized ? "2" : "1") ~ "\n";
        } else if (scored) {
            auto proof = probe.continuous;
            auto weight = result;
            weight.reduction.output = proof.weight;
            code ~= "namespace QSym.Weight\n" ~ readableLean(arena,weight).definition ~ "end QSym.Weight\n";
            if (!unnormalized) densityMass = replay("DensityMass",proof.mass);
            auto rows = replay("Rows",proof.rows);
            auto product = replay("Product",proof.product);
            auto send = checked ? "Distribution.Presentation.dirac Distribution.Presentation.zero" : "id (0 : ℝ)";
            auto lemma = "scored_density";
            auto scoreArgs = "_ (fun _ => rfl) factors";
            if (proof.offset != BoundTerm.init) {
                auto pole = replay("Pole",proof.exceptional,true);
                auto marker = replay("Marker",proof.marker,true);
                code ~= endpointFor("QSym.RawRows",proof.originalRows) ~ endpointFor("QSym.PoleOffset",proof.offset) ~
                    endpointFor("QSym.PoleWeight",proof.markerWeight);
                linear ~= "  have exceptional := (" ~ pole ~ ").trans (" ~ marker ~ ").symm\n";
                lemma = "scored_except";
                scoreArgs = "((RawRows.answer γ).evalDirect ξ ρ) ((PoleOffset.answer γ).evalDirect ξ ρ) " ~
                    "⟨_,rfl⟩ ((PoleWeight.answer γ).evalDirect ξ ρ) ⟨_,rfl⟩ (fun _ => rfl) factors exceptional";
            }
            linear ~= "  have factors := (" ~ rows ~ ").trans (" ~ product ~ ").symm\n" ~
                (checked ? "  apply Distribution.scored_markers\n" : "") ~
                "  exact Distribution." ~ lemma ~ " (d := (answer γ).evalDirect ξ ρ) " ~
                "(probe := (Probe.answer γ).evalDirect ξ ρ) probeProof " ~ send ~
                " (((Weight.answer γ).evalDirect ξ ρ).getD (fun _ => none)) " ~ scoreArgs ~ "\n";
        } else if (probe.polynomial.length) {
            auto carrier = checked ? "Distribution.D " ~ law.leanType : law.leanType;
            linear ~= "  have scoreValues (f : " ~ carrier ~ " → ℝ) :\n" ~
                "      ((Probe.answer γ).evalDirect ξ ρ).bind (fun g => g (fun x => some (f x))) =\n" ~
                "      some (Distribution.Bernstein.value " ~ probe.polynomial ~ ") := by\n" ~
                "    qsym_bernstein Probe.answer\n";
        } else if (probe.arguments.length) {
            auto scoresView = result;
            scoresView.reduction.output = probe.coefficients.input;
            code ~= "namespace QSym.ScoreBody\n" ~ readableLean(arena,scoresView).definition ~ "end QSym.ScoreBody\n";
            auto carrier = checked ? "Distribution.D " ~ law.leanType : law.leanType;
            auto score = probe.flatInput ? "fun d => Distribution.integrate d (fun x => some (f x))" :
                                           "fun x => some (f x)";
            auto scores = "((Coefficients.answer γ).evalDirect ξ ρ)";
            foreach (arg; probe.arguments)
                scores = "(" ~ scores ~ ".bind (fun g => g (" ~ arg ~ ")))";
            linear ~= "  have coefficients : (ScoreBody.answer γ).evalDirect ξ ρ = (Coefficients.answer γ).evalDirect ξ ρ := " ~
                replay("Coefficients",probe.coefficients) ~ "\n" ~
                "  have scoreValues (f : " ~ carrier ~ " → ℝ) :\n" ~
                "      ((Probe.answer γ).evalDirect ξ ρ).bind (fun g => g (" ~ score ~ ")) =\n" ~
                "      " ~ scores ~ " := by\n    rw [← coefficients]\n" ~
                "    qsym_score_values Probe.answer ScoreBody.answer\n";
        } else linear ~= "  qsym_probe_casts probeProof Probe.answer\n";
    }
    string eventResult;
    if (event) {
        import qsym.eventlaw : eventProof;
        eventResult = eventProof(report.readings,args,input.run,expectation,cumulative,unnormalized,&replay);
    }
    auto r = event ? null : report.readings;
    string evidence,surviving,moment,division,domain,other;
    string[] projections;
    if(r !is null) {
        if (!r.integralOnly) {
            evidence=replay("Evidence",r.total);
            surviving=r.marked ? replay("Success",r.success) : evidence;
        }
        if(expectation || report.relation == "BooleanProjection") {
            foreach(i,projection; r.projections) projections ~= replay(text("Moment",i),projection);
            if (!projections.length) moment=replay("Moment",r.integral);
            if (symbolic || weights) {
                if (weights) other = replay("Complement",*report.complement);
                division = replay("Divide",r.division);
                domain = replay("AverageDomain",r.domain);
            }
        }
    }
    if (report.relation == "JointRegionConditional" || report.relation == "Projected.Conditional")
        linear ~= "  refine ⟨(" ~ r.evidence.toString ~ " : ℝ), by norm_num, ?_, ?_⟩\n  · qsym_stat " ~ evidence ~ "\n";
    if (report.relation == "ConditionalVariance.Marked")
        linear ~= "  refine ⟨?_, ?_, ?_⟩\n  · qsym_stat " ~ evidence ~
            "\n  · rw [show 1 - (" ~ law.error ~ " : ℝ) = (" ~ r.surviving.toString ~ ") by norm_num]\n" ~
            "    qsym_stat " ~ surviving ~ "\n";
    string constantProof;
    if (constant !is null) {
        auto massProof = replay("SourceMass",constant.evidence);
        auto defined = replay("PointMass",constant.defined);
        auto inputExpr = "((InputLaw.answer γ).evalDirect ξ ρ)";
        auto scaledPoint = constant.scale != BoundTerm.init;
        auto original = scaledPoint ? "(Distribution.scaleValue ((UnitScale.answer γ).evalDirect ξ ρ) " ~ value ~ ")" : value;
        constantProof = "  rw [sourceSound γ ξ ρ]\n" ~
            "  have hm : Distribution.massValue " ~ inputExpr ~ " = some (" ~ law.mass ~ ") := by\n" ~
            "    unfold InputLaw.answer\n    qsym_stat " ~ massProof ~ "\n";
        if (scaledPoint)
            constantProof ~= "  have hw : (UnitScale.answer γ).evalDirect ξ ρ = some (1 : ℝ) := by\n" ~
                "    unfold UnitScale.answer\n    qsym_collect_casts <;> norm_num\n";
        constantProof ~= "  have hx : Distribution.massValue (Distribution.diracValue " ~ original ~ ") = some 1 := by\n" ~
            "    unfold Atom.answer" ~ (scaledPoint ? " UnitScale.answer" : "") ~ "\n    qsym_stat " ~ defined ~ "\n" ~
            "  exact ";
        import qsym.ir : Sort;
        auto b = result.bindings;
        auto ty = b.type(b.at(law.coordinates[0].value));
        // A real-valued bind may use the graph representation. This bridge
        // holds for every total test, including one vanishing at the point.
        bool graph = constant.predicate != BoundTerm.init;
        if (constant.rows.length) {
            auto rule = checked ? "checkedCommon" : "common";
            constantProof ~= "(Distribution.TestsAt." ~ rule ~ " (a := " ~ inputExpr ~ ") (x := " ~ value ~ ") " ~
                (checked ? "hm " : "hm (by norm_num) ") ~ "hx (fun _ hpoint => " ~ constant.rows ~ "))" ~
                (unnormalized ? ".2" : ".1") ~ "\n";
        } else {
            if (!graph && ty == b.scalarType(Sort.real_))
                constantProof ~= "Distribution." ~ (unnormalized ? "transfer_raw" : "transfer_normalized") ~
                    " (Distribution.GraphFibre.realBind_total " ~ inputExpr ~
                    " (some fun _ => Distribution.diracValue " ~ value ~ ")) ";
            auto lemma = graph ? "constantPushforward (p := (Domain.answer γ).evalDirect ξ ρ)" : "constantPoint";
            constantProof ~= "(Distribution." ~ lemma ~ " (d := " ~ inputExpr ~ ") (x := " ~ original ~ ") (y := " ~ value ~ ") " ~
                (nestedPoint ? "(Distribution.lawView id)" : "id") ~ " hm (by norm_num) hx " ~
                (scaledPoint ? "(Distribution.view_unit_scale _ hw)" : "rfl");
            if (graph) constantProof ~= ty == b.scalarType(Sort.real_) ?
                " (Distribution.GraphFibre.realPushforward_total _ _)" : " (fun _ => rfl)";
            constantProof ~= ")" ~ (unnormalized ? ".2" : ".1") ~ "\n";
        }
    }

    string guardProof;
    if (guard !is null) {
        auto hp = replay("DefinedTest",guard.domain);
        auto hm = replay("AtomMass",guard.mass);
        guardProof = "  rw [sourceSound γ ξ ρ]\n  unfold displayed errorProbability\n" ~
            "  have hp : Binding.definedValue ((Test.answer γ).evalDirect ξ ρ) = some true := by\n" ~
            "    exact " ~ hp ~ "\n" ~
            "  have hm : Distribution.massValue ((Atom.answer γ).evalDirect ξ ρ) = some 1 := by\n" ~
            "    qsym_stat " ~ hm ~ "\n" ~
            "  exact (Distribution.guarded_unit _ " ~ live ~ " _ hp hm)." ~ (unnormalized ? "2" : "1") ~ "\n";
    }
    string reweighted;
    if (normalizedScore) reweighted = replay("Reweight",report.probe.continuous.normalized);
    if (report.restriction !is null) {
        enforce(!checked && !expectation && !failureQuery, "expected a measure query");
        reweighted = replay("Reweight",report.restriction.weighted);
        if (report.restriction.mass.output != BoundTerm.init)
            densityMass = replay("SourceMass",report.restriction.mass);
    }
    auto directProof = directQuery is null ? "" : replay("Projection",directQuery.query.reduction);
    auto eval="(answer γ).evalDirect ξ ρ";
    code~="\nnamespace " ~ ns ~ "\n" ~ input.openNames ~ "set_option maxRecDepth 8192\nset_option maxHeartbeats 8000000\n" ~
          "attribute [local semireducible] Rat.add Rat.mul Rat.sub Rat.inv\n" ~ endpoint.witness ~ "\n" ~
          "theorem translation" ~ args ~ " :\n    " ~
          (input.probes ? "ProbeEq " ~ input.run ~ " ((" : input.run ~ " = (") ~ "BindingCertificate.t" ~
          text(result.reduction.input.id) ~ " γ).evalDirect ξ ρ" ~ (input.probes ? ")" : "") ~
          " := " ~ input.translationProof ~ "\n\n" ~
          "theorem sourceSound" ~ args ~ " :\n    " ~
          (input.probes ? "ProbeEq " ~ input.run ~ " (" ~ eval ~ ")" : input.run ~ " = " ~ eval) ~
          " := by\n  rw [answer_eq]\n  exact (translation γ ξ ρ).trans (" ~
          (input.probes ? "ProbeEq.of_eq (" : "") ~ "(BindingCertificate.reduction γ).soundDirect ξ ρ)" ~
          (input.probes ? ")" : "") ~ "\n" ~
          "#qsym_check_axioms sourceSound\n" ~ eventResult;
    if (directQuery !is null) {
        import qsym.formatquery : Query;
        auto name = directQuery.kind == Query.mean ? "expected" :
            directQuery.kind == Query.error ? "reportedError" : "reported";
        auto rendered = "(Displayed.answer γ).evalDirect ξ ρ";
        code ~= "\ntheorem " ~ name ~ args ~ " :\n    (" ~
            directQuery.specification(result,input.run,checked,unnormalized) ~
            ") = " ~ (spline.value.length ? "some (cumulativeValue ξ)" : rendered) ~ " := by\n" ~
            "  rw [translation γ ξ ρ]\n";
        if (spline.value.length)
            code ~= "  refine Eq.trans (b := " ~ rendered ~ ") " ~ directProof ~ " ?_\n" ~
                    "  unfold Displayed.answer cumulativeValue\n  qsym_cdf_eval\n" ~ spline.proof ~ "\n";
        else code ~= "  exact " ~ directProof ~ "\n";
        code ~= "#qsym_check_axioms " ~ name ~ "\n";
    }
    if (checkedLaw !is null) {
        auto relation = unnormalized ? "TotalEq" : "Normalized";
        code ~= "\ntheorem reported" ~ args ~ " : Distribution." ~ relation ~ " " ~ input.run ~
            " (Distribution.withFailure (displayed γ ξ ρ) (errorProbability γ ξ ρ)) := by\n" ~
            "  rw [sourceSound γ ξ ρ]\n  unfold displayed errorProbability\n" ~ linear ~ "#qsym_check_axioms reported\n";
        if (expectation) code ~= "\ntheorem expected" ~ args ~ " :\n    Distribution.CheckedMean " ~
            input.run ~ " (" ~ law.score ~ ") (average γ ξ ρ) := by\n" ~
            "  rw [sourceSound γ ξ ρ]\n  unfold average\n" ~ checkedMean ~ "#qsym_check_axioms expected\n";
    }
    if (scored) {
        auto target = checked ? "(Distribution.tagSuccess (displayed γ ξ ρ))" : "(displayed γ ξ ρ)";
        auto relation = unnormalized ? "TotalEq" : "Normalized";
        code ~= "\ntheorem reported" ~ args ~ " : Distribution." ~ relation ~ " " ~
            input.run ~ " " ~ target ~ " := by\n  rw [sourceSound γ ξ ρ]\n  unfold answer displayed\n";
        if (normalizedScore) {
            auto lemma = checked ? "normalize_marked_weight" : "normalize_scored_weight";
            code ~= "  have hw : _ = (Density.answer γ).evalDirect ξ ρ := " ~ reweighted ~ "\n" ~
                "  rw [← hw]\n  have hz : 0 < " ~ law.mass ~ " := by qsym_factor_positive\n" ~
                "  refine Distribution." ~ lemma ~
                " (q := Value.mask (Value.nonzero ((DensityMass.answer γ).evalDirect ξ ρ))" ~
                " (Value.inv ((DensityMass.answer γ).evalDirect ξ ρ))) (w := (((Weight.answer γ).evalDirect ξ ρ).getD (fun _ => none))) (" ~
                law.mass ~ ") hz ?_ ?_ ?_\n" ~
                "  · apply Distribution.mask_inverse hz\n    change (DensityMass.answer γ).evalDirect ξ ρ = _\n" ~
                "    unfold DensityMass.answer\n    qsym_collect_casts\n    qsym_collect_pairing\n" ~
                "  · qsym_stat " ~ densityMass ~ "\n";
        } else if (!unnormalized) {
            auto lemma = checked ? "normalize_markers" : "normalize_scored";
            code ~= "  refine Distribution." ~ lemma ~ " (by norm_num) ?_ ?_\n" ~
                "  · qsym_stat " ~ densityMass ~ "\n";
        }
        code ~= linear ~ "#qsym_check_axioms reported\n";
    }
    if (report.restriction !is null) {
        auto relation = unnormalized ? "TotalEq" : "Normalized";
        code ~= "\ntheorem reported" ~ args ~ " : Distribution." ~ relation ~ " " ~ input.run ~ " (displayed γ ξ ρ) := by\n" ~
            "  have hw : _ = displayed γ ξ ρ := " ~ reweighted ~ "\n" ~
            "  rw [sourceSound γ ξ ρ, ← hw]\n" ~
            "  unfold answer\n";
        if (report.restriction.prefix) {
            if (!unnormalized) code ~= "  refine Distribution.Retained.normalize (" ~ law.mass ~
                ") (by norm_num) ?_ ?_ ?_\n  · change Expr.eval ξ " ~ report.restriction.inverse ~
                " = _\n    norm_num [Expr.eval]\n  · qsym_stat " ~ densityMass ~ "\n";
            else code ~= "  refine Distribution.Retained.raw (" ~ law.mass ~
                ") ?_ ?_\n  · qsym_stat " ~ densityMass ~ "\n";
            foreach (i; 0 .. report.restriction.prefix)
                code ~= text("  apply Distribution.Retained.step\n  intro x",i,"\n");
            code ~= "  refine Distribution.Retained.finish _ ?_\n  exact " ~ report.tactic ~ "\n#qsym_check_axioms reported\n";
        } else {
            if (!unnormalized && report.restriction.symbolicMass)
                code ~= "  have hz : 0 < " ~ law.mass ~ " := by qsym_factor_positive\n" ~
                    "  refine Distribution.TestsAt.normalized_filter (" ~ law.mass ~ ") hz ?_ ?_ ?_\n" ~
                    "  · apply Distribution.mask_inverse hz\n    change (SourceMass.answer γ).evalDirect ξ ρ = _\n" ~
                    "    unfold SourceMass.answer\n    qsym_collect_casts\n    qsym_collect_pairing\n" ~
                    "  · qsym_stat " ~ densityMass ~ "\n";
            else if (!unnormalized)
                code ~= "  refine Distribution.TestsAt.normalized_filter (" ~ law.mass ~ ") (by norm_num) ?_ ?_ ?_\n" ~
                    "  · qsym_collect_casts <;> norm_num\n  · qsym_stat " ~ densityMass ~ "\n";
            else if (densityMass.length)
                code ~= "  refine Distribution.TestsAt.filter ⟨" ~ law.mass ~ ", ?_⟩ ?_\n" ~
                    "  · qsym_stat " ~ densityMass ~ "\n";
            else code ~= "  apply Distribution.SupportedAt.filter\n";
            code ~= "  intro x\n  exact " ~ report.tactic ~ "\n#qsym_check_axioms reported\n";
        }
    }
    if (constant !is null) {
        auto relation = report.relation ~ (nestedPoint ? " (Distribution.lawView id)" : "");
        auto shown = checked ? "(Distribution.withFailure (displayed γ ξ ρ) 0)" : "(displayed γ ξ ρ)";
        code ~= "\ntheorem reported" ~ args ~ " : Distribution." ~ relation ~ " " ~
            input.run ~ " " ~ shown ~ " := by\n" ~ constantProof ~ "#qsym_check_axioms reported\n";
    }
    if (guard !is null) {
        auto shown = "(displayed γ ξ ρ)";
        auto lawClaim = unnormalized ? "TotalEq " ~ input.run ~ " " ~ shown :
            "Normalized " ~ input.run ~ " " ~ shown ~ " ∨ Distribution.TotalEq " ~ input.run ~
            " Distribution.zeroValue ∧ " ~ shown ~ " = Distribution.zeroValue";
        code ~= "\ntheorem reported" ~ args ~ " :\n    (Distribution." ~ lawClaim ~ ") ∧\n    Distribution." ~
            (unnormalized ? "FailureMass " : "FailureShare ") ~ input.run ~ " " ~ input.run ~
            " (errorProbability γ ξ ρ) := by\n" ~ guardProof ~ "#qsym_check_axioms reported\n";
    }
    auto massProjection = absent || report.relation == "BooleanProjection" || report.relation == "UnitProjection";
    if (partial) {
        // The partial score is an integral of the normalized law, including
        // its empty branch. Conditioning is valid only for positive evidence.
        code ~= "\ntheorem reported" ~ args ~ " :\n    Distribution.PartialLaw " ~ input.run ~
            " (displayed ξ) (errorProbability ξ) := by\n" ~
            "  rw [sourceSound γ ξ ρ]\n  unfold answer displayed errorProbability\n  " ~
            report.tactic ~ "\n#qsym_check_axioms reported\n" ~
            "\ntheorem reportedError" ~ args ~ " :\n    (Distribution.massValue " ~ input.run ~
            ").map (fun z => if z = 0 then 1 else 0) = errorProbability ξ :=\n" ~
            "  (reported γ ξ ρ).error\n#qsym_check_axioms reportedError\n";
        if (expectation) {
            code ~= "\ntheorem expected" ~ args ~ " :\n    Distribution.PartialScore " ~ input.run ~
                " (fun x => x) (average ξ) := by\n  apply (reported γ ξ ρ).score\n" ~
                "  unfold displayed average\n  " ~ report.meanTactic ~ "\n#qsym_check_axioms expected\n" ~
                "\ntheorem conditionalExpected" ~ args ~ " (x z : ℝ) (avg : average ξ = some x)\n" ~
                "    (mass : Distribution.massValue " ~ input.run ~ " = some z) (hp : 0 < z) :\n" ~
                "    Distribution.ConditionalMean " ~ input.run ~ " (fun v => v) x := by\n" ~
                "  have h := expected γ ξ ρ\n  rw [avg] at h\n  exact h.conditional mass hp\n" ~
                "#qsym_check_axioms conditionalExpected\n";
        }
        if (cumulative) {
            auto ray = report.lowerRay;
            code ~= "\ntheorem cumulative" ~ args ~ " (t : ℝ) :\n    Distribution.PartialScore " ~
                input.run ~ " (fun x => if x ≤ t then 1 else 0)\n      (" ~ ray.lean ~ ") := by\n" ~
                "  apply (reported γ ξ ρ).score\n  unfold displayed\n  " ~ ray.tactic ~
                "\n#qsym_check_axioms cumulative\n";
        }
    } else if (report.relation == "Factored") {
        string project(string term) {
            auto live = "(Distribution.bindValue " ~ term ~ " (some some))";
            return unnormalized ? live : "Distribution.normalizeAgainst " ~ term ~ " " ~ live;
        }
        code ~= "\ntheorem factored" ~ args ~ " :\n    " ~ input.run ~ " = displayed ξ := by\n" ~
            "  rw [sourceSound γ ξ ρ]\n  unfold answer displayed\n" ~ linear ~
            "  " ~ report.tactic ~ "\n#qsym_check_axioms factored\n" ~
            "\ntheorem reported" ~ args ~ " :\n    " ~ project(input.run) ~ " =\n      " ~
            project("(displayed ξ)") ~ " := by\n  rw [factored γ ξ ρ]\n#qsym_check_axioms reported\n";
    } else if (report.composition !is null) {
        import std.string : replace;
        enum ip = "Distribution.IndependentProduct.";
        auto c = report.composition;
        auto presented = checked ? "Distribution.tagSuccess (displayed ξ)" : "displayed ξ";
        auto marked = checked ? "(Distribution.withFailure (displayed ξ) errorProbability)" : "(displayed ξ)";
        auto finish = checked ? ip ~ (unnormalized ? "marked_raw" : "marked_unit (unitMass ξ)") :
            unnormalized ? "fun _ => rfl" : "Distribution.normalized_self_of_unit (unitMass ξ)";
        code ~= "\ntheorem factored" ~ args ~ " :\n    " ~ input.run ~
            " = " ~ presented ~ " := by\n" ~
            "  rw [sourceSound γ ξ ρ]\n  unfold answer displayed\n" ~ linear ~
            "  " ~ report.tactic ~ "\n#qsym_check_axioms factored\n" ~
            "\ntheorem unitMass (ξ : Env) : Distribution.massValue (displayed ξ) = some 1 := by\n" ~
            "  unfold displayed\n  exact " ~ c.mass ~ "\n#qsym_check_axioms unitMass\n" ~
            "\ntheorem reported" ~ args ~ " :\n    Distribution." ~ report.relation ~ " " ~ input.run ~
            " " ~ marked ~ " := by\n" ~
            "  rw [factored γ ξ ρ]\n  exact " ~ finish ~ "\n#qsym_check_axioms reported\n";
        if (expectation) {
            code ~= "\ntheorem expected" ~ args ~ " :\n    " ~ c.claim.replace("@run@",input.run) ~
                " := by\n  have success : " ~ (checked ? "Distribution.bindValue " ~ input.run ~ " (some some)" : input.run) ~
                " = displayed ξ := by\n" ~
                "    rw [factored γ ξ ρ]\n" ~ (checked ? "    unfold displayed\n    exact " ~ c.erase ~ "\n" : "") ~
                "  rw [success]\n  " ~ c.proof ~ "\n#qsym_check_axioms expected\n";
        }
    } else if(law.literal.length && report.relation != "ZeroEvidence" && !massProjection) {
        bool emptyResult = !unnormalized && law.mass=="0";
        auto start = report.probe !is null && report.probe.flatInput
            ? "  rw [translation γ ξ ρ]" ~ (emptyResult ? "" : "\n  unfold")
            : "  rw [sourceSound γ ξ ρ]\n  unfold answer";
        if(input.probes) start="  apply (sourceSound γ ξ ρ)." ~ (unnormalized ? "total" : "normalized") ~
            "\n  unfold answer";
        code~="\ntheorem reported" ~ args ~ " :\n    ";
        if(emptyResult) {
            code~="Distribution.TotalEq " ~ input.run ~ " Distribution.zeroValue ∧\n" ~
                  "    displayed = Distribution.zeroValue ∧ errorProbability = 1 := by\n" ~
                  "  refine ⟨?_, rfl, rfl⟩\n" ~ start ~ "\n" ~
                  linear ~ "  " ~ report.tactic ~ "\n";
        } else {
            auto shown=rawPoint?"(displayed γ ξ ρ)":report.symbolicLaw?"(displayed ξ)":"displayed";
            auto outLaw=jointMarked ? shown ~ " errorProbability" :
                checked && !report.leanError.length ?"(Distribution.withFailure " ~ shown ~ " errorProbability)":shown;
            code~="Distribution." ~ report.relation ~ " " ~ input.run ~ " " ~ outLaw ~ " := by\n" ~
                  start ~ " displayed" ~ (checked?" errorProbability":"") ~
                  "\n" ~ linear ~ "  " ~ report.tactic ~ "\n";
        }
        code~="#qsym_check_axioms reported\n";
        if (cumulative && report.lowerRay.tactic.length &&
                (report.relation == "JointRegionConditional" ||
                 report.relation == "JointRegionDensity 1" || report.relation == "JointDensity")) {
            auto ray = report.lowerRay;
            auto kind = unnormalized ? "RawIntegral" : "ConditionalMean";
            auto unit = report.relation == "JointDensity";
            auto rule = unnormalized ? "raw" : unit ? "normalized" : "conditional";
            auto certified = unit && unnormalized ? "Distribution.Orthant.unit (reported γ ξ ρ)" :
                "reported γ ξ ρ";
            code ~= "\ntheorem cumulative" ~ args ~ " (x y : ℝ) :\n    Distribution." ~ kind ~
                " " ~ input.run ~ " (Distribution.Orthant.test x y)\n      (" ~ ray.lean ~ ") := by\n" ~
                "  apply Distribution.Orthant." ~ rule ~ " (" ~ certified ~ ")\n" ~
                ray.tactic ~ "\n#qsym_check_axioms cumulative\n";
        } else if (cumulative && report.lowerRay.tactic.length) {
            auto ray = report.lowerRay;
            auto measure = checked ? "(Distribution.bindValue " ~ input.run ~ " (some some))" : input.run;
            auto relation = ray.conditioned ? "ConditionalMean" : "RawIntegral";
            code ~= "\ntheorem cumulative" ~ args ~ " (t : ℝ) :\n    Distribution." ~ relation ~
                " " ~ measure ~ " (fun x => if (x:ℝ) ≤ t then 1 else 0)\n      (" ~ ray.lean ~ " t) := by\n" ~
                start ~ "\n  " ~ ray.tactic ~ "\n#qsym_check_axioms cumulative\n";
        }
        if(report.massTactic.length)
            code~="\ntheorem conserved" ~ args ~ " : Distribution.massValue (" ~ input.run ~ ") = some 1 := by\n" ~
                  "  rw [(reported γ ξ ρ).mass]\n  unfold displayed\n" ~
                  "  " ~ report.massTactic ~ "\n#qsym_check_axioms conserved\n";
        if (report.leanError.length) {
            code ~= "\ntheorem reportedError" ~ args ~ " :\n    Distribution." ~
                (unnormalized ? "FailureMass " : "FailureShare ") ~ input.run ~
                " (Distribution.bindValue " ~ input.run ~ " (some some)) (errorProbability ξ) :=\n" ~
                "  (reported γ ξ ρ).2.2\n#qsym_check_axioms reportedError\n";
        }
        if (failureQuery && !checked) {
            // No failure injection was used. The mass of the successful
            // projection is the original mass, including at zero evidence.
            code ~= "\ntheorem reportedError" ~ args ~ " :\n    Distribution." ~
                (unnormalized ? "FailureMass " : "FailureShare ") ~
                input.run ~ " " ~ input.run ~ " errorProbability := by\n  unfold errorProbability\n";
            if (report.relation.startsWith("Counting.Observed ")) {
                code ~= "  have h := (reported γ ξ ρ).source\n" ~
                        "  exact ⟨_, _, h, h, by norm_num, le_rfl, by norm_num⟩\n";
            } else if (unnormalized) {
                code ~= "  have h : Distribution.massValue (" ~ input.run ~ ") = some (" ~ law.mass ~ ") := by\n" ~
                        "    rw [(reported γ ξ ρ).mass]\n    unfold displayed\n    qsym_collect_pairing\n" ~
                        "  exact ⟨_, _, h, h, by norm_num, le_rfl, by simp⟩\n";
            } else if (law.mass == "0") {
                code ~= "  have h : Distribution.massValue (" ~ input.run ~ ") = some 0 := (reported γ ξ ρ).1.mass\n" ~
                        "  exact ⟨_, _, h, h, le_rfl, le_rfl, by simp⟩\n";
            } else if (report.massTactic.length) {
                code ~= "  have h := conserved γ ξ ρ\n  exact ⟨_, _, h, h, by norm_num, le_rfl, by norm_num⟩\n";
            } else {
                enforce(report.relation == "Normalized" || report.relation == "Projected.Conditional" || report.relation == "BoundedNormalized" ||
                        report.relation.startsWith("ViewNormalized "),
                        "no positive mass certificate for this observation");
                code ~= "  obtain ⟨z, hz, h, _⟩ := reported γ ξ ρ\n" ~
                        "  exact ⟨_, _, h, h, hz.le, le_rfl, by simp [hz.ne']⟩\n";
            }
            code ~= "#qsym_check_axioms reportedError\n";
        }
        if (expectation && report.rowLength == "0" && !report.leanMean.length) {
            auto success = checked ? "(Distribution.bindValue " ~ input.run ~ " (some some))" : input.run;
            code ~= "\ntheorem expected" ~ args ~ " :\n    ∀ i : Fin 0, Distribution." ~
                (unnormalized ? "RawIntegral " : "ConditionalMean ") ~ success ~
                " (fun _ => Fin.elim0 i) (average i) := by\n  intro i\n  exact Fin.elim0 i\n#qsym_check_axioms expected\n";
        } else if (expectation && report.rowLength.length) {
            import std.string : replace;
            enum source = "Distribution.IndependentProduct.";
            auto N = report.rowLength, p = report.leanMean;
            bool realRow = law.leanType == source ~ "RealRow";
            auto success = checked ? "(Distribution.bindValue " ~ input.run ~ " (some some))" : input.run;
            code ~= "\ntheorem expected" ~ args ~ " :\n    ∀ i : Fin " ~ N ~ ", Distribution." ~
                (unnormalized ? "RawIntegral " : "ConditionalMean ") ~ success ~
                "\n      (" ~ source ~ (realRow ? "realAt" : "indicatorAt") ~ " i) (average ξ i) := by\n  intro i\n";
            if (checked && realRow) code ~= "  " ~ report.meanTactic ~ "\n";
            else if (checked) {
                code ~= "  have rows : (answer γ).evalDirect ξ ρ = " ~ source ~ "independent " ~ N ~
                    " (" ~ source ~ "coins " ~ p ~ ")\n      (fun xs => Distribution.Presentation.dirac (" ~ source ~ "row xs)) := by\n" ~
                    "    unfold answer\n" ~ (linear.length ? "  " ~ linear.replace("\n","\n  ") : "") ~
                    "    " ~ report.tactic.replace("\n","\n  ") ~ "\n" ~
                    "  rw [sourceSound γ ξ ρ, " ~ source ~ "success_rows " ~ N ~ " " ~ p ~ " rows]\n" ~
                    "  exact " ~ source ~ (unnormalized ? "coordinate " : "coordinate_mean ") ~ N ~ " " ~ p ~ " i\n";
            } else {
                code ~= (unnormalized ? "  refine ((reported γ ξ ρ) _).trans ?_\n" :
                    "  refine (reported γ ξ ρ).mean _ _ ?_\n") ~
                    "  unfold displayed average\n  " ~ report.meanTactic ~ "\n";
            }
            code ~= "#qsym_check_axioms expected\n";
        } else if(expectation) {
            auto successLaw=checked?"(Distribution.bindValue " ~ input.run ~ " (some some))":input.run;
            auto prepare=report.probe !is null && !checked && !unnormalized ? "  unfold average\n  " :
                         "  rw [sourceSound γ ξ ρ]\n  unfold answer average\n" ~ linear ~ "  ";
            if(input.probes) prepare="  apply ((sourceSound γ ξ ρ).sample some)." ~ (unnormalized ? "raw" : "expect") ~
                "\n  unfold answer average\n" ~ linear ~ "  ";
            if (report.meanFromLaw) prepare = "  ";
            if(law.componentMeans.length)
                code~="\nattribute [local simp] Distribution.eval_product_cons in";
            code~="\ntheorem expected" ~ args ~ " :\n    " ~
                  (!unnormalized && report.leanError.length ? "errorProbability ξ = 0 →\n    " : "") ~
                  meanCertificate(law,unnormalized ? "RawIntegral" : "ConditionalMean",
                                  successLaw,prepare,report.meanTactic,report.leanMean.length ? "(average ξ)" : "average",
                                  !unnormalized && report.leanError.length != 0) ~
                  "\n#qsym_check_axioms expected\n";
        }
    }
    if(r !is null) {
        import qsym.collected : outcomeType;
        import qsym.ir : Sort;
        // The binding language uses the real chart when joining measures
        // of reals. The certificate must replay the same projection.
        auto bind=checked && outcomeType(result,true)==result.bindings.scalarType(Sort.real_) ?
            "Distribution.GraphFibre.realBindValue" : "Distribution.bindValue";
        auto success=checked ? "(" ~ bind ~ " " ~ input.run ~ " (some some))" : input.run;
        auto z="(" ~ r.evidence.toString ~ ")", u="(" ~ r.surviving.toString ~ ")";
        auto centered = report.relation == "CenteredMean";
        if (centered) z = u = "(" ~ law.mass ~ ")";
        if (!r.integralOnly) code~="\ntheorem reportedError" ~ args ~ " :\n    Distribution." ~
            (unnormalized ? "FailureMass " : "FailureShare ") ~
            input.run ~ " " ~ success ~ " errorProbability := by\n" ~
            "  rw [sourceSound γ ξ ρ]\n  unfold answer errorProbability\n" ~
            (centered ? "  have hz : 0 < " ~ z ~ " := by qsym_factor_positive\n" ~
                // Keep the same mass expression as in hz, including its rational factors.
                "  refine ⟨" ~ z ~ ", " ~ u ~ ", ?_, ?_, hz.le, le_rfl, by simp only [if_neg hz.ne', div_self hz.ne', sub_self]⟩\n" :
                "  refine ⟨" ~ z ~ ", " ~ u ~ ", ?_, ?_, by norm_num, by norm_num, by norm_num⟩\n") ~
            "  · qsym_stat " ~ evidence ~ "\n  · qsym_stat " ~ surviving ~ "\n#qsym_check_axioms reportedError\n";
        if (report.relation == "Mixture") {
            auto lhs = unnormalized ? success : "(Distribution.normalizeAgainst " ~ input.run ~ " " ~ success ~ ")";
            code ~= "\ntheorem reported" ~ args ~ " :\n    Distribution.TotalEq " ~ lhs ~ " (displayed γ ξ ρ) := by\n";
            if (!unnormalized)
                code ~= "  have h : Distribution.massValue " ~ input.run ~ " = some " ~ z ~ " := by\n" ~
                    "    rw [sourceSound γ ξ ρ]\n    unfold answer\n    qsym_stat " ~ evidence ~ "\n" ~
                    "  rw [Distribution.normalizeAgainst, h, Option.some_bind, if_neg (by norm_num)]\n";
            code ~= "  rw [sourceSound γ ξ ρ]\n  unfold answer displayed Density.answer\n" ~
                "  qsym_mixture\n#qsym_check_axioms reported\n";
        }
        if (report.relation == "UnitDensity") {
            auto target = checked ? "(Distribution.tagSuccess (displayed γ ξ ρ))" : "(displayed γ ξ ρ)";
            code ~= "\ntheorem reported" ~ args ~ " :\n    Distribution.Normalized " ~ input.run ~ " " ~ target ~ " := by\n" ~
                "  have h : Distribution.massValue " ~ input.run ~ " = some 1 := by\n" ~
                "    rw [sourceSound γ ξ ρ]\n    unfold answer\n    qsym_stat " ~ evidence ~ "\n" ~
                "  obtain ⟨z, hz, hmass, heq⟩ := Distribution.normalized_self_of_unit h\n" ~
                "  refine ⟨z, hz, hmass, fun f => (heq f).trans ?_⟩\n" ~
                "  have hd : Distribution.TotalEq " ~ input.run ~ " " ~ target ~ " := by\n" ~
                "    rw [sourceSound γ ξ ρ]\n    unfold answer displayed Density.answer\n" ~
                "    exact " ~ report.tactic ~ "\n  exact hd f\n#qsym_check_axioms reported\n";
        }
        if (massProjection) {
            auto projected = unnormalized ? success : "(Distribution.normalizeAgainst " ~ input.run ~ " " ~ success ~ ")";
            auto m = weights ? "m" : "(" ~ r.moment.toString ~ ")";
            auto shown = weights ? "(displayed γ ξ ρ)" : "displayed";
            code ~= "\ntheorem reported" ~ args ~ " :\n    Distribution.TotalEq " ~ projected ~ " " ~ shown ~ " := by\n";
            if (weights)
                code ~= "  let yes := (TrueWeight.answer γ).evalDirect ξ ρ\n" ~
                    "  have hd : Binding.definedValue yes = some true := " ~ domain ~ "\n" ~
                    "  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (Option.some.inj hd)\n" ~
                    "  have hv : _ = yes := " ~ division ~ "\n" ~
                    "  have hn : (FalseWeight.answer γ).evalDirect ξ ρ = some (" ~ u ~ " - m) := by\n" ~
                    "    have he : Value.add (some " ~ u ~ ") (Value.mul yes (some (-1))) =\n" ~
                    "        (FalseWeight.answer γ).evalDirect ξ ρ := by\n" ~
                    "      refine Eq.trans ?_ " ~ other ~ "\n" ~
                    "      apply congrArg₂ Value.add\n" ~
                    "      · qsym_collect_casts\n        qsym_collect_pairing\n" ~
                    "      · apply congrArg₂ Value.mul\n        · rfl\n        · qsym_collect_casts\n          qsym_collect_pairing\n" ~
                    "    rw [← he, hm]\n    qsym_collect_pairing\n";
            code ~= "  have hs : Distribution.massValue " ~ success ~ " = some " ~ u ~ " := by\n" ~
                "    rw [sourceSound γ ξ ρ]\n    unfold answer\n    qsym_stat " ~ surviving ~ "\n";
            if (report.relation == "BooleanProjection") {
                code ~= "  have ht : Distribution.massValue (Distribution.weightValue\n" ~
                    "      (some fun x : Bool => some (if x then 1 else 0)) " ~ success ~ ") = some " ~ m ~ " := by\n" ~
                    "    rw [sourceSound γ ξ ρ]\n    unfold answer\n";
                if (weights)
                    code ~= "    refine Distribution.measurement_unit (hv.trans hm) ?_ ?_\n" ~
                        "    · qsym_stat " ~ moment ~ "\n    · qsym_collect_casts\n      qsym_collect_pairing\n";
                else code ~= "    qsym_stat " ~ moment ~ "\n";
            }
            if (absent)
                code ~= "  have empty : Distribution.TotalEq " ~ success ~ " displayed := by\n" ~
                    "    rw [sourceSound γ ξ ρ] at hs ⊢\n    unfold answer displayed\n" ~ linear ~
                    "    refine Distribution.NullProjection." ~
                    (outcomeType(result,checked) == result.bindings.scalarType(Sort.real_) ? "real" : "finish") ~
                    " ?_ hs\n" ~ report.tactic ~ "\n";
            code ~= "  intro f\n";
            if (!unnormalized)
                code ~= "  have hz : Distribution.massValue " ~ input.run ~ " = some " ~ z ~ " := by\n" ~
                    "    rw [sourceSound γ ξ ρ]\n    unfold answer\n    qsym_stat " ~ evidence ~ "\n" ~
                    "  rw [Distribution.normalizeAgainst, hz, Option.some_bind, if_neg (by norm_num),\n" ~
                    "    Distribution.integrate_scaleValue]\n";
            auto pairing = absent ? "" : report.relation == "UnitProjection" ?
                "subsingleton_pairing () _ _ hs f" : "bool_pairing _ _ _ hs ht f";
            if (absent && unnormalized) code ~= "  exact empty f\n#qsym_check_axioms reported\n";
            else code ~= (absent ? "  rw [empty f]\n" : "  rw [Distribution." ~ pairing ~ "]\n") ~
                "  unfold displayed\n" ~
                (weights ? "  change (TrueWeight.answer γ).evalDirect ξ ρ = some m at hm\n  rw [hm, hn]\n" : "") ~
                "  qsym_collect_pairing\n#qsym_check_axioms reported\n";
        }
        if (report.relation == "ZeroEvidence") {
            enforce(!unnormalized && !expectation && r.evidence.zero, "invalid conditioning proof");
            code ~= "\ntheorem reported" ~ args ~ " :\n    Distribution.massValue " ~ input.run ~
                " = some 0 ∧\n    Distribution.normalizeAgainst " ~ input.run ~ " " ~ success ~
                " = displayed ∧ errorProbability = 1 := by\n" ~
                "  have h : Distribution.massValue " ~ input.run ~ " = some 0 := by\n" ~
                "    rw [sourceSound γ ξ ρ]\n    unfold answer\n    qsym_stat " ~ evidence ~ "\n" ~
                "  exact ⟨h, Distribution.normalizeAgainst_zero _ h, rfl⟩\n#qsym_check_axioms reported\n";
        }
        if (point) {
            auto relation = scaled ? (unnormalized ? "ViewEq " : "ViewNormalized ") ~
                "(Distribution.lawView (Distribution.lawView id)) " : unnormalized ? "TotalEq " : "Normalized ";
            auto shown = checked ? "(Distribution.withFailure (displayed γ ξ ρ) errorProbability)" : "(displayed γ ξ ρ)";
            code ~= "\ntheorem reported" ~ args ~ " : Distribution." ~ relation ~ input.run ~ " " ~ shown ~
                " := by\n  rw [sourceSound γ ξ ρ]\n";
            if (checked) {
                code ~= "  have hm : Distribution.massValue (" ~ eval ~ ") = some 1 := by\n" ~
                    "    unfold answer\n    qsym_stat " ~ evidence ~ "\n";
                auto choice = unnormalized ? ".2" : ".1";
                if (!scaled) code ~= "  exact (Distribution.checkedPoint (x := " ~ value ~ ") hm)" ~ choice ~ "\n";
                else code ~= "  have hw : (UnitScale.answer γ).evalDirect ξ ρ = some (1 : ℝ) := by\n" ~
                    "    unfold UnitScale.answer\n    qsym_collect_casts <;> norm_num\n" ~
                    "  exact (Distribution.checkedLawPoint hm (Distribution.view_unit_scale " ~
                    value ~ " hw))" ~ choice ~ "\n";
            } else if (unnormalized)
                code ~= "  intro f\n  rfl\n";
            else
                code ~= "  change Distribution.Normalized _ (" ~ eval ~ ")\n" ~
                    "  apply Distribution.normalized_self_of_unit\n" ~
                    "  unfold answer\n  qsym_stat " ~ evidence ~ "\n";
            code ~= "#qsym_check_axioms reported\n";
        }
        if (symbolic) {
            auto relation = unnormalized ? "RawIntegral" : "ConditionalMean";
            code ~= "\ntheorem expected" ~ args ~ " :\n    ∃ v : ℝ, average γ ξ ρ = some v ∧\n" ~
                "      Distribution." ~ relation ~ " " ~ success ~ " (" ~ law.score ~ ") v := by\n" ~
                "  have hd : Binding.definedValue (average γ ξ ρ) = some true := " ~ domain ~ "\n" ~
                "  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (Option.some.inj hd)\n" ~
                "  refine ⟨v, hv, ?_⟩\n  rw [sourceSound γ ξ ρ]\n  unfold answer\n" ~
                "  have hs : _ = average γ ξ ρ := " ~ division ~ "\n";
            if (unnormalized)
                code ~= "  apply Distribution.rawIntegral_of_mass\n" ~
                    "  refine Distribution.measurement_unit (hs.trans hv) ?_ ?_\n";
            else
                code ~= "  refine Distribution.mean_of_measurement " ~ u ~ " (hs.trans hv) ?_ ?_ ?_ (by norm_num)\n" ~
                    "  · qsym_stat " ~ surviving ~ "\n";
            code ~= "  · qsym_stat " ~ moment ~ "\n  · qsym_collect_casts\n    qsym_collect_pairing\n" ~
                "#qsym_check_axioms expected\n";
        } else if (projections.length) {
            auto relation = unnormalized ? "RawIntegral" : "ConditionalMean";
            code ~= text("\ntheorem expected",args," :\n    ∀ i : Fin ",projections.length,
                ", Distribution.",relation," ",success," (fun x => scores x i) (average i) := by\n",
                "  intro i\n  rw [sourceSound γ ξ ρ]\n  unfold answer average scores\n  fin_cases i\n");
            foreach(i,projection; projections) {
                if (unnormalized) code ~= "  · apply Distribution.rawIntegral_of_mass\n";
                else code ~= "  · refine Distribution.mean_of_masses " ~ u ~ " (" ~ r.moments[i].toString ~
                    ") ?_ ?_ (by norm_num) (by norm_num)\n    · qsym_stat " ~ surviving ~ "\n";
                code ~= "    qsym_stat " ~ projection ~ "\n";
            }
            code ~= "#qsym_check_axioms expected\n";
        } else if(expectation && unnormalized)
            code~="\ntheorem expected" ~ args ~ " :\n    Distribution.RawIntegral " ~
                success ~ " (" ~ law.score ~ ") average := by\n" ~
                "  rw [sourceSound γ ξ ρ]\n  unfold answer average\n" ~
                "  apply Distribution.rawIntegral_of_mass\n  qsym_stat " ~ moment ~ "\n#qsym_check_axioms expected\n";
        else if(expectation)
            code~="\ntheorem expected" ~ args ~ " :\n    Distribution.ConditionalMean " ~
                success ~ " (" ~ law.score ~ ") average := by\n" ~
                "  rw [sourceSound γ ξ ρ]\n  unfold answer average\n" ~
                "  refine Distribution.mean_of_masses " ~ u ~ " (" ~ r.moment.toString ~ ") ?_ ?_ " ~
                (centered ? "(by qsym_factor_positive) (by simp)\n" : "(by norm_num) (by norm_num)\n") ~
                "  · qsym_stat " ~ surviving ~ "\n  · qsym_stat " ~ moment ~ "\n#qsym_check_axioms expected\n";
    }
    code~="end " ~ ns ~ "\n";
    return code;
}
