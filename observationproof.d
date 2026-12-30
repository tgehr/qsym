module qsym.observationproof;

import qsym.functional : FunctionSyntax, FunctionResult;
import qsym.ir : Arena;
import qsym.longterm : inParts;
import qsym.readable : readableLean;
import qsym.report : ObservedTerms, Report;
import qsym.productmean : averageDefinition, meanCertificate;
import qsym.realterm : Closed;
import std.conv : text;
import std.exception : enforce;
import std.string : endsWith, startsWith;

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

/// The theorems on a law from terms about the evaluated answer. A closed
/// finite law is evaluated once, and every observation is a computation on
/// its data. Elsewhere `probe` is the reduction that the terms refer to.
private string lawTheorems(ref Report report, string args, ref SourceEmbedding input, bool checked,
                           bool unnormalized, bool expectation, bool failureQuery, bool cumulative, string probe = null, string coefficients = null) {
    import std.string : replace;
    auto law = report.law, finite = report.finite;
    bool evaluated = finite !is null, empty = !unnormalized && law.mass == "0";
    // The probe of a law of laws reads the input of the reduction.
    bool ofInput = report.probe !is null && report.probe.flatInput;
    auto carrier = checked ? "(Distribution.D " ~ law.leanType ~ ")" : law.leanType;
    auto displayed = report.support !is null && report.support.evidence !is null ? "(displayed γ ξ ρ)" :
        report.symbolicLaw ? "(displayed ξ)" : "displayed";
    // A frontend can relate its model to the answer on tests only.
    string proved(string name, string delegate(string) @safe claim, string embedding, string proof) {
        import std.algorithm.searching : canFind;
        enforce(proof.length,"no proof of an observation: " ~ name);
        proof = proof.replace("@probe@",probe).replace("@coefficients@",coefficients);
        auto claimed = "(P := fun (d : Option (Distribution.D " ~ carrier ~ ")) => " ~ claim("d") ~ ")\n      ";
        auto known = "Known.transport " ~ claimed;
        bool exactValue = evaluated ? !finite.tested : report.terms.value.length != 0;
        if (name != "reported" && proof.canFind(ObservedTerms.reported)) return proof;
        if (input.probes) return embedding ~ " (" ~ (exactValue ? known ~ "(evaluated γ ξ ρ) " : "") ~ proof ~ ")";
        if (!evaluated && report.terms.program) return "Known.reported " ~ claimed ~ proof ~ "\n      (sourceSound γ ξ ρ) rfl";
        return known ~ (exactValue ? "((sourceSound γ ξ ρ).trans (evaluated γ ξ ρ))" : ofInput ? "(translation γ ξ ρ)" : "(sourceSound γ ξ ρ)") ~
            "\n      " ~ proof;
    }
    string theorem(string name, string delegate(string) @safe claim, string embedding, string proof,
                   string rest = "", bool onSource = false) {
        auto term = onSource && proof.length ? proof : proved(name,claim,embedding,proof);
        return "\ntheorem " ~ name ~ args ~ " :\n    " ~ claim(input.run) ~
            (rest.length ? rest ~ " :=\n  ⟨" ~ term ~ ", rfl, rfl⟩" : " :=\n  " ~ term) ~
            "\n#qsym_check_axioms " ~ name ~ "\n";
    }
    // The failure share can depend on parameters of the program.
    bool symbolic = report.leanError.length != 0;
    auto failure = symbolic ? "(errorProbability ξ)" : "errorProbability";
    // There are other statements where a program has parameters.
    auto claims = evaluated ? null : report.terms;
    string stated(string claim, string d) {
        return claim.replace("@d@",d).replace("@law@",displayed).replace("@p@",failure).replace("@mean@","(average ξ)");
    }
    // Parametric observations state the failure share inside the
    // relation and take the successful law itself as the last argument.
    import std.algorithm.searching : startsWith;
    auto parametric = report.relation.startsWith("Parametric.Observed ");
    auto shown = empty ? "Distribution.zeroValue" :
        checked && !parametric ? "(Distribution.withFailure " ~ displayed ~ " " ~ failure ~ ")" : displayed;
    auto code = evaluated ? finite.declarations : report.terms.definitions;
    if (!evaluated && report.terms.evaluation.length) {
        enum answer = "((answer γ).evalDirect ξ ρ)";
        auto claim = report.terms.claim.length ? report.terms.claim.replace("@answer@",answer) : answer ~ " = " ~ report.terms.value;
        code ~= "\ntheorem evaluated" ~ args ~ " :\n    " ~ claim ~ " :=\n  " ~ report.terms.evaluation ~ "\n#qsym_check_axioms evaluated\n";
    }
    if (claims !is null && claims.valid.length) args ~= "\n    (valid : " ~ claims.valid ~ ")";
    // A relation for the tests that the law integrates.
    bool countable = report.relation == "CountableEq" || report.relation == "CountableNormalized";
    if (report.relation != "Mean") code ~= theorem("reported",(d) => claims !is null && claims.lawClaim.length ? stated(claims.lawClaim,d) :
            "Distribution." ~ report.relation ~ " " ~ d ~ " " ~ shown,
        countable ? "Distribution." ~ report.relation ~ ".source ((sourceSound γ ξ ρ).total (fun _ => rfl))" :
        "(sourceSound γ ξ ρ)." ~ (unnormalized || empty ? "total" : "normalized"),evaluated ? finite.law : report.terms.law,
        empty ? " ∧\n    " ~ displayed ~ " = Distribution.zeroValue ∧ errorProbability = 1" : "");
    auto unit = evaluated ? null : report.terms.unit;
    if (unit.length) {
        code ~= "\ntheorem conserved" ~ args ~ " : Distribution.massValue " ~ input.run ~ " = some 1 :=\n" ~
            "  (reported γ ξ ρ).mass.trans " ~ unit ~ "\n#qsym_check_axioms conserved\n";
    }
    if (symbolic && checked) code ~= theorem("reportedError",(d) => claims.failureClaim.length ? stated(claims.failureClaim,d) :
        "Distribution." ~ (unnormalized ? "FailureMass " : "FailureShare ") ~ d ~ " (Distribution.bindValue " ~ d ~ " (some some)) " ~ failure,null,report.terms.failure);
    // Without markers the whole mass succeeds. A proof derived from
    // conserved or reported already refers to input.run. Transporting it
    // from the evaluated answer a second time would require a false rfl.
    if (failureQuery && !checked) {
        bool derived = !evaluated && !report.terms.failure.length;
        code ~= theorem("reportedError",(d) => claims !is null && claims.failureClaim.length ? stated(claims.failureClaim,d) :
            "Distribution." ~ (unnormalized ? "FailureMass " : "FailureShare ") ~ d ~ " " ~ d ~ " " ~ failure,null,evaluated ? finite.failure : report.terms.failure.length ? report.terms.failure :
            unit.length ? "(Distribution.Reported." ~ (unnormalized ? "wholeMass (conserved γ ξ ρ) zero_le_one)" : "wholeShare (conserved γ ξ ρ))") :
            empty ? "(Distribution.Reported.allFailure (reported γ ξ ρ).1)" :
            unnormalized ? null : "(Distribution.Reported.noFailure (reported γ ξ ρ))", "", derived);
    }
    if (cumulative && report.lowerRay.proof.length) {
        auto ray = report.lowerRay;
        auto relation = "Distribution." ~ (ray.conditioned ? "ConditionalMean " : "RawIntegral ");
        if (law.componentMeans.length == 2) {
            enum orthant = "Distribution.Cylinder.Orthant.";
            string claim(string d) {
                auto value = "(" ~ ray.lean ~ " x y)";
                if (checked && ray.conditioned) return orthant ~ "Share " ~ d ~ " x y " ~ value;
                auto sourceLaw = checked ? "(Distribution.bindValue " ~ d ~ " (some some))" : d;
                return relation ~ sourceLaw ~ " (" ~ orthant ~ "test x y) " ~ value;
            }
            code ~= "\ntheorem cumulative" ~ args ~ " (x y : ℝ) :\n    " ~ claim(input.run) ~ " :=\n  " ~
                proved("cumulative",&claim,null,"(" ~ ray.proof ~ ")") ~ "\n#qsym_check_axioms cumulative\n";
        } else code ~= "\ntheorem cumulative" ~ args ~ " (t : ℝ) :\n    " ~ relation ~ (checked ? "(Distribution.bindValue " ~ input.run ~ " (some some))" : input.run) ~
            " (fun x => if (x:ℝ) ≤ t then 1 else 0)\n      (" ~ ray.lean ~ " t) :=\n  " ~
            proved("cumulative",(d) => relation ~ (checked ? "(Distribution.bindValue " ~ d ~ " (some some))" : d) ~ " (fun x => if (x:ℝ) ≤ t then 1 else 0) (" ~ ray.lean ~ " t)",
                "((sourceSound γ ξ ρ).sample some)." ~ (ray.conditioned ? "expect" : "raw"),ray.proof) ~ "\n#qsym_check_axioms cumulative\n";
    }
    if (expectation && report.rowLength.length) {
        auto relation = unnormalized ? "RawIntegral" : "ConditionalMean";
        string claim(string d) {
            // The row producer knows the coordinate projection and any parameter guards.
            if (claims !is null && claims.meanClaim.length) return stated(claims.meanClaim,d);
            auto target = checked ? "(Distribution.bindValue " ~ d ~ " (some some))" : d;
            return "∀ i : Fin " ~ report.rowLength ~ ", Distribution." ~ relation ~ " " ~ target ~
                " (" ~ law.score ~ " i.val) (average ξ i)";
        }
        code ~= theorem("expected",&claim,null,report.terms.mean);
    } else if (expectation) {
        auto rows = law.componentMeans.length != 0;
        auto success = (string d) => checked ? "(Distribution.bindValue " ~ d ~ " (some some))" : d;
        auto average = report.leanMean.length ? "(average ξ)" : "average";
        auto claim(string relation) {
            // The mean is that of the results, where the parameters are valid.
            return (string d) => claims !is null && claims.meanClaim.length ? stated(claims.meanClaim,d) : (symbolic && !unnormalized ? failure ~ " = 0 →\n    " : "") ~ (rows ?
                text("∀ i : Fin ",law.componentMeans.length,", Distribution.",relation," ",success(d)," (fun x => scores x i) (",average," i)") :
                "Distribution." ~ relation ~ " " ~ success(d) ~ " (" ~ law.score ~ ") " ~ average);
        }
        auto embedding = "((sourceSound γ ξ ρ).sample some)." ~ (unnormalized ? "raw" : "expect"), mean = evaluated ? finite.mean : report.terms.mean;
        if (unnormalized && unit.length) {
            // The integral over a law of mass one is its mean.
            auto conditional = claim("ConditionalMean");
            code ~= "\ntheorem expected" ~ args ~ " :\n    " ~ claim("RawIntegral")(input.run) ~ " :=\n  " ~ (rows ? "fun i => " : "") ~
                "Distribution.ConditionalMean.unit (" ~ (rows ? "(" : "") ~ "show " ~ conditional(input.run) ~ " from\n  " ~
                proved("expected",conditional,embedding,mean) ~ (rows ? ") i" : "") ~ ") (conserved γ ξ ρ)\n#qsym_check_axioms expected\n";
        } else code ~= theorem("expected",claim(unnormalized ? "RawIntegral" : "ConditionalMean"),embedding,mean);
    }
    return code;
}

/// Export the binding reduction and terminal observation in one auditable
/// file. Without a frontend the source is the original typed qsym syntax.
string observationCertificate(Arena arena, ref FunctionSyntax syntax, FunctionResult result,
                              Report report, bool expectation, SourceEmbedding input = SourceEmbedding.init,
                              bool checked = false, bool unnormalized = false, bool failureQuery = false, ProjectedObservation* directQuery = null,
                              bool cumulative = false) {
    enforce(!expectation || report.composition !is null || report.rowLength.length || report.provesMean || (report.readings !is null || report.relation == "CheckedChoice") && report.law.mean.length,"no certified conditional mean available");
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
          "attribute [local semireducible] Rat.add Rat.mul Rat.sub Rat.inv\nset_option linter.all false\nset_option maxRecDepth 8192\nset_option maxHeartbeats 8000000\n\n" ~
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
    auto image = report.probe is null ? null : report.probe.image;
    if (image !is null)
        code ~= endpointFor("Prior",image.prior) ~ endpointFor("ReturnMap",image.map);
    if (report.relation == "UnitDensity" || report.relation == "Mixture" || image !is null)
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
    else if (report.relation == "JointDensity" || jointMarked)
        code ~= "\nnoncomputable def displayed : (" ~ law.leanType ~ ") → ℝ :=\n  " ~ law.literal ~ "\n";
    else if(law.literal.length)
        code~=(report.readableLaw ? "\nopen scoped QSym.Readable in" : "") ~
            "\nnoncomputable def displayed" ~ (report.symbolicLaw ? " (ξ : Env)" : "") ~
            " : Option (Distribution.D " ~ law.leanType ~ ") :=\n  " ~ law.literal ~ "\n";
    if (report.readings !is null && report.readings.integralOnly)
        enforce(expectation && unnormalized && !checked && !failureQuery, "a raw integral cannot certify the total mass");
    auto missing = report.terms !is null && report.terms.partially ? "Option " : "";
    auto event = report.relation == "GuardedEvent";
    if (event) {
        import qsym.eventlaw : eventDefinitions;
        code ~= eventDefinitions(report.readings.guardedEvent,args,expectation,cumulative,&endpointFor);
    } else if(report.readings !is null && !report.readings.integralOnly ||
       law.literal.length && report.relation != "Factored" && (checked || failureQuery || !unnormalized && law.mass=="0"))
        code ~= report.leanError.length ?
            "noncomputable def errorProbability (ξ : Env) : " ~ missing ~ "ℝ := " ~ report.leanError ~ "\n" :
            "noncomputable def errorProbability : ℝ := " ~ (law.leanError.length ? law.leanError : law.error) ~ "\n";
    bool symbolic = expectation && report.readings !is null && report.readings.symbolic;
    if (symbolic) {
        code ~= endpointFor("Average",report.readings.division.output);
        code ~= "\nnoncomputable def average" ~ args ~ " : Option ℝ := (Average.answer γ).evalDirect ξ ρ\n";
    } else if (expectation && checkedLaw !is null) {
        code ~= endpointFor("Average",checkedLaw.integral.output) ~
            "\nnoncomputable def average" ~ args ~ " : Option ℝ :=\n" ~
            "  if (Test.answer γ).evalDirect ξ ρ = some true then (Average.answer γ).evalDirect ξ ρ else some 0\n";
    } else if (expectation && report.terms !is null && report.terms.averageType.length) {
        code ~= "\nnoncomputable def average (ξ : Env) : " ~ report.terms.averageType ~ " :=\n  " ~ report.leanMean ~ "\n";
    } else if (expectation && report.composition !is null) {
        code ~= "\nnoncomputable def average (ξ : Env) : " ~ report.composition.averageType ~ " :=\n  " ~
            report.composition.average ~ "\n";
    } else if (expectation && report.rowLength == "0" && !report.leanMean.length) {
        code ~= "\nnoncomputable def average : Fin 0 → ℝ := Fin.elim0\n";
    } else if (expectation && report.rowLength.length) {
        code ~= "\nnoncomputable def average (ξ : Env) : Fin " ~ report.rowLength ~ " → ℝ :=\n" ~
            "  fun i => " ~ report.leanMean ~ " i.val\n";
    } else if(expectation && !event) code~=averageDefinition(law,report.leanMean,missing.length != 0);
    code~="\nend " ~ ns ~ "\n\n/- qsym reduction steps -/\n" ~ certificate[header.length..$];
    import qsym.binding : BindingResult;
    // The outputs of the reductions in readable form, where a proof refers to them.
    string[string] readable;
    enum readableMark = "--@readable ";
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
        readable[name] = "namespace QSym." ~ name ~ "\n" ~ term.definition ~ term.witness ~ "end QSym." ~ name ~ "\n";
        code ~= readableMark ~ name ~ "\n";
        if (direct || name == "Retained" || name == "Positive" || name == "Projection" || name == "Replay" || name == "Rows" || name == "Product" || name == "Reweight" || name == "Coefficients" || name == "Probe" || name == "DefinedTest" || name == "AverageDomain" || name == "Divide" || name == "Complement") return sound;
        return sound ~ " " ~ name ~ ".answer_eq " ~ name ~ ".answer";
    }
    import qsym.statisticsproof : Reading, StatisticsProofs;
    // A reduction of a closed value, for the proofs that are terms. The text
    // that `replay` returns has the arguments of the tactic qsym_stat.
    Reading reading(string replayed, BindingResult reduction) {
        import std.string : indexOf;
        auto names = replayed.indexOf(".answer_eq ");
        if (names >= 0) foreach_reverse (i; 0 .. names) if (replayed[i] == ' ') { replayed = replayed[0 .. i]; break; }
        return Reading(replayed,reduction.output);
    }
    auto proofs = StatisticsProofs(arena,result,args,input.run,checked,unnormalized);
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
            if (obs.terms !is null) {
                code ~= "\nattribute [local semireducible] Rat.add Rat.mul Rat.sub Rat.inv\n" ~ obs.terms.definitions ~ "\ntheorem observed" ~ args ~ " : Distribution." ~ obs.relation ~ " ((Marginal.answer γ).evalDirect ξ ρ) factor :=\n  " ~
                    obs.terms.own(obs.relation,"factor") ~ "\n#qsym_check_axioms observed\n" ~
                    "theorem marginal (ξ : Env) : Distribution." ~ obs.relation ~ " (live ξ) factor := fun f hf hb =>\n" ~
                    "  (projected Binding.Globals.choose ξ (fun {_} _ => none) f).trans (observed Binding.Globals.choose ξ (fun {_} _ => none) f hf hb)\n#qsym_check_axioms marginal\n";
            } else code ~= "theorem marginal (ξ : Env) : Distribution." ~ obs.relation ~ " (live ξ) factor := by\n" ~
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
        auto none = proofs.massAs(reading(outside,report.support.outside),"0");
        enforce(none.length,"no mass outside of a point");
        auto proof = "(Distribution.PointRow.normalized _ _ _ " ~ report.support.point ~ " " ~
            Closed.equal(report.support.point,report.support.shown) ~ " (fun _ => " ~ report.tactic ~ ") " ~ none ~ " " ~ positive ~ ")";
        if (rawPoint) proof = "(Distribution.Normalized.recover " ~ proof ~ " " ~ replay("Retained",*report.support.evidence) ~ ")";
        report.terms = new ObservedTerms(proof);
    }
    string linear, densityMass, checkedMean, probeSound, coefficientSound, scoredLaw;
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
        probeSound = replay("Probe",report.probe.trace);
    } else if (report.probe !is null) {
        auto probe = report.probe;
        probeSound = replay("Probe",probe.trace);
        linear = "  have probeProof : _ = (Probe.answer γ).evalDirect ξ ρ := " ~ probeSound ~ "\n";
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
            import std.string : replace;
            auto scoreArgs = "_ (fun _ => rfl) @factors@";
            if (proof.offset != BoundTerm.init) {
                auto pole = replay("Pole",proof.exceptional,true);
                auto marker = replay("Marker",proof.marker,true);
                code ~= endpointFor("QSym.RawRows",proof.originalRows) ~ endpointFor("QSym.PoleOffset",proof.offset) ~
                    endpointFor("QSym.PoleWeight",proof.markerWeight);
                lemma = "scored_except";
                scoreArgs = "((RawRows.answer γ).evalDirect ξ ρ) ((PoleOffset.answer γ).evalDirect ξ ρ) " ~
                    "⟨_,rfl⟩ ((PoleWeight.answer γ).evalDirect ξ ρ) ⟨_,rfl⟩ (fun _ => rfl) @factors@ " ~
                    "((" ~ pole ~ ").trans (" ~ marker ~ ").symm)";
            }
            scoredLaw = "(Distribution." ~ lemma ~ " (d := (answer γ).evalDirect ξ ρ) " ~
                probeSound ~ " " ~ send ~ "\n      (((Weight.answer γ).evalDirect ξ ρ).getD (fun _ => none)) " ~
                scoreArgs.replace("@factors@","((" ~ rows ~ ").trans (" ~ product ~ ").symm)") ~ ")";
            if (checked) scoredLaw = "(Distribution.scored_markers " ~ scoredLaw ~ ")";
        } else if (probe.polynomial.length) {
            auto carrier = checked ? "Distribution.D " ~ law.leanType : law.leanType;
            linear ~= "  have scoreValues (f : " ~ carrier ~ " → ℝ) :\n" ~
                "      ((Probe.answer γ).evalDirect ξ ρ).bind (fun g => g (fun x => some (f x))) =\n" ~
                "      some (Distribution.Bernstein.value " ~ probe.polynomial ~ ") := by\n" ~
                "    qsym_bernstein Probe.answer\n";
        } else if (probe.arguments.length || image !is null) coefficientSound = replay("Coefficients",probe.coefficients);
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
    if (report.relation == "Projected.Conditional")
        linear ~= "  refine ⟨(" ~ r.evidence.toString ~ " : ℝ), by norm_num, ?_, ?_⟩\n  · qsym_stat " ~ evidence ~ "\n";
    if (report.relation == "ConditionalVariance.Marked") {
        auto totalMass = proofs.massAs(reading(evidence,r.total),"1");
        auto okMass = proofs.massAs(reading(surviving,r.success),law.successMass);
        auto balance = Closed.equal("1 - (" ~ law.error ~ ")",law.successMass);
        enforce(totalMass.length && okMass.length,"the masses of a checked conditional draw");
        report.terms.law = "(Distribution.ConditionalVariance.marked " ~ totalMass ~
            "\n      " ~ okMass ~ " " ~ balance ~ "\n      " ~ report.terms.law ~ ")";
    }
    string constantProof;
    if (constant !is null) {
        auto massProof = replay("SourceMass",constant.evidence);
        auto defined = replay("PointMass",constant.defined);
        auto inputExpr = "((InputLaw.answer γ).evalDirect ξ ρ)";
        auto scaledPoint = constant.scale != BoundTerm.init;
        auto original = scaledPoint ? "(Distribution.scaleValue ((UnitScale.answer γ).evalDirect ξ ρ) " ~ value ~ ")" : value;
        // The mass of the source, the unit mass of the point, its scale one.
        auto hm = proofs.massAs(reading(massProof,constant.evidence),law.mass), positive = proofs.positive(law.mass);
        auto hx = proofs.massAs(reading(defined,constant.defined),"1");
        auto hw = scaledPoint ? proofs.closed(constant.scale,"1") : "hw";
        enforce(hm.length && positive.length && hx.length && hw.length,"the masses of a constant point");
        import qsym.ir : Sort;
        auto b = result.bindings;
        auto ty = b.type(b.at(law.coordinates[0].value));
        // A real-valued bind may use the graph representation. This bridge
        // holds for every total test, including one vanishing at the point.
        bool graph = constant.predicate != BoundTerm.init;
        string body;
        if (constant.rows.length) {
            bool conditional = checked && !unnormalized && law.mass != "1";
            auto rule = conditional ? "checkedConditional" : checked ? "checkedCommon" : "common";
            body = "(Distribution.TestsAt." ~ rule ~ " (a := " ~ inputExpr ~ ") (x := " ~ value ~ ") " ~
                hm ~ (checked && !conditional ? " " : " " ~ positive ~ " ") ~ hx ~ " (fun _ hpoint => " ~ constant.rows ~ "))" ~
                (conditional ? "" : unnormalized ? ".2" : ".1");
        } else {
            auto lemma = graph ? "constantPushforward (p := (Domain.answer γ).evalDirect ξ ρ)" : "constantPoint";
            body = "(Distribution." ~ lemma ~ " (d := " ~ inputExpr ~ ") (x := " ~ original ~ ") (y := " ~ value ~ ") " ~
                (nestedPoint ? "(Distribution.lawView id)" : "id") ~ " " ~ hm ~ " " ~ positive ~ " " ~ hx ~ " " ~
                (scaledPoint ? "(Distribution.view_unit_scale _ " ~ hw ~ ")" : "rfl");
            if (graph) body ~= ty == b.scalarType(Sort.real_) ?
                " (Distribution.GraphFibre.realPushforward_total _ _)" : " (fun _ => rfl)";
            body ~= ")" ~ (unnormalized ? ".2" : ".1");
            if (!graph && ty == b.scalarType(Sort.real_))
                body = "(Distribution." ~ (unnormalized ? "transfer_raw" : "transfer_normalized") ~
                    " (Distribution.GraphFibre.realBind_total " ~ inputExpr ~
                    " (some fun _ => Distribution.diracValue " ~ value ~ ")) " ~ body ~ ")";
        }
        constantProof = "(" ~ body ~ ")";
    }

    string guardProof;
    if (guard !is null) {
        auto hp = replay("DefinedTest",guard.domain);
        auto hm = replay("AtomMass",guard.mass);
        auto unit = proofs.massAs(reading(hm,guard.mass),"1");
        enforce(unit.length,"the unit mass of a guarded point");
        guardProof = "(Distribution.guarded_unit _ " ~ live ~ " _ " ~ hp ~ " " ~ unit ~ ")." ~ (unnormalized ? "2" : "1");
    }
    string reweighted;
    if (normalizedScore) reweighted = replay("Reweight",report.probe.continuous.normalized);
    if (report.restriction !is null) {
        enforce((!checked || report.restriction.changes.length) && !expectation && !failureQuery, "expected a measure query");
        reweighted = replay("Reweight",report.restriction.weighted);
        if (report.restriction.mass.output != BoundTerm.init)
            densityMass = replay("SourceMass",report.restriction.mass);
    }
    auto directProof = directQuery is null ? "" : replay("Projection",directQuery.query.reduction);
    auto eval="(answer γ).evalDirect ξ ρ";
    code~="\nnamespace " ~ ns ~ "\n" ~ input.openNames ~ "open scoped Distribution\nset_option maxRecDepth 8192\nset_option maxHeartbeats 8000000\n" ~
        // There is a measurable space for a tuple of rows.
        (report.relation.endsWith("ImageEq") || report.relation.endsWith("ImageNormalized") ? "set_option synthInstance.maxSize 2048\n" : "") ~
          "attribute [local semireducible] Rat.add Rat.mul Rat.sub Rat.inv\n" ~ endpoint.witness ~ "\n" ~
          "theorem translation" ~ args ~ " :\n    " ~
          (input.probes ? "ProbeEq " ~ input.run ~ " ((" : input.run ~ " = (") ~ "BindingCertificate.t" ~
          text(result.reduction.input.id) ~ " γ).evalDirect ξ ρ" ~ (input.probes ? ")" : "") ~
          " := " ~ input.translationProof ~ "\n\n" ~
          "theorem sourceSound" ~ args ~ " :\n    " ~
          (input.probes ? "ProbeEq " ~ input.run ~ " (" ~ eval ~ ")" : input.run ~ " = " ~ eval) ~
          " :=\n  (translation γ ξ ρ).trans (" ~ (input.probes ? "ProbeEq.of_eq (" : "") ~
          "((BindingCertificate.reduction γ).soundDirect ξ ρ).trans\n    " ~
          "(congrArg (Binding.Expr.evalDirect ξ ρ) (answer_eq γ).symm)" ~ (input.probes ? "))" : ")") ~ "\n" ~
          "#qsym_check_axioms sourceSound\n" ~ eventResult;
    if (directQuery !is null) {
        import qsym.formatquery : Query;
        auto name = directQuery.kind == Query.mean ? "expected" :
            directQuery.kind == Query.error ? "reportedError" : "reported";
        auto rendered = "(Displayed.answer γ).evalDirect ξ ρ";
        code ~= "\ntheorem " ~ name ~ args ~ " :\n    (" ~
            directQuery.specification(result,input.run,checked,unnormalized) ~
            ") = " ~ (spline.value.length ? "some (cumulativeValue ξ)" : rendered);
        if (spline.value.length && !spline.term.length)
            code ~= " := by\n  rw [translation γ ξ ρ]\n  refine Eq.trans (b := " ~ rendered ~ ") " ~ directProof ~ " ?_\n" ~
                    "  unfold Displayed.answer cumulativeValue\n  qsym_cdf_eval\n" ~ spline.proof ~ "\n";
        else {
            auto type = result.bindings.leanType(result.bindings.type(result.reduction.input));
            if (spline.term.length) {
                directProof = "(Eq.trans (b := " ~ rendered ~ ") " ~ directProof ~ "\n      " ~ spline.term ~ ")";
                rendered = "some (cumulativeValue ξ)";
            }
            code ~= " :=\n  Known.transport (P := fun (v : Option (" ~ type ~ " : Binding.Ty).denote) => (" ~
                directQuery.specification(result,"v",checked,unnormalized) ~ ") = " ~ rendered ~ ")\n    " ~
                "(translation γ ξ ρ) " ~ directProof ~ "\n";
        }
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
        auto proof = scoredLaw;
        if (!unnormalized) {
            auto total = report.probe.continuous.mass;
            auto mass = proofs.massAs(reading(densityMass,total),law.mass), positive = proofs.positive(law.mass);
            enforce(mass.length && positive.length,"the mass of a density");
            if (normalizedScore) {
                // The reciprocal of the mass stands under the integral, masked by its domain.
                auto z = "((DensityMass.answer γ).evalDirect ξ ρ)";
                proof = "(Distribution." ~ (checked ? "normalize_marked_weight" : "normalize_scored_weight") ~
                    " (q := Value.mask (Value.nonzero " ~ z ~ ") (Value.inv " ~ z ~ "))" ~
                    " (w := (((Weight.answer γ).evalDirect ξ ρ).getD (fun _ => none))) (" ~ law.mass ~ ") " ~ positive ~
                    "\n      (Distribution.mask_inverse " ~ positive ~ " " ~ proofs.closed(total.output,law.mass) ~ ")\n      " ~
                    mass ~ "\n      " ~ proof ~ ")";
                proof = "(Known.transport (P := fun (s : Option (Distribution.D ℝ)) => Distribution.Normalized ((answer γ).evalDirect ξ ρ) " ~
                    (checked ? "(Distribution.tagSuccess s)" : "s") ~ ")\n      " ~ reweighted ~ ".symm\n      " ~ proof ~ ")";
            } else proof = "(Distribution." ~ (checked ? "normalize_markers" : "normalize_scored") ~ " (z := " ~ law.mass ~ ") " ~
                positive ~ " " ~ mass ~ "\n      " ~ proof ~ ")";
        }
        code ~= proofs.theorem("reported",(d) => "Distribution." ~ (unnormalized ? "TotalEq " : "Normalized ") ~ d ~ " " ~ target,proof);
    }
    if (report.restriction !is null) {
        auto kept = report.restriction;
        string mass, positive, proof;
        if (densityMass.length) {
            mass = proofs.massAs(reading(densityMass,kept.mass),law.mass);
            positive = unnormalized ? "-" : proofs.positive(law.mass);
            enforce(mass.length && positive.length,"the mass of a restricted law");
        }
        auto rows = report.tactic;
        if (kept.prefix) {
            foreach (i; 0 .. kept.prefix) {
                auto move = kept.changes.length ? kept.changes[i] : "step";
                proof ~= text("(Distribution.Retained.",move," fun x",i," => ");
            }
            proof ~= (kept.changes.length ? "Distribution.Retained.extract rfl " : "Distribution.Retained.finish _ ") ~ rows;
            foreach (i; 0 .. kept.prefix) proof ~= ")";
            proof = !unnormalized ? "(Distribution.Retained.normalize (" ~ law.mass ~ ") " ~ positive ~ " " ~ proofs.reciprocal(law.mass) ~ " " ~
                mass ~ "\n      " ~ proof ~ ")" : "(Distribution.Retained.raw (" ~ law.mass ~ ") " ~ mass ~ "\n      " ~ proof ~ ")";
        } else if (!unnormalized) {
            auto inverse = kept.symbolicMass ? "(Distribution.mask_inverse " ~ positive ~ " " ~ proofs.closed(kept.mass.output,law.mass) ~ ")" :
                proofs.reciprocal(law.mass);
            proof = "(Distribution.TestsAt.normalized_filter (" ~ law.mass ~ ") " ~ positive ~ " " ~ inverse ~ " " ~ mass ~
                " (fun _ => " ~ rows ~ "))";
        } else if (mass.length) proof = "(Distribution.TestsAt.filter ⟨" ~ law.mass ~ ", " ~ mass ~ "⟩ (fun _ => " ~ rows ~ "))";
        else proof = "(Distribution.SupportedAt.filter _ _ (fun _ => " ~ rows ~ "))";
        auto type = result.bindings.leanType(result.bindings.type(kept.weighted.output));
        auto relation = "Distribution." ~ (unnormalized ? "TotalEq " : "Normalized ");
        proof = "(Known.transport (P := fun (s : Option (" ~ type ~ " : Binding.Ty).denote) => " ~ relation ~ "((answer γ).evalDirect ξ ρ) s)\n      " ~
            reweighted ~ ".symm\n      " ~ proof ~ ")";
        // Compare substituted masks structurally. Expanding their partial
        // casts and real comparisons can exhaust the elaboration budget.
        if (kept.changes.length)
            code ~= "\nattribute [local irreducible] Function1.apply Value.mask Value.and Value.le\n";
        code ~= proofs.theorem("reported",(d) => relation ~ d ~ " (displayed γ ξ ρ)",proof);
    }
    if (constant !is null) {
        auto relation = report.relation ~ (nestedPoint ? " (Distribution.lawView id)" : "");
        auto shown = checked ? "(Distribution.withFailure (displayed γ ξ ρ) 0)" : "(displayed γ ξ ρ)";
        code ~= proofs.theorem("reported",(d) => "Distribution." ~ relation ~ " " ~ d ~ " " ~ shown,constantProof);
    }
    if (guard !is null) {
        auto shown = "(displayed γ ξ ρ)";
        auto lawClaim = (string d) => unnormalized ? "TotalEq " ~ d ~ " " ~ shown :
            "Normalized " ~ d ~ " " ~ shown ~ " ∨ Distribution.TotalEq " ~ d ~
            " Distribution.zeroValue ∧ " ~ shown ~ " = Distribution.zeroValue";
        auto claim = (string d) => "(Distribution." ~ lawClaim(d) ~ ") ∧\n    Distribution." ~
            (unnormalized ? "FailureMass " : "FailureShare ") ~ d ~ " " ~ d ~ " (errorProbability γ ξ ρ)";
        code ~= proofs.theorem("reported",claim,guardProof);
    }
    auto massProjection = absent || report.relation == "BooleanProjection" || report.relation == "UnitProjection";
    if (report.relation == "Factored") {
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
    } else if (report.finite !is null) {
        code ~= lawTheorems(report,args,input,checked,unnormalized,expectation,failureQuery,cumulative);
    } else if (report.terms !is null) {
        code ~= lawTheorems(report,args,input,checked,unnormalized,expectation,failureQuery,cumulative,probeSound,coefficientSound);
    } else if(law.literal.length && report.relation != "ZeroEvidence" && !massProjection) {
        enforce(report.tactic.length,"no proof of an observation");
        bool emptyResult = !unnormalized && law.mass=="0";
        auto start = report.probe !is null && report.probe.flatInput
            ? "  rw [translation γ ξ ρ]" ~ (emptyResult ? "" : "\n  unfold")
            : "  rw [sourceSound γ ξ ρ]\n  unfold answer";
        code ~= report.definitions;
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
        if (cumulative && report.lowerRay.tactic.length) {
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
            if (unnormalized) {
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
    if (image !is null) {
        auto draws = "((Prior.answer γ).evalDirect ξ ρ)";
        auto map = "((ReturnMap.answer γ).evalDirect ξ ρ)";
        auto values = draws ~ " (displayed γ ξ ρ) ";
        auto coeff = image.slope ~ " " ~ image.shift;
        auto mass = proofs.massAs(reading(evidence,r.total),"1");
        enforce(mass.length,"the prior has unit mass");
        code ~= "\nprivate theorem imageSound" ~ args ~ " :\n    Distribution.UnitImage " ~
            "((answer γ).evalDirect ξ ρ) " ~ values ~ coeff ~ " :=\n" ~
            "  Distribution.UnitImage.of ((answer γ).evalDirect ξ ρ) " ~ values ~ map ~ " " ~ coeff ~ "\n" ~
            "    " ~ image.affine ~ "\n    " ~ mass ~ "\n    " ~ probeSound ~ "\n    " ~ image.tagged ~
            "\n    " ~ coefficientSound ~ "\n    " ~ image.projected ~ "\n";
        code ~= proofs.theorem("reported",(d) => "Distribution.Normalized " ~ d ~
            " (Distribution.tagSuccess (displayed γ ξ ρ))","(imageSound γ ξ ρ).law");
        code ~= proofs.theorem("reportedError",(d) => "Distribution.FailureShare " ~
            d ~ " " ~ proofs.success(d) ~ " errorProbability","(imageSound γ ξ ρ).failure");
        if (expectation) {
            auto priorMean = proofs.massAs(reading(moment,r.integral),r.moment.toString);
            enforce(priorMean.length,"the prior has a finite mean");
            code ~= proofs.theorem("expected",(d) => "Distribution.ConditionalMean " ~
                proofs.success(d) ~ " id average","((imageSound γ ξ ρ).mean " ~ priorMean ~ " " ~ image.average ~ ")");
        }
    } else if (r !is null) {
        import qsym.collected : outcomeType;
        import qsym.ir : Sort;
        // The binding language uses the real chart when joining measures
        // of reals. The certificate must replay the same projection.
        auto bind=checked && outcomeType(result,true)==result.bindings.scalarType(Sort.real_) ?
            "Distribution.GraphFibre.realBindValue" : "Distribution.bindValue";
        auto success=checked ? "(" ~ bind ~ " " ~ input.run ~ " (some some))" : input.run;
        auto z="(" ~ r.evidence.toString ~ ")", u="(" ~ r.surviving.toString ~ ")";
        if (report.relation == "CenteredMean") z = u = "(" ~ law.mass ~ ")";
        auto all = Reading.init, succeeded = Reading.init;
        if (!r.integralOnly) {
            all = reading(evidence,r.total);
            succeeded = reading(surviving,r.marked ? r.success : r.total);
            auto shares = proofs.theorem("reportedError",(d) => "Distribution." ~ (unnormalized ? "FailureMass " : "FailureShare ") ~
                d ~ " " ~ proofs.success(d) ~ " errorProbability",proofs.failures(all,succeeded,law.error));
            enforce(shares.length,"the failures of a law");
            code ~= shares;
        }
        auto conditioned = (string d) => unnormalized ? proofs.success(d) :
            "(Distribution.normalizeAgainst " ~ d ~ " " ~ proofs.success(d) ~ ")";
        // The mass of the law, and that of the part where it succeeds.
        auto mass = r.integralOnly ? null : proofs.massAs(all,z), positive = proofs.positive(z);
        auto survived = r.integralOnly ? null : proofs.massAs(succeeded,u);
        if (report.relation == "Mixture") {
            auto conditions = unnormalized ? "" : mass ~ " " ~ positive ~ " " ~
                Closed.equal(z ~ "⁻¹","(" ~ r.evidence.inverse.toString ~ ")") ~ "\n      ";
            code ~= proofs.theorem("reported",(d) => "Distribution.TotalEq " ~ conditioned(d) ~ " (displayed γ ξ ρ)",
                "(Distribution.Reported.Spread." ~ (unnormalized ? "raw" : "normalized") ~ (checked ? "_live " : " ") ~ conditions ~ report.tactic ~ ")");
        }
        if (report.relation == "UnitDensity") {
            auto target = checked ? "(Distribution.tagSuccess (displayed γ ξ ρ))" : "(displayed γ ξ ρ)";
            code ~= proofs.theorem("reported",(d) => "Distribution.Normalized " ~ d ~ " " ~ target,
                "(Distribution.Reported.unitLaw " ~ proofs.massAs(all,"1") ~ " " ~ report.tactic ~ ")");
        }
        if (absent) {
            import std.string : replace;
            auto empty = "(Distribution.NullProjection." ~
                (outcomeType(result,checked) == result.bindings.scalarType(Sort.real_) ? "real " : "finish ") ~
                report.tactic.replace("@probe@",probeSound) ~ " " ~ proofs.massAs(succeeded,"0") ~ ")";
            code ~= proofs.theorem("reported",(d) => "Distribution.TotalEq " ~ conditioned(d) ~ " displayed",
                unnormalized ? empty : "(Distribution.Reported.noSuccess " ~ mass ~ " " ~ positive ~ " " ~ empty ~ ")");
        } else if (weights) {
            // The weight of true is the moment, and that of false its complement.
            auto b = result.bindings, factors = b.node(r.division.input), sum = b.node(report.complement.input);
            code ~= proofs.theorem("reported",(d) => "Distribution.TotalEq " ~ conditioned(d) ~ " (displayed γ ξ ρ)",
                "(Distribution.Reported.complemented" ~ (unnormalized ? "" : r.evidence.one ? "_unit " ~ mass : "_normalized " ~ mass ~ " " ~ positive) ~
                " " ~ survived ~ "\n      " ~ proofs.truths(reading(moment,r.integral)) ~ " " ~ proofs.closed(b.at(factors.b),"1") ~ " " ~ division ~ " " ~ domain ~ "\n      " ~
                proofs.closed(b.at(sum.a),u) ~ " " ~ proofs.closed(b.at(b.node(b.at(sum.b)).b),"-1") ~ " " ~ other ~ ")");
        } else if (massProjection) {
            auto boolean = report.relation == "BooleanProjection";
            auto projected = proofs.theorem("reported",(d) => "Distribution.TotalEq " ~ conditioned(d) ~ " displayed",
                proofs.projection(law,all,succeeded,boolean ? reading(moment,r.integral) : Reading.init,boolean));
            enforce(projected.length,"a projection on masses");
            code ~= projected;
        }
        if (report.relation == "ZeroEvidence") {
            enforce(!unnormalized && !expectation && r.evidence.zero, "invalid conditioning proof");
            code ~= proofs.theorem("reported",(d) => "Distribution.massValue " ~ d ~ " = some 0 ∧\n    " ~
                "Distribution.normalizeAgainst " ~ d ~ " " ~ proofs.success(d) ~ " = displayed ∧ errorProbability = 1",
                "(Distribution.Reported.noEvidence _ " ~ proofs.massAs(all,"0") ~ ")");
        }
        if (point) {
            auto relation = scaled ? (unnormalized ? "ViewEq " : "ViewNormalized ") ~
                "(Distribution.lawView (Distribution.lawView id)) " : unnormalized ? "TotalEq " : "Normalized ";
            auto shown = checked ? "(Distribution.withFailure (displayed γ ξ ρ) errorProbability)" : "(displayed γ ξ ρ)";
            // The point keeps its value, and its unit mass says that it is defined.
            auto unit = proofs.massAs(all,"1"), scale = scaled ? proofs.closed(
                result.bindings.at(result.bindings.node(report.taggedPayload).a),"1") : null;
            auto proof = !checked ? unnormalized ? "(fun _ => rfl)" : "(Distribution.normalized_self_of_unit " ~ unit ~ ")" :
                "(" ~ (scaled ? "Distribution.checkedLawPoint " ~ unit ~ " (Distribution.view_unit_scale " ~ value ~ " " ~ scale ~ ")" :
                    "Distribution.checkedPoint (x := " ~ value ~ ") " ~ unit) ~ ")" ~ (unnormalized ? ".2" : ".1");
            enforce(!checked && unnormalized || unit.length && (!scaled || scale.length),"a point of unit mass");
            code ~= proofs.theorem("reported",(d) => "Distribution." ~ relation ~ d ~ " " ~ shown,proof);
        }
        string averages;
        auto relationOf = unnormalized ? "RawIntegral" : "ConditionalMean";
        if (symbolic) {
            auto b = result.bindings;
            averages = proofs.theorem("expected",(d) => "∃ v : ℝ, average γ ξ ρ = some v ∧\n      Distribution." ~ relationOf ~
                " " ~ proofs.success(d) ~ " (" ~ law.score ~ ") v",
                proofs.definedMean(succeeded,reading(moment,r.integral),reading(domain,r.domain),reading(division,r.division),
                    b.at(b.node(r.division.input).b)));
        } else if (projections.length) {
            Reading[] moments;
            foreach (k, projection; projections) moments ~= reading(projection,r.projections[k]);
            averages = proofs.theorem("expected",(d) => text("∀ i : Fin ",projections.length,", Distribution.",relationOf," ",
                proofs.success(d)," (fun x => scores x i) (average i)"),proofs.means(succeeded,moments,law.componentMeans));
        } else if (expectation)
            averages = proofs.theorem("expected",(d) => "Distribution." ~ relationOf ~ " " ~ proofs.success(d) ~ " (" ~ law.score ~
                ") average",proofs.mean(succeeded,reading(moment,r.integral),law.mean));
        enforce(!expectation || averages.length,"the mean of a law from its moments");
        code ~= averages;
    }
    code~="end " ~ ns ~ "\n";
    foreach (name, definition; readable) {
        import std.algorithm.searching : canFind;
        import std.string : replace;
        code = code.replace(readableMark ~ name ~ "\n",code.canFind(name ~ ".answer") ? definition : "");
    }
    return inParts(code);
}
