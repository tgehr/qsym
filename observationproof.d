module qsym.observationproof;

import qsym.functional : FunctionSyntax, FunctionResult;
import qsym.ir : Arena;
import qsym.readable : readableLean;
import qsym.report : Report;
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
}

/// Export the binding reduction and terminal observation in one auditable
/// file. Without a frontend the source is the original typed qsym syntax.
string observationCertificate(Arena arena, ref FunctionSyntax syntax, FunctionResult result,
                              Report report, bool expectation, SourceEmbedding input = SourceEmbedding.init,
                              bool checked = false, bool unnormalized = false) {
    enforce(!expectation || report.meanTactic.length,"no certified conditional mean available");
    enforce(!unnormalized || !checked,"project checked markers before observing raw outcomes");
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
          "attribute [local semireducible] Rat.add Rat.mul Rat.sub Rat.inv\nset_option linter.unusedVariables false\nset_option maxRecDepth 8192\n\n" ~
          "/- Input semantics -/\n" ~ input.declarations ~
          "\n/- The simplified qsym expression, before any terminal observation. -/\n" ~ endpoint.definition;
    if(law.literal.length)
        code~="\nnoncomputable def displayed : Option (Distribution.D " ~ law.leanType ~ ") :=\n  " ~ law.literal ~ "\n";
    if(law.literal.length && (checked || !unnormalized && law.mass=="0")) code~="noncomputable def errorProbability : ℝ := " ~ law.error ~ "\n";
    if(expectation) code~="noncomputable def average : ℝ := " ~ law.mean ~ "\n";
    code~="\nend " ~ ns ~ "\n\n/- qsym reduction steps -/\n" ~ certificate[header.length..$];
    string linear;
    if(report.probe !is null) {
        import std.string : replace;
        auto proof = result.bindings.exportLean(*report.probe);
        enforce(proof.startsWith(header),"unrecognized probe certificate header");
        proof = proof[header.length..$];
        foreach(prefix; ["BindingScalar","BindingCertificate","BindingRank","Linear","Spectral"])
            proof = proof.replace("QSym." ~ prefix,"QSym.Probe." ~ prefix);
        code ~= "\n/- The observation is a reduction under an arbitrary test. -/\n" ~ proof;
        linear = "  have probeProof := (Probe.BindingCertificate.reduction γ).soundDirect ξ ρ\n";
    }
    auto args=" (γ : Binding.Globals) (ξ : Env) (ρ : Binding.Env [])";
    auto eval="(answer γ).evalDirect ξ ρ";
    code~="\nnamespace " ~ ns ~ "\n" ~ input.openNames ~ "set_option maxRecDepth 8192\nset_option maxHeartbeats 8000000\n" ~
          "attribute [local semireducible] Rat.add Rat.mul Rat.sub Rat.inv\n" ~ endpoint.witness ~ "\n" ~
          "theorem translation" ~ args ~ " :\n    " ~ input.run ~ " = (BindingCertificate.t" ~
          text(result.reduction.input.id) ~ " γ).evalDirect ξ ρ := " ~ input.translationProof ~ "\n\n" ~
          "theorem sourceSound" ~ args ~ " :\n    " ~ input.run ~ " = " ~ eval ~ " := by\n" ~
          "  rw [answer_eq]\n  exact (translation γ ξ ρ).trans ((BindingCertificate.reduction γ).soundDirect ξ ρ)\n" ~
          "#qsym_check_axioms sourceSound\n";
    if(law.literal.length) {
        code~="\ntheorem reported" ~ args ~ " :\n    ";
        if(unnormalized) {
            code~="Distribution.TotalEq " ~ input.run ~ " displayed := by\n" ~
                  "  rw [sourceSound γ ξ ρ]\n  unfold answer displayed\n" ~ linear ~ "  " ~ report.tactic ~ "\n";
        } else if(law.mass=="0") {
            code~="Distribution.TotalEq " ~ input.run ~ " Distribution.zeroValue ∧\n" ~
                  "    displayed = Distribution.zeroValue ∧ errorProbability = 1 := by\n" ~
                  "  refine ⟨?_, rfl, rfl⟩\n  rw [sourceSound γ ξ ρ]\n  unfold answer\n  qsym_collect\n";
        } else {
            auto outLaw=checked?"(Distribution.withFailure displayed errorProbability)":"displayed";
            code~="Distribution." ~ report.relation ~ " " ~ input.run ~ " " ~ outLaw ~ " := by\n" ~
                  "  rw [sourceSound γ ξ ρ]\n  unfold answer displayed" ~ (checked?" errorProbability":"") ~
                  "\n" ~ linear ~ "  " ~ report.tactic ~ "\n";
        }
        code~="#qsym_check_axioms reported\n";
        if(report.massTactic.length)
            code~="\ntheorem conserved" ~ args ~ " : Distribution.massValue (" ~ input.run ~ ") = some 1 := by\n" ~
                  "  rw [(reported γ ξ ρ).mass]\n  unfold displayed\n" ~
                  "  " ~ report.massTactic ~ "\n#qsym_check_axioms conserved\n";
        if(expectation) {
            auto successLaw=checked?"(Distribution.bindValue " ~ input.run ~ " (some some))":input.run;
            code~="\ntheorem expected" ~ args ~ " :\n    Distribution.ConditionalMean " ~
                  successLaw ~ " (" ~ law.score ~ ") average := by\n" ~
                  (report.probe !is null && !checked ? "  unfold average\n  " :
                     "  rw [sourceSound γ ξ ρ]\n  unfold answer average\n" ~ linear ~ "  ") ~ report.meanTactic ~ "\n" ~
                  "#qsym_check_axioms expected\n";
        }
    }
    code~="end " ~ ns ~ "\n";
    return code;
}
