import QSym.Collected
import QSym.AxiomCheck

namespace QSym.ProductTests
open Readable
open scoped Distribution
noncomputable section
attribute [local semireducible] Rat.add Rat.mul Rat.sub Rat.inv
set_option maxHeartbeats 2000000

def mixed : Binding.Expr [] (.distribution (.pair (.scalar .bool) (.vector (.scalar .real) 2))) :=
  (1/3) •ᴰ δ (pair (bool true) (vector (.scalar .real) [natR 5, fracR (-2/3)])) +ᴰ
  (1/6) •ᴰ δ (pair (bool true) (vector (.scalar .real) [real 5, ratR (-2/3)]))

theorem mergeAfterCasts (ξ : Env) (ρ : Binding.Env []) :
    Distribution.Normalized (mixed.evalDirect ξ ρ) (some (δᵐ (true, ![5, -2/3]))) := by
  unfold mixed
  qsym_normalize (1/2)

def checked : Binding.Expr [] (.distribution (.distribution (.vector (.scalar .bool) 2))) :=
  δ (δ (vector (.scalar .bool) [bool true, bool false])) +ᴰ
  δ (zeroD (.vector (.scalar .bool) 2))

theorem checkJointLaw (ξ : Env) (ρ : Binding.Env []) :
    Distribution.Normalized (checked.evalDirect ξ ρ)
      (Distribution.withFailure (some ((1/2) •ᵐ δᵐ (![true, false]))) (1/2)) := by
  unfold checked
  qsym_normalize (2)

-- Evaluating the success payload needs a proof of the logarithm's domain.
-- The reported law also has a failure marker with nonzero weight.
def checkedLog : Binding.Expr [] (.distribution (.distribution (.scalar .real))) :=
  δ (δ (scalar (.logR (.real 3)))) +ᴰ δ (zeroD (.scalar .real))

theorem checkLogWithFailure (ξ : Env) (ρ : Binding.Env []) :
    Distribution.Normalized (checkedLog.evalDirect ξ ρ)
      (Distribution.withFailure (some ((1/2) •ᵐ δᵐ (Real.log 3))) (1/2)) := by
  unfold checkedLog
  qsym_normalize (2)

#qsym_check_axioms checkLogWithFailure
#qsym_check_axioms mergeAfterCasts
#qsym_check_axioms checkJointLaw
end
end QSym.ProductTests
