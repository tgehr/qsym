import QSym.DistributionErrorGaussian
import QSym.RefinementBase
import QSym.AxiomCheck

/-! Reduce complementary and reflected terms to the same error-function
basis before collecting a linear combination. All operations are strict. -/
namespace QSym.ErrorFunctionBasis
open Distribution.StepSource

theorem reflect (x y : Option ℝ)
    (hy : y = Value.mul (some (((-1) : Int) : ℝ)) x) :
    Value.Refines (Functions.erfR.apply y)
      (Value.mul (some (((-1) : Int) : ℝ)) (Functions.erfR.apply x)) := by
  subst y
  apply Value.refines_of_eq
  cases x with
  | none => rfl
  | some x =>
    simp [Value.mul, erf_apply, erf_neg]

theorem complement (x : Option ℝ) :
    Value.Refines (Functions.erfcR.apply x)
      (Value.add (some (((1) : Int) : ℝ))
        (Value.mul (some (((-1) : Int) : ℝ)) (Functions.erfR.apply x))) := by
  apply Value.refines_of_eq
  cases x with
  | none => rfl
  | some x =>
    rw [erfc_apply, erf_apply]
    simp [Functions.erfcR, Value.mul, Value.add, sub_eq_add_neg]

#qsym_check_axioms reflect
#qsym_check_axioms complement
end QSym.ErrorFunctionBasis
