import QSym.RefinementBase
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

namespace QSym.FunctionOrder
open MeasureTheory Set Filter Topology

/-- The complement of the error function vanishes at infinity. -/
theorem erfc_tendsto_atTop : Tendsto Functions.erfcR.value atTop (𝓝 0) := by
  have hi : IntegrableOn (fun t : ℝ => Real.exp (-t ^ 2)) (Ioi 0) volume := by
    have h := (integrable_exp_neg_mul_sq (b := 1) one_pos).integrableOn (s := Ioi (0 : ℝ))
    simpa using h
  have h := intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hi tendsto_id
  have hv : ∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 2) = √Real.pi / 2 := by
    have h1 := integral_gaussian_Ioi 1
    simpa using h1
  rw [hv] at h
  have h2 := (h.const_mul (2 / √Real.pi)).const_sub 1
  have hpi : 2 / √Real.pi * (√Real.pi / 2) = 1 := by
    have hne : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
    field_simp
  rw [hpi, sub_self] at h2
  exact h2

theorem erfc_pos (x : ℝ) : 0 < Functions.erfcR.value x := by
  have anti : StrictAnti Functions.erfcR.value := fun _ _ h => erfc trivial trivial h
  exact lt_of_le_of_lt (anti.antitone.le_of_tendsto erfc_tendsto_atTop (x + 1))
    (anti (lt_add_one x))

end QSym.FunctionOrder

namespace QSym.Value

theorem refines_positive_erfc (x : Option ℝ) :
    Refines (lt (some 0) (Functions.erfcR.apply x)) (some true) := by
  cases x with
  | none => simp [Refines, lt, Function1.apply]
  | some x =>
    have h := FunctionOrder.erfc_pos x
    simp [Refines, lt, Function1.apply, Functions.erfcR] at h ⊢
    simp [h]

end QSym.Value
