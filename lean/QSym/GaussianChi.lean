import QSym.AxiomCheck
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! The squared radius of three independent centered Gaussian coordinates.
Use the variance of each coordinate as the scale parameter. -/
noncomputable section
namespace QSym.Distribution.Gaussian.Ratio
open Real Set MeasureTheory

def chi (v q : ℝ) :=
  if 0 < q then √q * (√(2*π*v))⁻¹ * v⁻¹ * exp (-(2*v)⁻¹*q) else 0

theorem chi_nonneg {v : ℝ} (hv : 0 < v) (q : ℝ) : 0 ≤ chi v q := by
  unfold chi
  split <;> positivity

theorem chi_measurable (v : ℝ) : Measurable (chi v) := by
  unfold chi
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id) (by fun_prop) measurable_const

theorem chi_integrable {v : ℝ} (hv : 0 < v) : Integrable (chi v) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1/2) (b := (2*v)⁻¹)
    (by norm_num) le_rfl (by positivity)
  simp only [rpow_one, ← sqrt_eq_rpow] at h
  have hi := (integrable_indicator_iff measurableSet_Ioi).mpr
    (h.const_mul ((√(2*π*v))⁻¹ * v⁻¹))
  refine hi.congr (Filter.Eventually.of_forall fun q => ?_)
  by_cases hq : 0 < q <;> simp [indicator, chi, hq]
  ring

#qsym_check_axioms chi_integrable
end QSym.Distribution.Gaussian.Ratio
