import QSym.UniformLaw
import QSym.DistributionLogPower

/-! Averaging a uniform scale against a truncated log power raises its
degree by one. The endpoint at zero need not be evaluated. -/
noncomputable section
namespace QSym.Distribution.Uniform.Mellin
open MeasureTheory Set

def pdf (n : ℕ) (x : ℝ) : ℝ :=
  if 0 < x ∧ x ≤ 1 then (-Real.log x)^n / n.factorial else 0

def average (f : ℝ → ℝ) (t : ℝ) : ℝ := ∫ y, Uniform.pdf 0 1 y * f (t*y)

theorem measurable (n : ℕ) : Measurable (pdf n) := by
  unfold pdf
  exact Measurable.ite measurableSet_Ioc (by fun_prop) measurable_const

theorem integrable (n : ℕ) : Integrable (pdf n) := by
  have hi := StepSource.intervalIntegrable_log_pow n (le_refl (0 : ℝ)) zero_le_one
  have h := (hi.1.const_mul ((-1 : ℝ)^n)).div_const (n.factorial : ℝ)
  refine ((integrable_indicator_iff measurableSet_Ioc).mpr h).congr ?_
  filter_upwards with x
  by_cases hx : 0 < x ∧ x ≤ 1 <;> simp [indicator, pdf, hx, ← mul_pow]

theorem extend (n : ℕ) {z : ℝ} (hz : 0 < z) :
    (∫ x : ℝ, pdf n x * Uniform.pdf 0 x z) = pdf (n+1) z := by
  let f (x : ℝ) := (-Real.log x)^n / n.factorial * x⁻¹
  have cut (x : ℝ) : pdf n x * Uniform.pdf 0 x z = (Icc z 1).indicator f x := by
    by_cases lo : z ≤ x
    · have pos := hz.trans_le lo
      by_cases hi : x ≤ 1 <;> simp [pdf, Uniform.pdf, f, indicator, lo, hi, pos, hz.le]
    · simp [Uniform.pdf, indicator, lo]
  simp_rw [cut]
  rw [integral_indicator measurableSet_Icc, pdf]
  by_cases hu : z ≤ 1
  · rw [if_pos ⟨hz,hu⟩, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hu]
    let F (x : ℝ) := -((-Real.log x)^(n+1) / (n+1).factorial)
    have deriv (x : ℝ) (hx : x ∈ uIcc z 1) : HasDerivAt F (f x) x := by
      rw [uIcc_of_le hu] at hx
      have h := (hz.trans_le hx.1).ne'
      refine ((((Real.hasDerivAt_log h).neg.pow (n+1)).div_const ((n+1).factorial : ℝ)).neg).congr_deriv ?_
      simp only [Nat.factorial_succ, Nat.add_sub_cancel, Nat.cast_mul, f]
      field_simp
      ring
    have cont : ContinuousOn f (Icc z 1) := by
      intro x hx
      have h := (hz.trans_le hx.1).ne'
      exact ((((Real.continuousAt_log h).neg.pow n).div_const _).mul
        (continuousAt_inv₀ h)).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt deriv (cont.intervalIntegrable_of_Icc hu)]
    simp [F]
  · simp [Icc_eq_empty_of_lt (not_le.mp hu), hu]

private theorem scale {x : ℝ} (hx : 0 < x) (f : ℝ → ℝ) :
    average f x = ∫ z, Uniform.pdf 0 x z * f z := by
  rw [average, Uniform.pairing zero_le_one, Uniform.pairing hx.le,
    intervalIntegral.integral_comp_mul_left f hx.ne']
  simp [smul_eq_mul]

private theorem row_norm {x : ℝ} (hx : 0 < x) :
    (∫ z, ‖Uniform.pdf 0 x z‖) = 1 := by
  have h (z : ℝ) : ‖Uniform.pdf 0 x z‖ = Uniform.pdf 0 x z * 1 := by
    rw [mul_one, Real.norm_eq_abs, abs_of_nonneg]
    exact indicator_nonneg (fun _ _ => inv_nonneg.mpr (sub_nonneg.mpr hx.le)) _
  simp_rw [h]
  rw [Uniform.pairing hx.le, intervalIntegral.integral_const, smul_eq_mul, mul_one,
    inv_mul_cancel₀ (sub_ne_zero.mpr hx.ne')]

/-- An independent uniform multiplier averages each positive scale x
over [0,x]. Interchanging that average with the test integral gives the
next density on every nonzero fibre. -/
theorem product_step (n : ℕ) {f : ℝ → ℝ} (hf : Measurable f) (hb : ∃ C, ∀ x, ‖f x‖ ≤ C) :
    (∫ x, pdf n x * average f x) = ∫ z, pdf (n+1) z * f z := by
  let g (x z : ℝ) := pdf n x * Uniform.pdf 0 x z
  have mg : Measurable (Function.uncurry g) := by
    refine ((measurable n).comp measurable_fst).mul ?_
    change Measurable (fun p : ℝ × ℝ => Uniform.pdf 0 p.1 p.2)
    simp only [Uniform.pdf, indicator, mem_Icc, sub_zero]
    exact Measurable.ite ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)) measurable_fst.inv measurable_const
  have hg : Integrable (Function.uncurry g) (volume.prod volume) := by
    refine (integrable_prod_iff mg.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · exact Filter.Eventually.of_forall fun x => (Uniform.integrable 0 x).const_mul (pdf n x)
    · refine (integrable n).norm.congr (Filter.Eventually.of_forall fun x => ?_)
      simp only [Function.uncurry, g, norm_mul, integral_const_mul]
      by_cases hx : 0 < x
      · rw [row_norm hx, mul_one]
      · simp [pdf, hx]
  let h (x z : ℝ) := g x z * f z
  have hi : Integrable (Function.uncurry h) (volume.prod volume) := by
    obtain ⟨C,hC⟩ := hb
    exact (hg.bdd_mul (hf.comp measurable_snd).aestronglyMeasurable
      ⟨C, fun v => hC v.2⟩).congr (Filter.Eventually.of_forall fun v => mul_comm _ _)
  have changeVar (x : ℝ) : pdf n x * average f x = ∫ z, h x z := by
    by_cases hx : 0 < x
    · rw [scale hx, ← integral_const_mul]
      simp only [h, g, mul_assoc]
    · simp [h, g, pdf, hx]
  simp_rw [changeVar]
  rw [integral_integral_swap (f := h) hi]
  apply integral_congr_ae
  filter_upwards [show ∀ᵐ z : ℝ, z ≠ 0 from by simp [ae_iff]] with z hz
  simp only [h, g, integral_mul_const]
  rcases lt_or_gt_of_ne hz with hz|hz
  · simp [Uniform.pdf, indicator, not_le.mpr hz, pdf, not_lt.mpr hz.le]
  · rw [extend n hz]

#qsym_check_axioms product_step
#qsym_check_axioms integrable
#qsym_check_axioms extend
#qsym_check_axioms measurable
end QSym.Distribution.Uniform.Mellin
