import QSym.GaussianStudentDefs
import QSym.GaussianQuotient
import QSym.RawObservation
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Student's law with two residual degrees of freedom. Change the
positive squared radius to a radius before applying the general quotient
image. Integrating the resulting column removes the shared variance. -/
noncomputable section
namespace QSym.Distribution.Gaussian.Student
open MeasureTheory Real Set

private def rayleigh (v t : ℝ) :=
  if 0 < t then 2*t * ((2*v)⁻¹ * exp (-(2*v)⁻¹*t^2)) else 0

private theorem rayleigh_measurable (v : ℝ) : Measurable (rayleigh v) := by
  unfold rayleigh
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id) (by fun_prop) measurable_const

private theorem rayleigh_support (v t : ℝ) (ht : t ≤ 0) : rayleigh v t = 0 := by
  rw [rayleigh, if_neg (not_lt.mpr ht)]

private theorem rayleigh_integrable {v : ℝ} (hv : 0 < v) : Integrable (rayleigh v) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 2) (s := 1) (b := (2*v)⁻¹)
    (by norm_num) (by norm_num) (by positivity)
  simp only [rpow_one, rpow_two] at h
  have i := (integrable_indicator_iff measurableSet_Ioi).mpr (h.const_mul (2*(2*v)⁻¹))
  refine i.congr (Filter.Eventually.of_forall fun t => ?_)
  by_cases ht : 0 < t
  · rw [indicator_of_mem (mem_Ioi.mpr ht), rayleigh, if_pos ht]
    ring
  · simp [indicator, ht, rayleigh]

private theorem radius_image (v : ℝ) (f : ℝ → ℝ) :
    (∫ q, radial v q * f (√q)) = ∫ t, rayleigh v t * f t := by
  have left : (∫ q in Ioi (0:ℝ), radial v q * f (√q)) = ∫ q, radial v q * f (√q) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro q hq
    rw [radial, if_neg (mt mem_Ioi.mpr hq), zero_mul]
  have right : (∫ t in Ioi (0:ℝ), rayleigh v t * f t) = ∫ t, rayleigh v t * f t := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    rw [rayleigh, if_neg (mt mem_Ioi.mpr ht), zero_mul]
  rw [← left, ← right, ← integral_comp_rpow_Ioi_of_pos zero_lt_two]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht' := mem_Ioi.mp ht
  rw [rpow_two, sqrt_sq ht'.le, radial, if_pos (sq_pos_of_pos ht'), rayleigh, if_pos ht',
    show (2:ℝ)-1 = 1 by norm_num, rpow_one, smul_eq_mul]
  simp only [mul_assoc]

private theorem three_halves {x : ℝ} (hx : 0 < x) : x ^ ((3:ℝ)/2) = x * √x := by
  rw [show (3:ℝ)/2 = 1+1/2 by norm_num, rpow_add hx, rpow_one, sqrt_eq_rpow]

private theorem kernel_row {v t : ℝ} (ht : 0 < t) (r : ℝ) :
    Ratio.kernel (rayleigh v) (pdf 0 v) (√2) (t,r) =
      (2*(2*v)⁻¹/√2 * (√(2*π*v))⁻¹) *
        (t^2 * exp (-((2*v)⁻¹*(1/2*r^2+1))*t^2)) := by
  have hs := sqrt_pos.2 (show (0:ℝ) < 2 by norm_num)
  have e : -(2*v)⁻¹ * t^2 + -(2*v)⁻¹ * (t / √2 * r)^2 =
      -((2*v)⁻¹*(1/2*r^2+1))*t^2 := by
    rw [mul_pow, div_pow, sq_sqrt zero_le_two]
    ring
  unfold Ratio.kernel
  dsimp
  rw [rayleigh, if_pos ht, pdf, sub_zero, abs_of_pos hs, ← e, exp_add]
  ring

private theorem normalize {v : ℝ} (hv : 0 < v) (r : ℝ) :
    (2*(2*v)⁻¹/√2 * (√(2*π*v))⁻¹) *
      (((2*v)⁻¹*(1/2*r^2+1))^(-((2:ℝ)+1)/2) * (1/2) * Gamma (((2:ℝ)+1)/2)) =
      density r := by
  have h : 0 < (1:ℝ)/2*r^2+1 := by positivity
  have hk : 0 < (2*v)⁻¹ := by positivity
  have hp := pi_pos
  rw [show ((2:ℝ)+1)/2 = 1/2+1 by norm_num, Gamma_add_one (by norm_num : (1:ℝ)/2 ≠ 0),
    Gamma_one_half_eq, show -((2:ℝ)+1)/2 = -(3/2) by norm_num, rpow_neg (mul_pos hk h).le,
    mul_rpow hk.le h.le, three_halves hk, sqrt_inv, density,
    sqrt_mul (show 0 ≤ 2*π by positivity), sqrt_mul zero_le_two v]
  field_simp
  ring_nf

theorem column {v : ℝ} (hv : 0 < v) (r : ℝ) :
    (∫ t, Ratio.kernel (rayleigh v) (pdf 0 v) (√2) (t,r)) = density r := by
  have e : (∫ t in Ioi (0:ℝ), Ratio.kernel (rayleigh v) (pdf 0 v) (√2) (t,r)) =
      ∫ t, Ratio.kernel (rayleigh v) (pdf 0 v) (√2) (t,r) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    simp [Ratio.kernel, rayleigh, mt mem_Ioi.mpr ht]
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2)
    (b := (2*v)⁻¹*(1/2*r^2+1)) two_pos (by norm_num) (by positivity)
  simp only [rpow_two] at h
  rw [← e, ← normalize hv r, ← h, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ ht => kernel_row (mem_Ioi.mp ht) r

theorem density_integrable : Integrable density := by
  have hv : 0 < (1:ℝ) := one_pos
  have hi := Ratio.kernel_integrable (by positivity : √(2:ℝ) ≠ 0)
    (rayleigh_integrable hv) (rayleigh_measurable 1) (rayleigh_support 1)
    (integrable 0 hv) (by unfold pdf; fun_prop)
  exact hi.integral_prod_right.congr (Filter.Eventually.of_forall (column hv))

theorem image {v : ℝ} (hv : 0 < v) (f : ℝ → ℝ) (hm : Measurable f)
    {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C) :
    (∫ q, radial v q * ∫ n, pdf 0 v n * f (√2*n/√q)) = ∫ r, density r * f r := by
  rw [radius_image v (fun t => ∫ n, pdf 0 v n * f (√2*n/t)),
    Ratio.quotient_image (by positivity : √(2:ℝ) ≠ 0)
      (rayleigh_integrable hv) (rayleigh_measurable v) (rayleigh_support v)
      (integrable 0 hv) (by unfold pdf; fun_prop) f hm hb]
  simp_rw [column hv]

private theorem decay (r : ℝ) : ‖density r * r‖ ≤ (1+r^2)⁻¹ := by
  let t := (1:ℝ)/2*r^2+1
  have ht : 0 < t := by unfold t; positivity
  have hp := pi_pos
  have he : density r = 1 / (2*t*(√2*√t)) := by
    unfold density
    rw [three_halves ht, sqrt_mul zero_le_two]
    change (t*√t)⁻¹ * (√2*√π)⁻¹ * (1/2) * √π = _
    field_simp
    ring
  have hr : |r| ≤ √2*√t := by
    rw [← sqrt_mul zero_le_two, ← sqrt_sq_eq_abs]
    apply sqrt_le_sqrt
    unfold t
    linarith
  rw [he, norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs,
    div_mul_eq_mul_div, one_mul, ← one_div, div_le_div_iff₀ (by positivity) (by positivity),
    one_mul, mul_comm |r|]
  exact mul_le_mul (by unfold t; linarith) hr (abs_nonneg _) (by positivity)

/-- Integrability of the first moment on the resulting density. This
does not claim all iterated source sections have a finite first moment. -/
theorem moment_integrable : Integrable (fun r => density r * r) :=
  integrable_inv_one_add_sq.mono' (by apply Measurable.aestronglyMeasurable; unfold density; fun_prop)
    (Filter.Eventually.of_forall decay)

theorem moment : (∫ r, density r * r) = 0 := by
  apply eq_zero_of_neg_eq
  simpa only [density, neg_sq, mul_neg, integral_neg] using
    integral_neg_eq_self (fun r => density r * r) volume

theorem lawFirst : RawIntegral (Convolution.law density) (fun r => r) 0 := by
  change partialIntegral volume (fun r => some (density r * r)) = some 0
  rw [Convolution.partial_of_integrable moment_integrable, moment]

#qsym_check_axioms image
#qsym_check_axioms density_integrable
#qsym_check_axioms lawFirst
end QSym.Distribution.Gaussian.Student
