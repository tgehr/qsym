import QSym.GaussianQuotientClosed
import QSym.RawObservation

/-! Moments of the quotient law. Weight the two independent factors by
the reciprocal denominator and the numerator score before using Fubini.
These are observations of the resulting probability density. A strict
iterated integral on the original source has different domain obligations. -/
noncomputable section
namespace QSym.Distribution.Gaussian.Ratio
open MeasureTheory Real Set

private theorem reciprocal {v : ℝ} (hv : 0 < v) :
    Integrable (fun q => chi v q / q) ∧ (∫ q, chi v q / q) = v⁻¹ := by
  let b := (2*v)⁻¹
  have hb : 0 < b := by unfold b; positivity
  let g (q : ℝ) := q^(-(1:ℝ)/2) * exp (-b*q)
  let k := (√(2*π*v))⁻¹ * v⁻¹
  have e : (fun q => chi v q / q) = (Ioi 0).indicator (fun q => k * g q) := by
    funext q
    by_cases hq : 0 < q
    · rw [indicator_of_mem (mem_Ioi.mpr hq), chi, if_pos hq]
      unfold k g b
      rw [neg_div, rpow_neg hq.le, ← sqrt_eq_rpow]
      have hs := sqrt_pos.mpr hq
      field_simp
      ring_nf
      rw [sq_sqrt hq.le]
    · simp [indicator, chi, hq]
  rw [e]
  constructor
  · have i := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := -(1:ℝ)/2)
      (by norm_num) le_rfl hb
    simp only [rpow_one] at i
    exact (integrable_indicator_iff measurableSet_Ioi).mpr (i.const_mul k)
  · have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := -(1:ℝ)/2)
      one_pos (by norm_num) hb
    simp only [rpow_one, div_one, mul_one, show -(1:ℝ)/2 + 1 = 1/2 by norm_num,
      Gamma_one_half_eq] at h
    rw [integral_indicator measurableSet_Ioi, integral_const_mul]
    change k * (∫ q in Ioi 0, q^(-(1:ℝ)/2) * exp (-b*q)) = _
    rw [h, rpow_neg hb.le, ← sqrt_eq_rpow]
    unfold k b
    rw [sqrt_inv, inv_inv, show 2*π*v = (2*v)*π by ring, sqrt_mul (by positivity)]
    have hp := pi_pos
    field_simp

private theorem weighted {v c : ℝ} (hv : 0 < v) (hc : c ≠ 0) (k : ℝ → ℝ)
    (hk : Measurable k) (scale : ∀ q r : ℝ, 0 < q → k c * k (q/c*r) = q * k r)
    (hg : Integrable (fun x => pdf 0 v x * k x)) :
    RawIntegral (Convolution.law (density v c)) k
      (k c * (v⁻¹ * ∫ x, pdf 0 v x * k x)) := by
  let p (q : ℝ) := chi v q / q
  let g (x : ℝ) := pdf 0 v x * k x
  have sp (q : ℝ) (hq : q ≤ 0) : p q = 0 := by
    simp [p, chi, not_lt.mpr hq]
  have hi := kernel_integrable hc (reciprocal hv).1 ((chi_measurable v).div measurable_id)
    sp hg ((show Measurable (pdf 0 v) by unfold pdf; fun_prop).mul hk)
  let j := kernel p g c
  have col (r : ℝ) : k c * (∫ q, j (q,r)) = density v c r * k r := by
    rw [← closed hv hc, mixture, ← integral_const_mul, ← integral_mul_const]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun q => ?_
    change k c * (p q * (q / |c| * g (q/c*r))) =
      chi v q * (q / |c| * pdf 0 v (q/c*r)) * k r
    by_cases hq : 0 < q
    · unfold p g
      calc
        _ = chi v q / q * (q / |c| * pdf 0 v (q/c*r)) * (k c * k (q/c*r)) := by ring
        _ = _ := by rw [scale q r hq]; field_simp; ring
    · simp [p, chi, hq]
  have row (q : ℝ) : (∫ r, j (q,r)) = p q * ∫ x, g x := by
    by_cases hq : 0 < q
    · have h := scaled hc hq g (fun _ => 1)
      simp only [mul_one] at h
      simp only [j, kernel]
      rw [integral_const_mul, ← h]
    · simp [j, kernel, sp q (not_lt.mp hq)]
  have i : Integrable (fun r => density v c r * k r) :=
    (hi.integral_prod_right.const_mul (k c)).congr (Filter.Eventually.of_forall col)
  change partialIntegral volume (fun r => some (density v c r * k r)) = _
  rw [Convolution.partial_of_integrable i]
  simp_rw [← col]
  rw [integral_const_mul, ← integral_prod_symm j hi, integral_prod j hi]
  simp_rw [row]
  rw [integral_mul_const, show (∫ q, p q) = v⁻¹ from (reciprocal hv).2]

private theorem gaussianFirst {v : ℝ} (hv : 0 < v) :
    Integrable (fun x => pdf 0 v x * x) := by
  have hi := (integrable_mul_exp_neg_mul_sq (show 0 < (2*v)⁻¹ by positivity)).const_mul
    (√(2*π*v))⁻¹
  exact hi.congr (Filter.Eventually.of_forall fun x => by simp [pdf]; ring)

theorem lawFirst {v c : ℝ} (hv : 0 < v) (hc : c ≠ 0) :
    RawIntegral (Convolution.law (density v c)) (fun r => r) 0 := by
  have m : (∫ x, pdf 0 v x * x) = 0 := by
    apply eq_zero_of_neg_eq
    simpa only [pdf, sub_zero, neg_sq, mul_neg, integral_neg] using
      integral_neg_eq_self (fun x => pdf 0 v x * x) volume
  have e := weighted hv hc (fun x => x) measurable_id (fun q r _ => by field_simp)
    (gaussianFirst hv)
  simpa only [m, mul_zero] using e

private theorem absolute {v : ℝ} (hv : 0 < v) :
    Integrable (fun x => pdf 0 v x * |x|) ∧
    (∫ x, pdf 0 v x * |x|) = 2 * (√(2*π*v))⁻¹ * v := by
  let g (x : ℝ) := pdf 0 v x * |x|
  have i : Integrable g :=
    (gaussianFirst hv).norm.congr (Filter.Eventually.of_forall fun x => by
      dsimp only [g]
      rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ pdf 0 v x by unfold pdf; positivity), Real.norm_eq_abs])
  refine ⟨i,?_⟩
  have left : (∫ x in Iic 0, g x) = ∫ x in Ioi 0, g x := by
    rw [integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio,
      ← integral_neg_eq_self, ← integral_indicator measurableSet_Ioi]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
      simp [g, pdf, indicator])
  have right : (∫ x in Ioi 0, g x) = (√(2*π*v))⁻¹ * v := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1)
      two_pos (by norm_num) (by positivity : 0 < (2*v)⁻¹)
    rw [show -((1:ℝ)+1)/2 = -1 by norm_num, show ((1:ℝ)+1)/2 = 1 by norm_num,
      rpow_neg_one, inv_inv, Gamma_one, mul_one, show 2*v*(1/2) = v by ring] at h
    simp only [rpow_one, rpow_two] at h
    refine Eq.trans ?_ (congrArg ((√(2*π*v))⁻¹ * ·) h)
    dsimp only
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    simp only [g, pdf, sub_zero, abs_of_pos (mem_Ioi.mp hx)]
    ring
  change (∫ x, g x) = _
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0) i.integrableOn i.integrableOn,
    left, right]
  ring

theorem lawAbsFirst {v c : ℝ} (hv : 0 < v) (hc : c ≠ 0) :
    RawIntegral (Convolution.law (density v c)) (fun r => |r|) (2 * |c| / √(2*π*v)) := by
  have e := weighted hv hc (fun x => |x|) (by fun_prop) (fun q r hq => by
    simp only [abs_mul, abs_div, abs_of_pos hq]
    have hp := abs_pos.mpr hc
    field_simp) (absolute hv).1
  rw [(absolute hv).2] at e
  unfold RawIntegral at e ⊢
  refine e.trans (congrArg some ?_)
  field_simp
  ring

#qsym_check_axioms lawFirst
#qsym_check_axioms lawAbsFirst
end QSym.Distribution.Gaussian.Ratio
