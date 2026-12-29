import QSym.GaussianChi
import QSym.GaussianRadius

/-! Squared radius of a three-dimensional Gaussian. Pair two coordinates
using the planar radial law. Adding the square of the remaining coordinate
gives a constant density along each fibre between the two square roots. -/
noncomputable section
namespace QSym.Distribution.Gaussian.Ratio
open MeasureTheory Real Set

private theorem radialTwo {v : ℝ} (hv : 0 < v) (f : ℝ → ℝ)
    (hm : Measurable f) {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C) :
    (∫ x, pdf 0 v x * ∫ y, pdf 0 v y * f (x^2+y^2)) = ∫ t, Radius.density v t * f t := by
  have ip := integrable 0 hv
  have hi := Radius.test (ip.mul_prod ip)
    (show Measurable (fun p : ℝ × ℝ => p.1^2+p.2^2) by fun_prop) hm ⟨C,hb⟩
  rw [← Radius.polar hv f, Measure.volume_eq_prod, integral_prod _ hi]
  simp only [mul_assoc, integral_const_mul]

/-- A one-dimensional image followed by an independent sum. -/
private theorem shifted {p q : ℝ → ℝ} (hp : Integrable p) (mp : Measurable p)
    (hq : Integrable q) (mq : Measurable q) {g : ℝ → ℝ} (mg : Measurable g)
    (f : ℝ → ℝ) (hm : Measurable f) {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C) :
    (∫ x, p x * ∫ t, q t * f (g x+t)) =
      ∫ z, (∫ x, p x * q (z-g x)) * f z := by
  let w (x z : ℝ) := p x * q (z-g x)
  have mw : Measurable (Function.uncurry w) :=
    (mp.comp measurable_fst).mul (mq.comp (measurable_snd.sub (mg.comp measurable_fst)))
  have iw : Integrable (Function.uncurry w) (volume.prod volume) := by
    refine (integrable_prod_iff mw.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · exact Filter.Eventually.of_forall fun x => (hq.comp_sub_right (g x)).const_mul (p x)
    · refine (hp.norm.mul_const (∫ z, ‖q z‖)).congr (Filter.Eventually.of_forall fun x => ?_)
      simp only [Function.uncurry, w, norm_mul, integral_const_mul]
      rw [integral_sub_right_eq_self (fun z => ‖q z‖) (g x)]
  let k (x z : ℝ) := w x z * f z
  have ik : Integrable (Function.uncurry k) (volume.prod volume) :=
    Radius.test iw measurable_snd hm ⟨C,hb⟩
  have row (x : ℝ) : p x * (∫ t, q t * f (g x+t)) = ∫ z, k x z := by
    rw [← integral_add_left_eq_self (k x) (g x)]
    simp only [k, w, add_sub_cancel_left, mul_assoc, integral_const_mul]
  have col (z : ℝ) : (∫ x, k x z) = (∫ x, p x * q (z-g x)) * f z := by
    unfold k w
    rw [integral_mul_const]
  have eq := integral_integral_swap (f := k) ik
  simp_rw [← row, col] at eq
  exact eq

private theorem column (v q : ℝ) :
    (∫ x, pdf 0 v x * Radius.density v (q-x^2)) = chi v q := by
  let c := (√(2*π*v))⁻¹ * (2*v)⁻¹ * exp (-(2*v)⁻¹*q)
  have point (x : ℝ) : pdf 0 v x * Radius.density v (q-x^2) =
      (Ioo (-√q) (√q)).indicator (fun _ => c) x := by
    have h : x ∈ Ioo (-√q) (√q) ↔ 0 < q-x^2 := by
      rw [mem_Ioo, ← abs_lt, lt_sqrt (abs_nonneg _), sq_abs, sub_pos]
    by_cases hx : 0 < q-x^2
    · rw [indicator_of_mem (h.mpr hx)]
      simp only [Radius.density, ImageDensity.erlang, Bool.false_eq_true, if_false,
        indicator_of_mem (mem_Ioi.mpr hx), Nat.factorial_zero, Nat.cast_one, div_one,
        pow_zero, mul_one, pdf, sub_zero, c]
      rw [mul_mul_mul_comm, ← exp_add, show -(2*v)⁻¹*x^2 + -((2*v)⁻¹*(q-x^2)) =
        -(2*v)⁻¹*q by ring]
    · simp [Radius.density, ImageDensity.erlang, indicator, h, hx]
  simp_rw [point]
  rw [integral_indicator_const _ measurableSet_Ioo, volume_real_Ioo_of_le
    (neg_le_self (sqrt_nonneg _)), smul_eq_mul, chi]
  by_cases hq : 0 < q
  · rw [if_pos hq]
    unfold c
    rw [mul_inv]
    ring
  · rw [if_neg hq, sqrt_eq_zero_of_nonpos (le_of_not_gt hq)]
    ring

theorem radialThree {v : ℝ} (hv : 0 < v) (f : ℝ → ℝ)
    (hm : Measurable f) {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C) :
    (∫ x, pdf 0 v x * ∫ y, pdf 0 v y * ∫ z, pdf 0 v z * f (x^2+y^2+z^2)) =
      ∫ q, chi v q * f q := by
  have row (x : ℝ) : (∫ y, pdf 0 v y * ∫ z, pdf 0 v z * f (x^2+y^2+z^2)) =
      ∫ t, Radius.density v t * f (x^2+t) := by
    simp only [add_assoc]
    exact radialTwo hv (fun t => f (x^2+t)) (hm.comp (measurable_const.add measurable_id))
      (fun _ => hb _)
  have hi : Integrable (Radius.density v) := by
    have h := Radius.mass hv
    change partialIntegral volume (fun x => some (Radius.density v x * 1)) = some 1 at h
    by_contra hn
    simp [partialIntegral, hn] at h
  have mq : Measurable (Radius.density v) := by
    unfold Radius.density ImageDensity.erlang
    exact Measurable.indicator (by fun_prop) measurableSet_Ioi
  simp_rw [row]
  rw [shifted (integrable 0 hv) (by unfold pdf; fun_prop) hi mq
    (show Measurable (fun x : ℝ => x^2) by fun_prop) f hm hb]
  simp_rw [column]

theorem chi_mass {v : ℝ} (hv : 0 < v) : (∫ q, chi v q) = 1 := by
  have eq := radialThree hv (fun _ => 1) measurable_const (fun _ => le_rfl)
  simpa only [mul_one, integral 0 hv] using eq.symm

#qsym_check_axioms radialThree
#qsym_check_axioms chi_mass
end QSym.Distribution.Gaussian.Ratio
