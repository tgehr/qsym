import QSym.SpecialFunctions

/-!
Integrals over all positive numbers with a known value.
-/
noncomputable section
namespace QSym.Special
open MeasureTheory Set Filter Topology Real

/-- With an exponential function, over all numbers. -/
private theorem line {s : ℝ} (h : 0 < s) (n : ℝ) : ∫ t : ℝ, exp (-(s * cosh t)) * exp (n * t) = 2 * besselK n s := by
  have a (t : ℝ) : cosh (n * |t|) = cosh (n * t) := by
    rw [← cosh_abs, abs_mul, abs_abs, ← abs_mul, cosh_abs]
  have flip : ∫ t : ℝ, exp (-(s * cosh t)) * exp (-n * t) = ∫ t : ℝ, exp (-(s * cosh t)) * exp (n * t) := by
    rw [← integral_neg_eq_self (fun t : ℝ => exp (-(s * cosh t)) * exp (n * t))]
    refine integral_congr_ae (.of_forall fun t => ?_)
    dsimp only
    rw [cosh_neg, neg_mul, mul_neg]
  unfold besselK
  rw [← integral_comp_abs (f := fun t : ℝ => exp (-(s * cosh t)) * cosh (n * t))]
  have : ∫ t : ℝ, exp (-(s * cosh |t|)) * cosh (n * |t|) = ((∫ t : ℝ, exp (-(s * cosh t)) * exp (n * t)) + ∫ t : ℝ, exp (-(s * cosh t)) * exp (-n * t)) / 2 := by
    rw [← integral_add (besselK_decays h _) (besselK_decays h _), ← integral_div]
    refine integral_congr_ae (.of_forall fun t => ?_)
    dsimp only
    rw [a, cosh_abs, cosh_eq (n * t), neg_mul]; ring
  rw [this, flip]; ring

/-- An integral over the positive numbers, with `x^p = √(b/a)·exp t`. -/
theorem besselK_scale {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {p : ℕ} (hp : p ≠ 0) (n : ℝ) :
    IntegrableOn (fun x : ℝ => (x ^ p) ^ n * x⁻¹ * exp (-(a * x ^ p + b / x ^ p))) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), (x ^ p) ^ n * x⁻¹ * exp (-(a * x ^ p + b / x ^ p)) = 2 / p * √(b / a) ^ n * besselK n (2 * √(a * b)) := by
  have p0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp
  set r := √(b / a) with hr
  have r0 : 0 < r := sqrt_pos.2 (div_pos hb ha)
  let f : ℝ → ℝ := fun t => exp ((t + log r) / p)
  have fp (t : ℝ) : f t ^ p = exp t * r := by
    show exp _ ^ p = _
    rw [← exp_nat_mul, mul_div_cancel₀ _ p0, exp_add, exp_log r0]
  have d (t : ℝ) : HasDerivAt f (f t * (1 / p)) t := (((hasDerivAt_id t).add_const (log r)).div_const (p : ℝ)).exp
  have inj : InjOn f univ := fun x _ y _ e => by
    have := exp_injective e
    rw [div_left_inj' p0] at this
    linarith
  have img : f '' univ = Ioi 0 := by
    refine Subset.antisymm (by rintro _ ⟨t, -, rfl⟩; exact exp_pos _) fun x (hx : 0 < x) => ⟨p * log x - log r, trivial, ?_⟩
    show exp ((p * log x - log r + log r) / p) = x
    rw [sub_add_cancel, mul_div_cancel_left₀ _ p0, exp_log hx]
  have s0 : 0 < 2 * √(a * b) := by positivity
  have ar : a * r = √(a * b) := by
    rw [hr, sqrt_div hb.le, sqrt_mul ha.le, ← mul_div_assoc, div_eq_iff (sqrt_pos.2 ha).ne', mul_right_comm, mul_self_sqrt ha.le]
  have br : b / r = √(a * b) := by
    rw [hr, sqrt_div hb.le, sqrt_mul ha.le, div_div_eq_mul_div, div_eq_iff (sqrt_pos.2 hb).ne', mul_assoc, mul_self_sqrt hb.le, mul_comm]
  have pull (t : ℝ) : |f t * (1 / p)| • ((f t ^ p) ^ n * (f t)⁻¹ * exp (-(a * f t ^ p + b / f t ^ p))) = 1 / p * r ^ n * (exp (-(2 * √(a * b) * cosh t)) * exp (n * t)) := by
    have f0 : 0 < f t := exp_pos _
    have e : a * f t ^ p + b / f t ^ p = 2 * √(a * b) * cosh t := by
      rw [fp, mul_left_comm, ar, div_mul_eq_div_div_swap, br, cosh_eq, exp_neg]; ring
    rw [e, fp, abs_of_pos (by positivity), smul_eq_mul, mul_rpow (exp_pos t).le r0.le, ← exp_mul, mul_comm t n]
    field_simp; ring
  have i := (besselK_decays s0 n).const_mul (1 / p * r ^ n)
  rw [← img]
  constructor
  · refine (integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ (fun t _ => (d t).hasDerivWithinAt) inj _).2 ?_
    simp only [pull]; exact i.integrableOn
  · rw [integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ (fun t _ => (d t).hasDerivWithinAt) inj]
    simp only [pull]
    rw [setIntegral_univ, integral_const_mul, line s0]; ring
#qsym_check_axioms besselK_scale

end QSym.Special
