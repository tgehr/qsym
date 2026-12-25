import Mathlib.Analysis.SpecialFunctions.Arsinh
import QSym.DistributionErrorGaussian
import QSym.RangeIntegral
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

/-- The function of the order one half is elementary, with `u = sinh (t/2)`. -/
theorem besselK_half (s : ℝ) : besselK (1 / 2) s = √(π / (2 * s)) * exp (-s) := by
  let f : ℝ → ℝ := fun t => sinh (t / 2)
  have d (t : ℝ) : HasDerivAt f (cosh (t / 2) * (1 / 2)) t := ((hasDerivAt_id t).div_const 2).sinh
  have inj : InjOn f (Ioi 0) := fun x _ y _ e => by have := sinh_strictMono.injective e; linarith
  have img : f '' Ioi 0 = Ioi 0 := by
    refine Subset.antisymm (by rintro _ ⟨t, ht, rfl⟩; exact sinh_pos_iff.2 (half_pos ht)) fun y (hy : 0 < y) => ⟨2 * arsinh y, mul_pos two_pos (arsinh_pos_iff.2 hy), ?_⟩
    show sinh (2 * arsinh y / 2) = y
    rw [mul_div_cancel_left₀ _ two_ne_zero, sinh_arsinh]
  have e := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi (fun t _ => (d t).hasDerivWithinAt) inj fun u => 2 * exp (-s) * exp (-(2 * s) * u ^ 2)
  rw [img, integral_const_mul, integral_gaussian_Ioi] at e
  unfold besselK
  rw [show √(π / (2 * s)) * exp (-s) = 2 * exp (-s) * (√(π / (2 * s)) / 2) by ring, e]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  have c : cosh t = 2 * sinh (t / 2) ^ 2 + 1 := by
    have := cosh_two_mul (t / 2)
    rw [mul_div_cancel₀ _ two_ne_zero, cosh_sq] at this; linarith
  show exp (-(s * cosh t)) * cosh (1 / 2 * t) = |cosh (t / 2) * (1 / 2)| • (2 * exp (-s) * exp (-(2 * s) * sinh (t / 2) ^ 2))
  rw [abs_of_pos (mul_pos (cosh_pos _) (by norm_num)), smul_eq_mul, show 1 / 2 * t = t / 2 by ring, mul_assoc 2, ← exp_add, c]
  rw [show -(s * (2 * sinh (t / 2) ^ 2 + 1)) = -s + -(2 * s) * sinh (t / 2) ^ 2 by ring]; ring

/-- Three functions whose orders follow each other. -/
theorem besselK_next (n : ℝ) {s : ℝ} (h : 0 < s) : besselK (n + 1) s = besselK (n - 1) s + 2 * n / s * besselK n s := by
  let f : ℝ → ℝ := fun t => exp (-(s * cosh t)) * sinh (n * t)
  let f' : ℝ → ℝ := fun t => n * (exp (-(s * cosh t)) * cosh (n * t)) - s / 2 * (exp (-(s * cosh t)) * cosh ((n + 1) * t) - exp (-(s * cosh t)) * cosh ((n - 1) * t))
  have d (t : ℝ) : HasDerivAt f (f' t) t := by
    have a := (((hasDerivAt_cosh t).const_mul s).neg.exp).mul (((hasDerivAt_id t).const_mul n).sinh)
    refine a.congr_deriv ?_
    show _ = n * (exp (-(s * cosh t)) * cosh (n * t)) - s / 2 * (exp (-(s * cosh t)) * cosh ((n + 1) * t) - exp (-(s * cosh t)) * cosh ((n - 1) * t))
    rw [show (n + 1) * t = n * t + t by ring, show (n - 1) * t = n * t - t by ring, cosh_add, cosh_sub]
    simp only [id]; ring
  have i' : Integrable f' := ((besselK_integrable h n).const_mul n).sub (((besselK_integrable h (n + 1)).sub (besselK_integrable h (n - 1))).const_mul (s / 2))
  have i : Integrable f := (besselK_integrable h n).mono' (by exact (show Continuous fun t : ℝ => exp (-(s * cosh t)) * sinh (n * t) by fun_prop).aestronglyMeasurable) (.of_forall fun t => by
    rw [norm_mul, norm_of_nonneg (exp_pos _).le]
    refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
    rw [norm_eq_abs, abs_le]
    constructor <;> linarith [cosh_add_sinh (n * t), cosh_sub_sinh (n * t), exp_pos (n * t), exp_pos (-(n * t))])
  have e := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun t _ => d t) i'.integrableOn (tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0) (fun t _ => d t) i'.integrableOn i.integrableOn)
  have z : f 0 = 0 := by show exp _ * sinh (n * 0) = 0; rw [mul_zero, sinh_zero, mul_zero]
  have v : ∫ t in Ioi (0 : ℝ), f' t = n * besselK n s - s / 2 * (besselK (n + 1) s - besselK (n - 1) s) := by
    unfold besselK
    rw [← integral_const_mul, ← integral_sub (besselK_integrable h _).integrableOn (besselK_integrable h _).integrableOn, ← integral_const_mul]
    exact integral_sub ((besselK_integrable h n).const_mul n).integrableOn (((besselK_integrable h (n + 1)).sub (besselK_integrable h (n - 1))).const_mul (s / 2)).integrableOn
  rw [v, z, sub_zero] at e
  field_simp
  linarith

/-- The factors of the elementary functions of the orders `m + 1/2`, which are polynomials in the inverse of `s`. -/
def factor (s : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 1 + s⁻¹)
  | m + 1 => ((factor s m).2, (factor s m).1 + (2 * m + 3) / s * (factor s m).2)

theorem besselK_halves {s : ℝ} (h : 0 < s) : ∀ m : ℕ, besselK (m + 1 / 2) s = √(π / (2 * s)) * exp (-s) * (factor s m).1 ∧ besselK (m + 1 + 1 / 2) s = √(π / (2 * s)) * exp (-s) * (factor s m).2
  | 0 => by
    have a := besselK_half s
    have b := besselK_next (1 / 2) h
    rw [show (1 : ℝ) / 2 - 1 = -(1 / 2) by norm_num, besselK_even, a] at b
    refine ⟨?_, ?_⟩
    · rw [Nat.cast_zero, zero_add, a]; exact (mul_one _).symm
    · rw [Nat.cast_zero, zero_add, add_comm (1 : ℝ), b]
      show _ = √(π / (2 * s)) * exp (-s) * (1 + s⁻¹)
      ring
  | m + 1 => by
    obtain ⟨a, b⟩ := besselK_halves h m
    refine ⟨?_, ?_⟩
    · rw [Nat.cast_add, Nat.cast_one]; exact b
    · have c := besselK_next (m + 1 + 1 / 2) h
      rw [show (m : ℝ) + 1 + 1 / 2 - 1 = m + 1 / 2 by ring, a, b] at c
      rw [Nat.cast_add, Nat.cast_one, show (m : ℝ) + 1 + 1 + 1 / 2 = m + 1 + 1 / 2 + 1 by ring, c]
      show _ = √(π / (2 * s)) * exp (-s) * ((factor s m).1 + (2 * m + 3) / s * (factor s m).2)
      ring

/-- For an order `n + 1/2` of any sign. -/
def order : ℤ → ℕ
  | .ofNat n => n
  | .negSucc n => n

theorem besselK_order {s : ℝ} (h : 0 < s) (n : ℤ) : besselK (n + 1 / 2) s = √(π / (2 * s)) * exp (-s) * (factor s (order n)).1 := by
  match n with
  | .ofNat n => exact (besselK_halves h n).1
  | .negSucc n =>
    show _ = √(π / (2 * s)) * exp (-s) * (factor s n).1
    rw [← (besselK_halves h n).1, ← besselK_even, Int.cast_negSucc]
    congr 1; push_cast; ring

/-- Integrals with orders one half beside a whole number. -/
theorem laplace {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {p : ℕ} (hp : p ≠ 0) (n : ℤ) :
    IntegrableOn (fun x : ℝ => (x ^ p) ^ n * √(x ^ p) * x⁻¹ * exp (-(a * x ^ p + b / x ^ p))) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), (x ^ p) ^ n * √(x ^ p) * x⁻¹ * exp (-(a * x ^ p + b / x ^ p)) =
        √π / (p * √a) * (√b / √a) ^ n * exp (-(2 * (√a * √b))) * (factor (2 * (√a * √b)) (order n)).1 := by
  have a0 : 0 < √a := sqrt_pos.2 ha
  have b0 : 0 < √b := sqrt_pos.2 hb
  have s0 : 0 < 2 * (√a * √b) := by positivity
  have split {x : ℝ} (hx : 0 < x) : x ^ ((n : ℝ) + 1 / 2) = x ^ n * √x := by
    rw [rpow_add hx, rpow_intCast, sqrt_eq_rpow]
  obtain ⟨i, v⟩ := besselK_scale ha hb hp (n + 1 / 2)
  rw [sqrt_mul ha.le, besselK_order s0, split (sqrt_pos.2 (div_pos hb ha))] at v
  have same : EqOn (fun x : ℝ => (x ^ p) ^ ((n : ℝ) + 1 / 2) * x⁻¹ * exp (-(a * x ^ p + b / x ^ p))) (fun x : ℝ => (x ^ p) ^ n * √(x ^ p) * x⁻¹ * exp (-(a * x ^ p + b / x ^ p))) (Ioi 0) :=
    fun x (hx : 0 < x) => by dsimp only; rw [split (pow_pos hx p)]
  refine ⟨i.congr_fun same measurableSet_Ioi, (setIntegral_congr_fun measurableSet_Ioi fun x hx => (same hx).symm).trans (v.trans ?_)⟩
  have p0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp
  have root : √√(b / a) * √(π / (2 * (2 * (√a * √b)))) = √π / √a / 2 := by
    rw [← sqrt_mul (sqrt_nonneg _), eq_div_iff two_ne_zero, ← sqrt_div pi_pos.le, ← sqrt_sq (zero_le_two (α := ℝ)), ← sqrt_mul (by positivity)]
    congr 1
    rw [sqrt_div hb.le, sqrt_sq zero_le_two]; field_simp
    linear_combination (-4 * π * √b) * mul_self_sqrt ha.le
  rw [sqrt_div hb.le, show 2 / (p : ℝ) * ((√b / √a) ^ n * √(√b / √a)) * (√(π / (2 * (2 * (√a * √b)))) * exp (-(2 * (√a * √b))) * (factor (2 * (√a * √b)) (order n)).1) =
    2 / p * (√b / √a) ^ n * (√(√b / √a) * √(π / (2 * (2 * (√a * √b))))) * exp (-(2 * (√a * √b))) * (factor (2 * (√a * √b)) (order n)).1 by ring, ← sqrt_div hb.le, root]
  field_simp; ring
#qsym_check_axioms laplace

/-- With the square of the hyperbolic sine. -/
private theorem besselK_square {s : ℝ} (h : 0 < s) : IntegrableOn (fun t : ℝ => exp (-(2 * s * sinh t ^ 2))) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), exp (-(2 * s * sinh t ^ 2)) = exp s * besselK 0 s / 2 := by
  have e (t : ℝ) : exp (-(2 * s * sinh t ^ 2)) = exp s * (exp (-(s * cosh (2 * t))) * cosh (0 * (2 * t))) := by
    rw [zero_mul, cosh_zero, mul_one, ← exp_add, cosh_two_mul, cosh_sq]; congr 1; ring
  simp only [e]
  have i := (besselK_integrable h 0).integrableOn (s := Ioi 0)
  constructor
  · refine Integrable.const_mul ?_ _
    exact (integrableOn_Ioi_comp_mul_left_iff (fun t => exp (-(s * cosh t)) * cosh (0 * t)) 0 two_pos).2 (by rwa [mul_zero])
  · rw [integral_const_mul, integral_comp_mul_left_Ioi (fun t => exp (-(s * cosh t)) * cosh (0 * t)) 0 two_pos, mul_zero, smul_eq_mul]
    unfold besselK; ring

/-- Beside a root of a quadratic function that has none, as `y = √b·sinh t`. -/
theorem besselK_root {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : IntegrableOn (fun y : ℝ => exp (-(a * y ^ 2)) / √(y ^ 2 + b)) (Ioi 0) ∧
    ∫ y in Ioi (0 : ℝ), exp (-(a * y ^ 2)) / √(y ^ 2 + b) = exp (a * b / 2) * besselK 0 (a * b / 2) / 2 := by
  have r0 : 0 < √b := sqrt_pos.2 hb
  have d (t : ℝ) : HasDerivAt (fun t => √b * sinh t) (√b * cosh t) t := (hasDerivAt_sinh t).const_mul _
  have inj : InjOn (fun t => √b * sinh t) (Ioi 0) := fun x _ y _ e => sinh_strictMono.injective (mul_left_cancel₀ r0.ne' e)
  have img : (fun t => √b * sinh t) '' Ioi 0 = Ioi 0 := by
    refine Subset.antisymm (by rintro _ ⟨t, ht, rfl⟩; exact mul_pos r0 (sinh_pos_iff.2 ht)) fun y (hy : 0 < y) => ⟨arsinh (y / √b), arsinh_pos_iff.2 (div_pos hy r0), ?_⟩
    show √b * sinh (arsinh (y / √b)) = y
    rw [sinh_arsinh, mul_div_cancel₀ _ r0.ne']
  have pull (t : ℝ) : |√b * cosh t| • (exp (-(a * (√b * sinh t) ^ 2)) / √((√b * sinh t) ^ 2 + b)) = exp (-(2 * (a * b / 2) * sinh t ^ 2)) := by
    have c := mul_pos r0 (cosh_pos t)
    have e : (√b * sinh t) ^ 2 + b = (√b * cosh t) ^ 2 := by rw [mul_pow, mul_pow, sq_sqrt hb.le, cosh_sq]; ring
    rw [e, sqrt_sq c.le, abs_of_pos c, smul_eq_mul, mul_div_cancel₀ _ c.ne', mul_pow, sq_sqrt hb.le]; congr 1; ring
  obtain ⟨i, v⟩ := besselK_square (by positivity : 0 < a * b / 2)
  rw [← img]
  constructor
  · refine (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi (fun t _ => (d t).hasDerivWithinAt) inj _).2 ?_
    simp only [pull]; exact i
  · rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi (fun t _ => (d t).hasDerivWithinAt) inj]
    simp only [pull]; exact v

/-- Beside a root of a quadratic function that begins at one of its zeros, as `y = b/2·(cosh t - 1)`. -/
theorem besselK_chord {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : IntegrableOn (fun y : ℝ => exp (-(a * (y ^ 2 + b * y))) / √(y ^ 2 + b * y)) (Ioi 0) ∧
    ∫ y in Ioi (0 : ℝ), exp (-(a * (y ^ 2 + b * y))) / √(y ^ 2 + b * y) = exp (a * b ^ 2 / 8) * besselK 0 (a * b ^ 2 / 8) / 2 := by
  have h0 : 0 < b / 2 := half_pos hb
  have d (t : ℝ) : HasDerivAt (fun t => b / 2 * (cosh t - 1)) (b / 2 * sinh t) t := ((hasDerivAt_cosh t).sub_const 1).const_mul _
  have inj : InjOn (fun t => b / 2 * (cosh t - 1)) (Ioi 0) := fun x hx y hy e =>
    cosh_strictMonoOn.injOn (Ioi_subset_Ici_self hx) (Ioi_subset_Ici_self hy) (sub_left_injective (mul_left_cancel₀ h0.ne' e))
  have img : (fun t => b / 2 * (cosh t - 1)) '' Ioi 0 = Ioi 0 := by
    refine Subset.antisymm (by rintro _ ⟨t, ht, rfl⟩; exact mul_pos h0 (sub_pos.2 (one_lt_cosh.2 (ne_of_gt ht)))) fun y (hy : 0 < y) => ?_
    have q : 0 < (1 + y / (b / 2)) ^ 2 - 1 := by have := div_pos hy h0; nlinarith
    refine ⟨arsinh √((1 + y / (b / 2)) ^ 2 - 1), arsinh_pos_iff.2 (sqrt_pos.2 q), ?_⟩
    show b / 2 * (cosh (arsinh √((1 + y / (b / 2)) ^ 2 - 1)) - 1) = y
    rw [cosh_arsinh, sq_sqrt q.le, add_sub_cancel, sqrt_sq (by positivity), add_sub_cancel_left, mul_div_cancel₀ _ h0.ne']
  have pull (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : |b / 2 * sinh t| • (exp (-(a * ((b / 2 * (cosh t - 1)) ^ 2 + b * (b / 2 * (cosh t - 1))))) / √((b / 2 * (cosh t - 1)) ^ 2 + b * (b / 2 * (cosh t - 1)))) =
      exp (-(2 * (a * b ^ 2 / 8) * sinh t ^ 2)) := by
    have c := mul_pos h0 (sinh_pos_iff.2 ht)
    have e : (b / 2 * (cosh t - 1)) ^ 2 + b * (b / 2 * (cosh t - 1)) = (b / 2 * sinh t) ^ 2 := by rw [mul_pow (b / 2) (sinh t), sinh_sq]; ring
    rw [e, sqrt_sq c.le, abs_of_pos c, smul_eq_mul, mul_div_cancel₀ _ c.ne']; congr 1; ring
  obtain ⟨i, v⟩ := besselK_square (by positivity : 0 < a * b ^ 2 / 8)
  rw [← img]
  constructor
  · refine (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi (fun t _ => (d t).hasDerivWithinAt) inj _).2 ?_
    exact i.congr_fun (fun t ht => (pull t ht).symm) measurableSet_Ioi
  · rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi (fun t _ => (d t).hasDerivWithinAt) inj]
    exact (setIntegral_congr_fun measurableSet_Ioi pull).trans v
#qsym_check_axioms besselK_root
#qsym_check_axioms besselK_chord


/-- A sector under a normal distribution. -/
theorem sector {a : ℝ} (ha : 0 < a) (b : ℝ) : IntegrableOn (fun y : ℝ => exp (-(a * y ^ 2)) * Functions.erfR.value (b * y)) (Ioi 0) ∧
    ∫ y in Ioi (0 : ℝ), exp (-(a * y ^ 2)) * Functions.erfR.value (b * y) = arctan (b / √a) / (√π * √a) := by
  have erf (x : ℝ) : |Functions.erfR.value x| ≤ 1 := Distribution.StepSource.erf_abs_le x
  have d (x : ℝ) : HasDerivAt Functions.erfR.value (2 / √π * exp (-x ^ 2)) x := Distribution.StepSource.erf_hasDerivAt x
  have ce : Continuous Functions.erfR.value := continuous_iff_continuousAt.2 fun x => (d x).continuousAt
  have gauss : Integrable fun y : ℝ => exp (-(a * y ^ 2)) := by simpa only [neg_mul] using integrable_exp_neg_mul_sq ha
  have meas (b : ℝ) : AEStronglyMeasurable (fun y : ℝ => exp (-(a * y ^ 2)) * Functions.erfR.value (b * y)) (volume.restrict (Ioi 0)) :=
    ((by fun_prop : Continuous fun y : ℝ => exp (-(a * y ^ 2))).mul (ce.comp (by fun_prop : Continuous fun y : ℝ => b * y))).aestronglyMeasurable
  have fits (b : ℝ) : IntegrableOn (fun y : ℝ => exp (-(a * y ^ 2)) * Functions.erfR.value (b * y)) (Ioi 0) := gauss.integrableOn.mono' (meas b) (.of_forall fun y => by
    rw [norm_mul, norm_of_nonneg (exp_pos _).le]
    exact mul_le_of_le_one_right (exp_pos _).le (erf _))
  -- A power beside the exponential function.
  have first {c : ℝ} (hc : 0 < c) : Distribution.Range.Integral (fun y : ℝ => y * exp (-(c * y ^ 2))) (Ioi 0) (1 / (2 * c)) := by
    have t := Distribution.Range.antiderivative (lo := some 0) (hi := none) (F := fun y : ℝ => -exp (-(c * y ^ 2)) / (2 * c)) (g := fun y : ℝ => y * exp (-(c * y ^ 2)))
      (fun a b _ hb => by cases hb) (fun y _ => by
        have := (((((hasDerivAt_pow 2 y).const_mul c).neg).exp).neg.div_const (2 * c))
        refine this.congr_deriv ?_
        field_simp; ring) (.inl fun y hy => mul_nonneg (by rw [Distribution.Range.between_above] at hy; exact le_of_lt hy) (exp_pos _).le)
      (A := -1 / (2 * c)) (B := 0) ?_ ?_
    · rw [Distribution.Range.between_above] at t
      rwa [show 0 - -1 / (2 * c) = 1 / (2 * c) by ring] at t
    · have : Continuous fun y : ℝ => -exp (-(c * y ^ 2)) / (2 * c) := by fun_prop
      have := this.tendsto 0
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, neg_zero, exp_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · have : Tendsto (fun y : ℝ => -(c * y ^ 2)) atTop atBot := tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop two_ne_zero).const_mul_atTop hc)
      have := (tendsto_exp_atBot.comp this).neg.div_const (2 * c)
      rw [neg_zero, zero_div] at this
      exact this
  have slope (b : ℝ) : HasDerivAt (fun b => ∫ y in Ioi (0 : ℝ), exp (-(a * y ^ 2)) * Functions.erfR.value (b * y)) (1 / (√π * (a + b ^ 2))) b := by
    have s := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ))) (F := fun b y => exp (-(a * y ^ 2)) * Functions.erfR.value (b * y))
      (F' := fun b y => 2 / √π * (y * exp (-((a + b ^ 2) * y ^ 2)))) (x₀ := b) (bound := fun y => 2 / √π * (y * exp (-(a * y ^ 2)))) one_pos
      (.of_forall fun b => meas b) (fits b) (by fun_prop : Continuous fun y => 2 / √π * (y * exp (-((a + b ^ 2) * y ^ 2)))).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun y (hy : 0 < y) x _ => ?_)) ((first ha).1.const_mul _) (.of_forall fun y x _ => ?_)).2
    · refine s.congr_deriv ?_
      rw [integral_const_mul, (first (by positivity : 0 < a + b ^ 2)).2]; field_simp; ring
    · rw [norm_of_nonneg (by positivity)]
      have := exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg x) : a ≤ a + x ^ 2) (sq_nonneg y)))
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this hy.le) (by positivity)
    · have := ((d (x * y)).comp x ((hasDerivAt_id x).mul_const y)).const_mul (exp (-(a * y ^ 2)))
      refine this.congr_deriv ?_
      show _ = 2 / √π * (y * exp (-((a + x ^ 2) * y ^ 2)))
      rw [show -((a + x ^ 2) * y ^ 2) = -(a * y ^ 2) + -(x * y) ^ 2 by ring, exp_add]; ring
  have r0 : 0 < √a := sqrt_pos.2 ha
  have turn (b : ℝ) : HasDerivAt (fun b => arctan (b / √a) / (√π * √a)) (1 / (√π * (a + b ^ 2))) b := by
    refine (((hasDerivAt_id b).div_const (√a)).arctan.div_const (√π * √a)).congr_deriv ?_
    have : (b / √a) ^ 2 = b ^ 2 / a := by rw [div_pow, sq_sqrt ha.le]
    simp only [id]
    rw [this]
    have h : 0 < a + b ^ 2 := by positivity
    have p0 : √π ≠ 0 := (sqrt_pos.2 pi_pos).ne'
    field_simp
    linear_combination (-(√π * (a + b ^ 2))) * mul_self_sqrt ha.le
  refine ⟨fits b, ?_⟩
  have same := is_const_of_deriv_eq_zero (f := fun b => (∫ y in Ioi (0 : ℝ), exp (-(a * y ^ 2)) * Functions.erfR.value (b * y)) - arctan (b / √a) / (√π * √a))
    (fun b => ((slope b).sub (turn b)).differentiableAt) (fun b => by rw [((slope b).sub (turn b)).deriv, sub_self]) b 0
  have zero : Functions.erfR.value 0 = 0 := by show 2 / √π * (∫ t in (0 : ℝ)..0, exp (-t ^ 2)) = 0; rw [intervalIntegral.integral_same, mul_zero]
  simp only [zero_mul, zero, mul_zero, integral_zero, zero_div, arctan_zero, sub_zero] at same
  exact sub_eq_zero.1 same
#qsym_check_axioms sector

end QSym.Special
