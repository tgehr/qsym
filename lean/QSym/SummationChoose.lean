import QSym.Summation
import QSym.Binomial
import QSym.AffineRecurrence

/-! The series of the binomial coefficients C(k+z,z) times the powers r^k. -/
namespace QSym.Summation
open Binding (chooseValue)

/-- A summand of a sum of naturals before the others. -/
theorem front_swapped (a k : Option ℕ) : Functions.addN.apply a k = Functions.addN.apply k a := by
  cases a <;> cases k <;> simp [Function2.apply, Functions.addN, Nat.add_comm]
theorem front_left {a k r b : Option ℕ} (h : a = Functions.addN.apply k r) : Functions.addN.apply a b = Functions.addN.apply k (Functions.addN.apply r b) := by
  subst h; cases k <;> cases r <;> cases b <;> simp [Function2.apply, Functions.addN, Nat.add_assoc]
theorem front_right {a k r b : Option ℕ} (h : b = Functions.addN.apply k r) : Functions.addN.apply a b = Functions.addN.apply k (Functions.addN.apply a r) := by
  subst h; cases a <;> cases k <;> cases r <;> simp [Function2.apply, Functions.addN, Nat.add_left_comm]

/-- The binomial coefficient of a sum with either summand below. -/
theorem choose_turned (k z : Option ℕ) : chooseValue (Functions.addN.apply k z) k = chooseValue (Functions.addN.apply k z) z := by
  cases k <;> cases z <;> simp [chooseValue, Function2.apply, Functions.addN]
  exact Nat.choose_symm_add

section
variable {K : Type} [NormedField K]

theorem choose_hasSum (z : ℕ) {r : K} (hr : ‖r‖ < 1) :
    HasSum (fun k : ℕ => ((k+z).choose z : K) * r^k) ((1-r)⁻¹^(z+1)) := by
  simpa only [one_div, inv_pow] using hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := K) z hr

theorem choose_summable (z : ℕ) {r : K} (hr : ‖r‖ < 1) : Summable (fun k : ℕ => ‖((k+z).choose z : K) * r^k‖) := by
  have h := (choose_hasSum z (r := ‖r‖) (by rwa [norm_norm])).summable
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) h
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (by simpa using norm_nsmul_le (n := (k+z).choose z) (a := (1 : K))) (pow_nonneg (norm_nonneg _) _)

/-- The series with a factor before it, for a number r of absolute value below one. -/
theorem choose_series {mul : Option K → Option K → Option K} {pow : Option K → Option ℕ → Option K} {cast : Option ℕ → Option K}
    (hm : mul = Value.mul) (hp : ∀ x n, pow (some x) (some n) = some (x^n)) (hz : ∀ x, pow x none = none)
    (hc : ∀ n, cast (some n) = some (n : K)) (hn : cast none = none)
    {R Q : Option K} {r q : K} (hR : R = some r) (hQ : Q = some q) (hr : ‖r‖ < 1) (hq : (1-r)*q = 1) (C : Option K) (z : Option ℕ) {one : Option ℕ} (h1 : one = some 1) :
    value norm (some (fun k : ℕ => mul C (mul (cast (chooseValue (Functions.addN.apply (some k) z) z)) (pow R (some k))))) =
      mul C (pow Q (Functions.addN.apply z one)) := by
  subst hm hR hQ h1
  cases C with
  | none => exact undefined_term norm _ 0 rfl
  | some c =>
    cases z with
    | none =>
      have e : Functions.addN.apply (none : Option ℕ) (some 1) = none := rfl
      rw [e, hz]
      refine undefined_term norm _ 0 ?_
      have e : chooseValue (Functions.addN.apply (some 0) none) none = none := rfl
      rw [e, hn]; rfl
    | some z =>
      have e (k : ℕ) : Value.mul (some c) (Value.mul (cast (chooseValue (Functions.addN.apply (some k) (some z)) (some z))) (pow (some r) (some k))) =
          some (c*(((k+z).choose z : K)*r^k)) := by
        have f : chooseValue (Functions.addN.apply (some k) (some z)) (some z) = some ((k+z).choose z) := by
          simp [chooseValue, Function2.apply, Functions.addN]
        rw [f, hc, hp]; rfl
      have u : (1-r)⁻¹ = q := (eq_inv_of_mul_eq_one_right hq).symm
      have a : Functions.addN.apply (some z) (some 1) = some (z+1) := by simp [Function2.apply, Functions.addN]
      rw [a, hp]
      refine of_hasSum norm _ _ _ e ?_ ?_
      · simpa only [norm_mul] using (choose_summable z hr).mul_left ‖c‖
      · rw [← u]; exact (choose_hasSum z hr).mul_left c

end

theorem powR_some (x : ℝ) (n : ℕ) : Functions.powRN.apply (some x) (some n) = some (x^n) := by simp [Function2.apply, Functions.powRN]
theorem powQ_some (x : ℚ) (n : ℕ) : Functions.powQN.apply (some x) (some n) = some (x^n) := by simp [Function2.apply, Functions.powQN]
theorem powR_none (x : Option ℝ) : Functions.powRN.apply x none = none := by cases x <;> rfl
theorem powQ_none (x : Option ℚ) : Functions.powQN.apply x none = none := by cases x <;> rfl
/-- A power whose exponent is a sum with the index. -/
theorem powR_split (r : Option ℝ) (k c : Option ℕ) : Functions.powRN.apply r (Functions.addN.apply k c) = Value.mul (Functions.powRN.apply r k) (Functions.powRN.apply r c) := by
  cases r <;> cases k <;> cases c <;> simp [Function2.apply, Functions.powRN, Functions.addN, Value.mul, pow_add]
theorem powQ_split (r : Option ℚ) (k c : Option ℕ) : Functions.powQN.apply r (Functions.addN.apply k c) = Functions.mulQ.apply (Functions.powQN.apply r k) (Functions.powQN.apply r c) := by
  cases r <;> cases k <;> cases c <;> simp [Function2.apply, Functions.powQN, Functions.addN, Functions.mulQ, pow_add]
theorem norm_lt_one {q : ℚ} (h : -1 < q) (h' : q < 1) : ‖((q : ℚ) : ℝ)‖ < 1 := by
  rw [Real.norm_eq_abs, ← Rat.cast_abs]; exact_mod_cast abs_lt.mpr ⟨h, h'⟩
theorem normQ_lt_one {q : ℚ} (h : -1 < q) (h' : q < 1) : ‖q‖ < 1 := by
  rw [← Rat.norm_cast_real]; exact norm_lt_one h h'
theorem cast_quotient {r q : ℚ} (h : (1-r)*q = 1) : (1-((r : ℚ) : ℝ))*((q : ℚ) : ℝ) = 1 := by exact_mod_cast h
theorem castR_some (n : ℕ) : Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply (some n))) = some (n : ℝ) := by
  simp [Function1.apply, Functions.castNZ, Functions.castZQ, Functions.castQR]
theorem castQ_some (n : ℕ) : Functions.castZQ.apply (Functions.castNZ.apply (some n)) = some (n : ℚ) := by
  simp [Function1.apply, Functions.castNZ, Functions.castZQ]

/-- The series over the reals of the embedded terms of such a series over the rationals. -/
theorem choose_series_cast {R Q : Option ℚ} {r q : ℚ} (hR : R = some r) (hQ : Q = some q) (h : -1 < r) (h' : r < 1) (hq : (1-r)*q = 1) (C : Option ℚ) (z : Option ℕ) {one : Option ℕ} (h1 : one = some 1) :
    value norm (some (fun k : ℕ => Functions.castQR.apply (Functions.mulQ.apply C (Functions.mulQ.apply (Functions.castZQ.apply (Functions.castNZ.apply (chooseValue (Functions.addN.apply (some k) z) z))) (Functions.powQN.apply R (some k)))))) =
      Functions.castQR.apply (Functions.mulQ.apply C (Functions.powQN.apply Q (Functions.addN.apply z one))) := by
  have m (a b : Option ℚ) : Functions.castQR.apply (Functions.mulQ.apply a b) = Value.mul (Functions.castQR.apply a) (Functions.castQR.apply b) := by
    cases a <;> cases b <;> simp [Function1.apply, Function2.apply, Functions.castQR, Functions.mulQ, Value.mul]
  have p (a : Option ℚ) (n : Option ℕ) : Functions.castQR.apply (Functions.powQN.apply a n) = Functions.powRN.apply (Functions.castQR.apply a) n := by
    cases a <;> cases n <;> simp [Function1.apply, Function2.apply, Functions.castQR, Functions.powQN, Functions.powRN]
  have c (a : ℚ) : Functions.castQR.apply (some a) = some (a : ℝ) := by simp [Function1.apply, Functions.castQR]
  simp only [m, p]
  exact choose_series (pow := Functions.powRN.apply) (cast := fun n => Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply n))) rfl powR_some powR_none castR_some rfl
    ((congrArg _ hR).trans (c r)) ((congrArg _ hQ).trans (c q)) (norm_lt_one h h') (cast_quotient hq) _ z h1

end QSym.Summation
