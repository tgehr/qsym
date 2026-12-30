import QSym.GeometricReciprocal
import QSym.Readable

/-! Real polylogarithms on the domain of absolute convergence.
A partial sum in QSym is unordered. In particular, convergence of the
alternating series in its usual order does not suffice at the left endpoint. -/

noncomputable section
namespace QSym
open Filter Topology GeometricMoments

def polylog (s q : ℝ) : ℝ := ∑' n : ℕ, q^(n+1) / ((n : ℝ)+1)^s

def Binding.polylogValue (s q : Option ℝ) : Option ℝ := do
  let t ← s
  let r ← q
  if |r| < 1 ∨ |r| ≤ 1 ∧ 1 < t then some (polylog t r) else none

abbrev Readable.polylog {Γ} (s q : Binding.Expr Γ (.scalar .real)) :
    Binding.Expr Γ (.scalar .real) := .binary Binding.polylogValue s q

namespace Polylogarithm
open Summation

private def term (a q : ℝ) (n : ℕ) : ℝ := ((n:ℝ)+1)^a * q^n

private theorem inside (a : ℝ) {q : ℝ} (h : |q| < 1) : Summable (term a q) := by
  by_cases zero : q = 0
  · subst q
    apply (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).summable.congr
    intro n
    cases n <;> simp [term]
  obtain ⟨k, hk⟩ := exists_nat_gt a
  have hn : ‖|q|‖ < 1 := by simpa
  have hs := ((summable_nat_add_iff 1).mpr (summable_pow_mul_geometric_of_norm_lt_one k hn)).mul_right |q|⁻¹
  apply summable_norm_iff.mp
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hs
  intro n
  simp only [term, norm_mul, norm_pow, Real.norm_eq_abs, Nat.cast_add, Nat.cast_one,
    pow_succ, mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr zero), mul_one,
    abs_of_pos (Real.rpow_pos_of_pos (by positivity : 0 < (n:ℝ)+1) a)]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (abs_nonneg _) _)
  simpa only [Real.rpow_natCast] using
    Real.rpow_le_rpow_of_exponent_le (by simp : 1 ≤ (n:ℝ)+1) hk.le

private theorem outside (a : ℝ) {q : ℝ} (h : 1 < |q|) : ¬Summable (term a q) := by
  intro hs
  have hi : |q⁻¹| < 1 := by rw [abs_inv]; exact inv_lt_one_of_one_lt₀ h
  have tend := hs.tendsto_atTop_zero.mul (inside (-a) hi).tendsto_atTop_zero
  have hq : q ≠ 0 := abs_pos.mp (zero_lt_one.trans h)
  have prod : (fun i => term a q i * term (-a) q⁻¹ i) = fun _ => 1 := by
    funext n
    have hx := (Real.rpow_pos_of_pos (by positivity : 0 < (n:ℝ)+1) a).ne'
    rw [term, term, Real.rpow_neg (by positivity), inv_pow, mul_mul_mul_comm,
        mul_inv_cancel₀ hx, mul_inv_cancel₀ (pow_ne_zero n hq), one_mul]
  rw [prod, zero_mul] at tend
  exact one_ne_zero (tendsto_nhds_unique tend tendsto_const_nhds).symm

theorem converges (a q : ℝ) :
    Summable (term a q) ↔ |q| < 1 ∨ |q| ≤ 1 ∧ a < -1 := by
  rcases lt_trichotomy |q| 1 with h | h | h
  · exact iff_of_true (inside a h) (.inl h)
  · rw [← summable_norm_iff]
    have he : (fun n => ‖term a q n‖) = fun n : ℕ => ((↑(n+1) : ℝ)^a) := by
      funext n
      simp [term, norm_mul, norm_pow, Real.norm_eq_abs, h,
        abs_of_pos (Real.rpow_pos_of_pos (by positivity : 0 < (n:ℝ)+1) a)]
    rw [he, summable_nat_add_iff (f := fun n : ℕ => (n:ℝ)^a), Real.summable_nat_rpow]
    simp [h]
  · simp [outside a h, not_lt.mpr h.le, not_le.mpr h]

theorem defined (s q one : Option ℝ) (h : one = some 1) :
    Binding.definedValue (Binding.polylogValue s q) =
    Binding.holdsValue (Value.and (Binding.definedValue s)
      (Value.or (Value.lt (Value.abs q) one)
        (Value.and (Value.le (Value.abs q) one) (Value.lt one s)))) := by
  subst one
  cases s with
  | none => simp [Binding.definedValue, Binding.polylogValue, Binding.holdsValue, Value.and]
  | some t =>
    cases q with
    | none => simp [Binding.definedValue, Binding.polylogValue, Binding.holdsValue,
        Value.and, Value.or, Value.lt, Value.abs]
    | some r =>
      by_cases hl : |r| < 1 <;> by_cases hb : |r| ≤ 1 <;> by_cases ht : 1 < t <;>
        simp [Binding.definedValue, Binding.polylogValue, Binding.holdsValue, Value.and,
          Value.or, Value.lt, Value.le, Value.abs, hl, hb, ht]

def Samples (f : ℕ → Option ℝ) (a : Option ℝ) : Prop :=
  ∀ n, f n = a.map (fun t => ((n:ℝ)+1)^t)

def LogSamples (f : ℕ → Option ℝ) (a : Option ℝ) : Prop :=
  ∀ n, f n = a.map (fun t => t * Real.log ((n:ℝ)+1))

private theorem successor {f : ℕ → Option ℝ} {p : SampledPolynomial} (hf : NatTest f p)
    (h : Newton.sameSamples p (.add .index (.constant 1)) = true) (n : ℕ) :
    f n = some ((n:ℝ)+1) := by
  rw [hf n, Newton.samples_equal h]
  simp [SampledPolynomial.add, SampledPolynomial.index, SampledPolynomial.constant]

theorem power {f : ℕ → Option ℝ} {p : SampledPolynomial} (hf : NatTest f p)
    (h : Newton.sameSamples p (.add .index (.constant 1)) = true) (a : Option ℝ) :
    Samples (fun n => Functions.powerR.apply (f n) a) a := by
  intro n
  dsimp only
  rw [successor hf h]
  cases a <;> simp [Function2.apply, Functions.powerR, Nat.cast_add_one_pos]

theorem inverse {f : ℕ → Option ℝ} {a : Option ℝ} (hf : Samples f a)
    (minus : Option ℝ) (hm : minus = some (-1)) :
    Samples (fun n => Value.inv (f n)) (Value.mul minus a) := by
  subst minus
  intro n
  dsimp only
  rw [hf n]
  cases a with
  | none => rfl
  | some a =>
    have hx : 0 < (n:ℝ) + 1 := Nat.cast_add_one_pos n
    simp [Value.inv, Value.mul, (Real.rpow_pos_of_pos hx a).ne', Real.rpow_neg hx.le]

theorem log {f : ℕ → Option ℝ} {p : SampledPolynomial} (hf : NatTest f p)
    (h : Newton.sameSamples p (.add .index (.constant 1)) = true)
    (one : Option ℝ) (hone : one = some 1) :
    LogSamples (fun n => Functions.logR.apply (f n)) one := by
  subst one
  intro n
  dsimp only
  rw [successor hf h]
  simp [Function1.apply, Functions.logR, Nat.cast_add_one_pos]

theorem scale {f : ℕ → Option ℝ} {a : Option ℝ} (hf : LogSamples f a) (c : Option ℝ) (left : Bool) :
    LogSamples (fun n => if left then Value.mul c (f n) else Value.mul (f n) c) (Value.mul c a) := by
  intro n
  dsimp only
  rw [hf n]
  cases left <;> cases c <;> cases a <;> simp [Value.mul, mul_assoc, mul_left_comm, mul_comm]

theorem exp {f : ℕ → Option ℝ} {a : Option ℝ} (hf : LogSamples f a) :
    Samples (fun n => Functions.expR.apply (f n)) a := by
  intro n
  dsimp only
  rw [hf n]
  cases a <;> simp [Function1.apply, Functions.expR, Real.rpow_def_of_pos (Nat.cast_add_one_pos n), mul_comm]

theorem powerLog {f : ℕ → Option ℝ} {a : Option ℝ} (hf : LogSamples f a) (b : Option ℝ)
    (u : ℚ) (hb : b = some (u:ℝ)) (hu : decide (0 < u) = true) :
    Samples (fun n => Functions.powerR.apply b (f n)) (Value.mul (Functions.logR.apply b) a) := by
  subst b
  have pos : (0:ℝ) < (u:ℝ) := by exact_mod_cast of_decide_eq_true hu
  intro n
  dsimp only
  rw [hf n]
  cases a <;> simp [Function2.apply, Functions.powerR, Function1.apply, Functions.logR, pos, Value.mul,
    Real.rpow_def_of_pos (Nat.cast_add_one_pos n), Real.rpow_def_of_pos pos, mul_assoc, mul_comm, mul_left_comm]

def row (power f : ℕ → Option ℝ) (left : Bool) (n : ℕ) : Option ℝ :=
  if left then Value.mul (f n) (power n) else Value.mul (power n) (f n)

theorem present {power f : ℕ → Option ℝ} {q a : Option ℝ}
    (hp : ∀ n, power n = q.map (fun r => r^n)) (hf : Samples f a) (left : Bool) (n : ℕ) :
    (row power f left n).isSome = (Value.add q a).isSome := by
  cases left <;> cases q <;> cases a <;> simp [row, hp, hf n, Value.mul, Value.add]

private theorem transform (a q : ℝ) (hq : q ≠ 0) (hs : Summable (term a q)) :
    HasSum (term a q) (polylog (-a) q * q⁻¹) := by
  have eq : (fun n : ℕ => q^(n+1) / ((n : ℝ)+1)^(-a)) = fun n => term a q n * q := by
    funext n
    rw [Real.rpow_neg (by positivity), div_inv_eq_mul, pow_succ, term]
    ring
  rw [polylog, eq, hs.tsum_mul_right, mul_assoc, mul_inv_cancel₀ hq, mul_one]
  exact hs.hasSum

theorem series {power f : ℕ → Option ℝ} {q a : Option ℝ}
    (hp : ∀ n, power n = q.map (fun r => r^n)) (hf : Samples f a) (left : Bool)
    (one minus : Option ℝ) (ho : one = some 1) (hm : minus = some (-1)) :
    value norm (some (row power f left)) =
      Binding.conditionalValue (Value.nonzero q)
        (Value.mul (Binding.polylogValue (Value.mul minus a) q) (Value.inv q))
        (a.bind fun _ => one) := by
  subst one minus
  cases q with
  | none =>
    apply undefined_term _ _ 0
    cases left <;> simp [row, hp, Value.mul]
  | some q =>
    cases a with
    | none =>
      have hm : value norm (some (row power f left)) = none := by
        apply undefined_term _ _ 0
        cases left <;> simp [row, hf 0, Value.mul]
      rw [hm]
      by_cases hz : q = 0 <;> simp [Value.nonzero, Binding.conditionalValue, Binding.polylogValue, Value.mul, hz]
    | some a =>
      have he : row power f left = fun n => some (term a q n) := by
        funext n
        cases left <;> simp [row, term, hp, hf n, Value.mul, mul_comm]
      rw [he]
      by_cases hz : q = 0
      · subst q
        have hs : HasSum (term a 0) 1 := by
          convert hasSum_ite_eq (0 : ℕ) (1 : ℝ) using 1
          funext n
          cases n <;> simp [term]
        rw [of_hasSum _ _ _ _ (fun _ => rfl) hs.summable.norm hs]
        simp [Value.nonzero, Binding.conditionalValue]
      have neg : 1 < -a ↔ a < -1 := by constructor <;> intro h <;> linarith
      by_cases hs : Summable (term a q)
      · rw [of_hasSum _ _ _ _ (fun _ => rfl) hs.norm (transform _ _ hz hs)]
        simp [Value.nonzero, Binding.conditionalValue, Value.mul, Value.inv, hz,
          Binding.polylogValue, neg, (converges a q).mp hs]
      · have h := mt (converges a q).mpr hs
        simp [value, hs, Value.nonzero, Binding.conditionalValue, Value.mul, Value.inv, hz,
          Binding.polylogValue, neg, h]

#qsym_check_axioms defined
#qsym_check_axioms present
#qsym_check_axioms series
end Polylogarithm
end QSym
