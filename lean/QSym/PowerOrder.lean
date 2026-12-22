import QSym.RefinementBase
import QSym.Functions
import Mathlib.Algebra.Order.GroupWithZero.Unbundled.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Comparisons of powers with natural exponents: with one another at one base,
as comparisons of their exponents, and with a literal between two consecutive
powers, as bounds of the exponent. -/
namespace QSym.Value.PowerOrder
open Functions

private theorem of_true {p : Prop} {d : Decidable p} (h : Refines (some (@decide p d)) (some true)) : p :=
  of_decide_eq_true (Option.some.inj (h _ rfl)).symm
private theorem decided {p q : Prop} {d : Decidable p} {e : Decidable q} (h : p ↔ q) : Refines (some (@decide p d)) (some (@decide q e)) :=
  refines_of_eq (congrArg some (by by_cases hp : p <;> simp [hp, h.symm, ← h]))
private theorem holds {p : Prop} {d : Decidable p} (h : p) : Refines (some (@decide p d)) (some true) :=
  refines_of_eq (congrArg some (decide_eq_true h))
private theorem fails {p : Prop} {d : Decidable p} (h : ¬p) : Refines (some (@decide p d)) (some false) :=
  refines_of_eq (congrArg some (decide_eq_false h))
private theorem missing {α : Type} (y : Option α) : Refines none y := fun _ h => by cases h

section
variable {K : Type} [Semiring K] [LinearOrder K] [IsStrictOrderedRing K] {x c : K} {n m k : ℕ}

theorem same_le (h : 1 < x) : x^n ≤ x^m ↔ n ≤ m := pow_le_pow_iff_right₀ h
theorem same_lt (h : 1 < x) : x^n < x^m ↔ n < m := pow_lt_pow_iff_right₀ h
theorem same_le_below (h : 0 < x) (h' : x < 1) : x^n ≤ x^m ↔ m ≤ n := by
  rw [← not_lt, pow_lt_pow_iff_right_of_lt_one₀ h h', not_lt]
theorem same_lt_below (h : 0 < x) (h' : x < 1) : x^n < x^m ↔ m < n := pow_lt_pow_iff_right_of_lt_one₀ h h'
theorem le_literal (h : 1 < x) (a : x^k ≤ c) (b : c < x^(k+1)) : x^n ≤ c ↔ n ≤ k :=
  ⟨fun s => Nat.lt_succ_iff.1 ((same_lt h).1 (s.trans_lt b)), fun s => ((same_le h).2 s).trans a⟩
theorem lt_literal (h : 1 < x) (a : x^k < c) (b : c ≤ x^(k+1)) : x^n < c ↔ n ≤ k :=
  ⟨fun s => Nat.lt_succ_iff.1 ((same_lt h).1 (s.trans_le b)), fun s => ((same_le h).2 s).trans_lt a⟩
theorem literal_le (h : 1 < x) (a : x^k < c) (b : c ≤ x^(k+1)) : c ≤ x^n ↔ k < n :=
  ⟨fun s => (same_lt h).1 (a.trans_le s), fun s => b.trans ((same_le h).2 s)⟩
theorem literal_lt (h : 1 < x) (a : x^k ≤ c) (b : c < x^(k+1)) : c < x^n ↔ k < n :=
  ⟨fun s => (same_lt h).1 (a.trans_lt s), fun s => b.trans_le ((same_le h).2 s)⟩
theorem le_literal_below (h : 0 < x) (h' : x < 1) (a : x^(k+1) ≤ c) (b : c < x^k) : x^n ≤ c ↔ k < n :=
  ⟨fun s => (same_lt_below h h').1 (s.trans_lt b), fun s => ((same_le_below h h').2 s).trans a⟩
theorem lt_literal_below (h : 0 < x) (h' : x < 1) (a : x^(k+1) < c) (b : c ≤ x^k) : x^n < c ↔ k < n :=
  ⟨fun s => (same_lt_below h h').1 (s.trans_le b), fun s => ((same_le_below h h').2 s).trans_lt a⟩
theorem literal_le_below (h : 0 < x) (h' : x < 1) (a : x^(k+1) < c) (b : c ≤ x^k) : c ≤ x^n ↔ n ≤ k :=
  ⟨fun s => Nat.lt_succ_iff.1 ((same_lt_below h h').1 (a.trans_le s)), fun s => b.trans ((same_le_below h h').2 s)⟩
theorem literal_lt_below (h : 0 < x) (h' : x < 1) (a : x^(k+1) ≤ c) (b : c < x^k) : c < x^n ↔ n ≤ k :=
  ⟨fun s => Nat.lt_succ_iff.1 ((same_lt_below h h').1 (a.trans_lt s)), fun s => b.trans_le ((same_le_below h h').2 s)⟩
end

private theorem leN_some (a b : ℕ) : leN.apply (some a) (some b) = some (decide (a ≤ b)) := by simp [Function2.apply, leN]
private theorem ltN_some (a b : ℕ) : ltN.apply (some a) (some b) = some (decide (a < b)) := by simp [Function2.apply, ltN]
private theorem leZ_some (a b : ℤ) : leZ.apply (some a) (some b) = some (decide (a ≤ b)) := by simp [Function2.apply, leZ]
private theorem ltZ_some (a b : ℤ) : ltZ.apply (some a) (some b) = some (decide (a < b)) := by simp [Function2.apply, ltZ]
private theorem leQ_some (a b : ℚ) : leQ.apply (some a) (some b) = some (decide (a ≤ b)) := by simp [Function2.apply, leQ]
private theorem ltQ_some (a b : ℚ) : ltQ.apply (some a) (some b) = some (decide (a < b)) := by simp [Function2.apply, ltQ]
private theorem powNN_some (a n : ℕ) : powNN.apply (some a) (some n) = some (a^n) := by simp [Function2.apply, powNN]
private theorem powZN_some (a : ℤ) (n : ℕ) : powZN.apply (some a) (some n) = some (a^n) := by simp [Function2.apply, powZN]
private theorem powQN_some (a : ℚ) (n : ℕ) : powQN.apply (some a) (some n) = some (a^n) := by simp [Function2.apply, powQN]
private theorem powRN_some (a : ℝ) (n : ℕ) : powRN.apply (some a) (some n) = some (a^n) := by simp [Function2.apply, powRN]
private theorem powQZ_some {a : ℚ} (n : ℤ) (h : 0 < a) : powQZ.apply (some a) (some n) = some (a^n) := by simp [Function2.apply, powQZ, h.ne']
private theorem powRZ_some {a : ℝ} (n : ℤ) (h : 0 < a) : powRZ.apply (some a) (some n) = some (a^n) := by simp [Function2.apply, powRZ, h.ne']
private theorem leR_some (a b : ℝ) : Value.le (some a) (some b) = some (decide (a ≤ b)) := rfl
private theorem ltR_some (a b : ℝ) : Value.lt (some a) (some b) = some (decide (a < b)) := rfl

end QSym.Value.PowerOrder
namespace QSym.Value
open PowerOrder

theorem refines_integer_indexed_nonnegative (v_x : Option (Ty.denote .integer)) (v_n : Option (Ty.denote .natural))
    (hp0 : Value.Refines (Functions.leZ.apply (some ((0) : ℤ)) v_x) (some true))
    (hp1 : Value.Defined v_n) :
    Value.Refines (Functions.leZ.apply (some ((0) : ℤ)) (Functions.powZN.apply v_x v_n)) (some true) := by
  rcases v_x with _ | x
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_n with _ | n
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  simp only [leN_some, ltN_some, leZ_some, ltZ_some, leQ_some, ltQ_some, leR_some, ltR_some, powNN_some, powZN_some, powQN_some, powRN_some, Option.map_some', Option.map_some, div_one, Int.cast_zero, Int.cast_one] at hp0 ⊢
  have H0 := of_true hp0
  exact holds (pow_nonneg H0 _)

theorem refines_integer_indexed_positive (v_x : Option (Ty.denote .integer)) (v_n : Option (Ty.denote .natural))
    (hp0 : Value.Refines (Functions.ltZ.apply (some ((0) : ℤ)) v_x) (some true))
    (hp1 : Value.Defined v_n) :
    Value.Refines (Functions.ltZ.apply (some ((0) : ℤ)) (Functions.powZN.apply v_x v_n)) (some true) := by
  rcases v_x with _ | x
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_n with _ | n
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  simp only [leN_some, ltN_some, leZ_some, ltZ_some, leQ_some, ltQ_some, leR_some, ltR_some, powNN_some, powZN_some, powQN_some, powRN_some, Option.map_some', Option.map_some, div_one, Int.cast_zero, Int.cast_one] at hp0 ⊢
  have H0 := of_true hp0
  exact holds (pow_pos H0 _)

theorem refines_rational_indexed_nonnegative (v_x : Option (Ty.denote .rational)) (v_n : Option (Ty.denote .natural))
    (hp0 : Value.Refines (Functions.leQ.apply (some (((0) : ℚ) / (1))) v_x) (some true))
    (hp1 : Value.Defined v_n) :
    Value.Refines (Functions.leQ.apply (some (((0) : ℚ) / (1))) (Functions.powQN.apply v_x v_n)) (some true) := by
  rcases v_x with _ | x
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_n with _ | n
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  simp only [leN_some, ltN_some, leZ_some, ltZ_some, leQ_some, ltQ_some, leR_some, ltR_some, powNN_some, powZN_some, powQN_some, powRN_some, Option.map_some', Option.map_some, div_one, Int.cast_zero, Int.cast_one] at hp0 ⊢
  have H0 := of_true hp0
  exact holds (pow_nonneg H0 _)

theorem refines_rational_indexed_positive (v_x : Option (Ty.denote .rational)) (v_n : Option (Ty.denote .natural))
    (hp0 : Value.Refines (Functions.ltQ.apply (some (((0) : ℚ) / (1))) v_x) (some true))
    (hp1 : Value.Defined v_n) :
    Value.Refines (Functions.ltQ.apply (some (((0) : ℚ) / (1))) (Functions.powQN.apply v_x v_n)) (some true) := by
  rcases v_x with _ | x
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_n with _ | n
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  simp only [leN_some, ltN_some, leZ_some, ltZ_some, leQ_some, ltQ_some, leR_some, ltR_some, powNN_some, powZN_some, powQN_some, powRN_some, Option.map_some', Option.map_some, div_one, Int.cast_zero, Int.cast_one] at hp0 ⊢
  have H0 := of_true hp0
  exact holds (pow_pos H0 _)

theorem refines_real_indexed_nonnegative (v_x : Option (Ty.denote .real)) (v_n : Option (Ty.denote .natural))
    (hp0 : Value.Refines (Value.le (some (((0) : Int) : ℝ)) v_x) (some true))
    (hp1 : Value.Defined v_n) :
    Value.Refines (Value.le (some (((0) : Int) : ℝ)) (Functions.powRN.apply v_x v_n)) (some true) := by
  rcases v_x with _ | x
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_n with _ | n
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  simp only [leN_some, ltN_some, leZ_some, ltZ_some, leQ_some, ltQ_some, leR_some, ltR_some, powNN_some, powZN_some, powQN_some, powRN_some, Option.map_some', Option.map_some, div_one, Int.cast_zero, Int.cast_one] at hp0 ⊢
  have H0 := of_true hp0
  exact holds (pow_nonneg H0 _)

theorem refines_real_indexed_positive (v_x : Option (Ty.denote .real)) (v_n : Option (Ty.denote .natural))
    (hp0 : Value.Refines (Value.lt (some (((0) : Int) : ℝ)) v_x) (some true))
    (hp1 : Value.Defined v_n) :
    Value.Refines (Value.lt (some (((0) : Int) : ℝ)) (Functions.powRN.apply v_x v_n)) (some true) := by
  rcases v_x with _ | x
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_n with _ | n
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  simp only [leN_some, ltN_some, leZ_some, ltZ_some, leQ_some, ltQ_some, leR_some, ltR_some, powNN_some, powZN_some, powQN_some, powRN_some, Option.map_some', Option.map_some, div_one, Int.cast_zero, Int.cast_one] at hp0 ⊢
  have H0 := of_true hp0
  exact holds (pow_pos H0 _)

theorem refines_rational_signed_indexed_positive (v_x : Option (Ty.denote .rational)) (v_k : Option (Ty.denote .integer))
    (hp0 : Value.Refines (Functions.ltQ.apply (some (((0) : ℚ) / (1))) v_x) (some true))
    (hp1 : Value.Defined v_k) :
    Value.Refines (Functions.ltQ.apply (some (((0) : ℚ) / (1))) (Functions.powQZ.apply v_x v_k)) (some true) := by
  rcases v_x with _ | x
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_k with _ | k
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  simp only [leN_some, ltN_some, leZ_some, ltZ_some, leQ_some, ltQ_some, leR_some, ltR_some, powNN_some, powZN_some, powQN_some, powRN_some, Option.map_some', Option.map_some, div_one, Int.cast_zero, Int.cast_one] at hp0
  have H0 := of_true hp0
  rw [powQZ_some _ H0]
  simp only [leN_some, ltN_some, leZ_some, ltZ_some, leQ_some, ltQ_some, leR_some, ltR_some, powNN_some, powZN_some, powQN_some, powRN_some, Option.map_some', Option.map_some, div_one, Int.cast_zero, Int.cast_one]
  exact holds (zpow_pos H0 _)

theorem refines_real_signed_indexed_positive (v_x : Option (Ty.denote .real)) (v_k : Option (Ty.denote .integer))
    (hp0 : Value.Refines (Value.lt (some (((0) : Int) : ℝ)) v_x) (some true))
    (hp1 : Value.Defined v_k) :
    Value.Refines (Value.lt (some (((0) : Int) : ℝ)) (Functions.powRZ.apply v_x v_k)) (some true) := by
  rcases v_x with _ | x
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_k with _ | k
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  simp only [leN_some, ltN_some, leZ_some, ltZ_some, leQ_some, ltQ_some, leR_some, ltR_some, powNN_some, powZN_some, powQN_some, powRN_some, Option.map_some', Option.map_some, div_one, Int.cast_zero, Int.cast_one] at hp0
  have H0 := of_true hp0
  rw [powRZ_some _ H0]
  simp only [leN_some, ltN_some, leZ_some, ltZ_some, leQ_some, ltQ_some, leR_some, ltR_some, powNN_some, powZN_some, powQN_some, powRN_some, Option.map_some', Option.map_some, div_one, Int.cast_zero, Int.cast_one]
  exact holds (zpow_pos H0 _)

theorem refines_rational_indexed_at_most_one (v_x : Option (Ty.denote .rational)) (v_n : Option (Ty.denote .natural))
    (hp0 : Value.Refines (Functions.leQ.apply (some (((0) : ℚ) / (1))) v_x) (some true))
    (hp1 : Value.Refines (Functions.leQ.apply v_x (some (((1) : ℚ) / (1)))) (some true))
    (hp2 : Value.Defined v_n) :
    Value.Refines (Functions.leQ.apply (Functions.powQN.apply v_x v_n) (some (((1) : ℚ) / (1)))) (some true) := by
  rcases v_x with _ | x
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_n with _ | n
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  simp only [leN_some, ltN_some, leZ_some, ltZ_some, leQ_some, ltQ_some, leR_some, ltR_some, powNN_some, powZN_some, powQN_some, powRN_some, Option.map_some', Option.map_some, div_one, Int.cast_zero, Int.cast_one] at hp0 hp1 ⊢
  have H0 := of_true hp0
  have H1 := of_true hp1
  exact holds (pow_le_one₀ H0 H1)

theorem refines_rational_indexed_at_least_one (v_x : Option (Ty.denote .rational)) (v_n : Option (Ty.denote .natural))
    (hp0 : Value.Refines (Functions.leQ.apply (some (((1) : ℚ) / (1))) v_x) (some true))
    (hp1 : Value.Defined v_n) :
    Value.Refines (Functions.leQ.apply (some (((1) : ℚ) / (1))) (Functions.powQN.apply v_x v_n)) (some true) := by
  rcases v_x with _ | x
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_n with _ | n
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  simp only [leN_some, ltN_some, leZ_some, ltZ_some, leQ_some, ltQ_some, leR_some, ltR_some, powNN_some, powZN_some, powQN_some, powRN_some, Option.map_some', Option.map_some, div_one, Int.cast_zero, Int.cast_one] at hp0 ⊢
  have H0 := of_true hp0
  exact holds (one_le_pow₀ H0)

theorem refines_real_indexed_at_most_one (v_x : Option (Ty.denote .real)) (v_n : Option (Ty.denote .natural))
    (hp0 : Value.Refines (Value.le (some (((0) : Int) : ℝ)) v_x) (some true))
    (hp1 : Value.Refines (Value.le v_x (some (((1) : Int) : ℝ))) (some true))
    (hp2 : Value.Defined v_n) :
    Value.Refines (Value.le (Functions.powRN.apply v_x v_n) (some (((1) : Int) : ℝ))) (some true) := by
  rcases v_x with _ | x
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_n with _ | n
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  simp only [leN_some, ltN_some, leZ_some, ltZ_some, leQ_some, ltQ_some, leR_some, ltR_some, powNN_some, powZN_some, powQN_some, powRN_some, Option.map_some', Option.map_some, div_one, Int.cast_zero, Int.cast_one] at hp0 hp1 ⊢
  have H0 := of_true hp0
  have H1 := of_true hp1
  exact holds (pow_le_one₀ H0 H1)

theorem refines_real_indexed_at_least_one (v_x : Option (Ty.denote .real)) (v_n : Option (Ty.denote .natural))
    (hp0 : Value.Refines (Value.le (some (((1) : Int) : ℝ)) v_x) (some true))
    (hp1 : Value.Defined v_n) :
    Value.Refines (Value.le (some (((1) : Int) : ℝ)) (Functions.powRN.apply v_x v_n)) (some true) := by
  rcases v_x with _ | x
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_n with _ | n
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  simp only [leN_some, ltN_some, leZ_some, ltZ_some, leQ_some, ltQ_some, leR_some, ltR_some, powNN_some, powZN_some, powQN_some, powRN_some, Option.map_some', Option.map_some, div_one, Int.cast_zero, Int.cast_one] at hp0 ⊢
  have H0 := of_true hp0
  exact holds (one_le_pow₀ H0)

theorem refines_natural_indexed_le_same (v_x : Option (Ty.denote .natural)) (v_n : Option (Ty.denote .natural)) (v_m : Option (Ty.denote .natural))
    (hp0 : Value.Refines (Functions.ltN.apply (some ((1) : ℕ)) v_x) (some true)) :
    Value.Refines (Functions.leN.apply (Functions.powNN.apply v_x v_n) (Functions.powNN.apply v_x v_m)) (Functions.leN.apply v_n v_m) := by
  rcases v_x with _ | x
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_n with _ | n
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_m with _ | m
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  simp only [leN_some, ltN_some, leZ_some, ltZ_some, leQ_some, ltQ_some, leR_some, ltR_some, powNN_some, powZN_some, powQN_some, powRN_some, Option.map_some', Option.map_some, div_one, Int.cast_zero, Int.cast_one] at hp0 ⊢
  have H0 := of_true hp0
  exact decided (same_le H0)

theorem refines_natural_indexed_lt_same (v_x : Option (Ty.denote .natural)) (v_n : Option (Ty.denote .natural)) (v_m : Option (Ty.denote .natural))
    (hp0 : Value.Refines (Functions.ltN.apply (some ((1) : ℕ)) v_x) (some true)) :
    Value.Refines (Functions.ltN.apply (Functions.powNN.apply v_x v_n) (Functions.powNN.apply v_x v_m)) (Functions.ltN.apply v_n v_m) := by
  rcases v_x with _ | x
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_n with _ | n
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_m with _ | m
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  simp only [leN_some, ltN_some, leZ_some, ltZ_some, leQ_some, ltQ_some, leR_some, ltR_some, powNN_some, powZN_some, powQN_some, powRN_some, Option.map_some', Option.map_some, div_one, Int.cast_zero, Int.cast_one] at hp0 ⊢
  have H0 := of_true hp0
  exact decided (same_lt H0)

theorem refines_integer_indexed_le_same (v_x : Option (Ty.denote .integer)) (v_n : Option (Ty.denote .natural)) (v_m : Option (Ty.denote .natural))
    (hp0 : Value.Refines (Functions.ltZ.apply (some ((1) : ℤ)) v_x) (some true)) :
    Value.Refines (Functions.leZ.apply (Functions.powZN.apply v_x v_n) (Functions.powZN.apply v_x v_m)) (Functions.leN.apply v_n v_m) := by
  rcases v_x with _ | x
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_n with _ | n
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_m with _ | m
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  simp only [leN_some, ltN_some, leZ_some, ltZ_some, leQ_some, ltQ_some, leR_some, ltR_some, powNN_some, powZN_some, powQN_some, powRN_some, Option.map_some', Option.map_some, div_one, Int.cast_zero, Int.cast_one] at hp0 ⊢
  have H0 := of_true hp0
  exact decided (same_le H0)

theorem refines_integer_indexed_lt_same (v_x : Option (Ty.denote .integer)) (v_n : Option (Ty.denote .natural)) (v_m : Option (Ty.denote .natural))
    (hp0 : Value.Refines (Functions.ltZ.apply (some ((1) : ℤ)) v_x) (some true)) :
    Value.Refines (Functions.ltZ.apply (Functions.powZN.apply v_x v_n) (Functions.powZN.apply v_x v_m)) (Functions.ltN.apply v_n v_m) := by
  rcases v_x with _ | x
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_n with _ | n
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_m with _ | m
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  simp only [leN_some, ltN_some, leZ_some, ltZ_some, leQ_some, ltQ_some, leR_some, ltR_some, powNN_some, powZN_some, powQN_some, powRN_some, Option.map_some', Option.map_some, div_one, Int.cast_zero, Int.cast_one] at hp0 ⊢
  have H0 := of_true hp0
  exact decided (same_lt H0)

theorem refines_rational_indexed_le_same (v_x : Option (Ty.denote .rational)) (v_n : Option (Ty.denote .natural)) (v_m : Option (Ty.denote .natural))
    (hp0 : Value.Refines (Functions.ltQ.apply (some (((1) : ℚ) / (1))) v_x) (some true)) :
    Value.Refines (Functions.leQ.apply (Functions.powQN.apply v_x v_n) (Functions.powQN.apply v_x v_m)) (Functions.leN.apply v_n v_m) := by
  rcases v_x with _ | x
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_n with _ | n
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_m with _ | m
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  simp only [leN_some, ltN_some, leZ_some, ltZ_some, leQ_some, ltQ_some, leR_some, ltR_some, powNN_some, powZN_some, powQN_some, powRN_some, Option.map_some', Option.map_some, div_one, Int.cast_zero, Int.cast_one] at hp0 ⊢
  have H0 := of_true hp0
  exact decided (same_le H0)

theorem refines_rational_indexed_lt_same (v_x : Option (Ty.denote .rational)) (v_n : Option (Ty.denote .natural)) (v_m : Option (Ty.denote .natural))
    (hp0 : Value.Refines (Functions.ltQ.apply (some (((1) : ℚ) / (1))) v_x) (some true)) :
    Value.Refines (Functions.ltQ.apply (Functions.powQN.apply v_x v_n) (Functions.powQN.apply v_x v_m)) (Functions.ltN.apply v_n v_m) := by
  rcases v_x with _ | x
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_n with _ | n
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_m with _ | m
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  simp only [leN_some, ltN_some, leZ_some, ltZ_some, leQ_some, ltQ_some, leR_some, ltR_some, powNN_some, powZN_some, powQN_some, powRN_some, Option.map_some', Option.map_some, div_one, Int.cast_zero, Int.cast_one] at hp0 ⊢
  have H0 := of_true hp0
  exact decided (same_lt H0)

theorem refines_rational_indexed_le_same_below (v_x : Option (Ty.denote .rational)) (v_n : Option (Ty.denote .natural)) (v_m : Option (Ty.denote .natural))
    (hp0 : Value.Refines (Functions.ltQ.apply (some (((0) : ℚ) / (1))) v_x) (some true))
    (hp1 : Value.Refines (Functions.ltQ.apply v_x (some (((1) : ℚ) / (1)))) (some true)) :
    Value.Refines (Functions.leQ.apply (Functions.powQN.apply v_x v_n) (Functions.powQN.apply v_x v_m)) (Functions.leN.apply v_m v_n) := by
  rcases v_x with _ | x
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_n with _ | n
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_m with _ | m
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  simp only [leN_some, ltN_some, leZ_some, ltZ_some, leQ_some, ltQ_some, leR_some, ltR_some, powNN_some, powZN_some, powQN_some, powRN_some, Option.map_some', Option.map_some, div_one, Int.cast_zero, Int.cast_one] at hp0 hp1 ⊢
  have H0 := of_true hp0
  have H1 := of_true hp1
  exact decided (same_le_below H0 H1)

theorem refines_rational_indexed_lt_same_below (v_x : Option (Ty.denote .rational)) (v_n : Option (Ty.denote .natural)) (v_m : Option (Ty.denote .natural))
    (hp0 : Value.Refines (Functions.ltQ.apply (some (((0) : ℚ) / (1))) v_x) (some true))
    (hp1 : Value.Refines (Functions.ltQ.apply v_x (some (((1) : ℚ) / (1)))) (some true)) :
    Value.Refines (Functions.ltQ.apply (Functions.powQN.apply v_x v_n) (Functions.powQN.apply v_x v_m)) (Functions.ltN.apply v_m v_n) := by
  rcases v_x with _ | x
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_n with _ | n
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_m with _ | m
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  simp only [leN_some, ltN_some, leZ_some, ltZ_some, leQ_some, ltQ_some, leR_some, ltR_some, powNN_some, powZN_some, powQN_some, powRN_some, Option.map_some', Option.map_some, div_one, Int.cast_zero, Int.cast_one] at hp0 hp1 ⊢
  have H0 := of_true hp0
  have H1 := of_true hp1
  exact decided (same_lt_below H0 H1)

theorem refines_real_indexed_le_same (v_x : Option (Ty.denote .real)) (v_n : Option (Ty.denote .natural)) (v_m : Option (Ty.denote .natural))
    (hp0 : Value.Refines (Value.lt (some (((1) : Int) : ℝ)) v_x) (some true)) :
    Value.Refines (Value.le (Functions.powRN.apply v_x v_n) (Functions.powRN.apply v_x v_m)) (Functions.leN.apply v_n v_m) := by
  rcases v_x with _ | x
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_n with _ | n
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_m with _ | m
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  simp only [leN_some, ltN_some, leZ_some, ltZ_some, leQ_some, ltQ_some, leR_some, ltR_some, powNN_some, powZN_some, powQN_some, powRN_some, Option.map_some', Option.map_some, div_one, Int.cast_zero, Int.cast_one] at hp0 ⊢
  have H0 := of_true hp0
  exact decided (same_le H0)

theorem refines_real_indexed_lt_same (v_x : Option (Ty.denote .real)) (v_n : Option (Ty.denote .natural)) (v_m : Option (Ty.denote .natural))
    (hp0 : Value.Refines (Value.lt (some (((1) : Int) : ℝ)) v_x) (some true)) :
    Value.Refines (Value.lt (Functions.powRN.apply v_x v_n) (Functions.powRN.apply v_x v_m)) (Functions.ltN.apply v_n v_m) := by
  rcases v_x with _ | x
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_n with _ | n
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_m with _ | m
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  simp only [leN_some, ltN_some, leZ_some, ltZ_some, leQ_some, ltQ_some, leR_some, ltR_some, powNN_some, powZN_some, powQN_some, powRN_some, Option.map_some', Option.map_some, div_one, Int.cast_zero, Int.cast_one] at hp0 ⊢
  have H0 := of_true hp0
  exact decided (same_lt H0)

theorem refines_real_indexed_le_same_below (v_x : Option (Ty.denote .real)) (v_n : Option (Ty.denote .natural)) (v_m : Option (Ty.denote .natural))
    (hp0 : Value.Refines (Value.lt (some (((0) : Int) : ℝ)) v_x) (some true))
    (hp1 : Value.Refines (Value.lt v_x (some (((1) : Int) : ℝ))) (some true)) :
    Value.Refines (Value.le (Functions.powRN.apply v_x v_n) (Functions.powRN.apply v_x v_m)) (Functions.leN.apply v_m v_n) := by
  rcases v_x with _ | x
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_n with _ | n
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_m with _ | m
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  simp only [leN_some, ltN_some, leZ_some, ltZ_some, leQ_some, ltQ_some, leR_some, ltR_some, powNN_some, powZN_some, powQN_some, powRN_some, Option.map_some', Option.map_some, div_one, Int.cast_zero, Int.cast_one] at hp0 hp1 ⊢
  have H0 := of_true hp0
  have H1 := of_true hp1
  exact decided (same_le_below H0 H1)

theorem refines_real_indexed_lt_same_below (v_x : Option (Ty.denote .real)) (v_n : Option (Ty.denote .natural)) (v_m : Option (Ty.denote .natural))
    (hp0 : Value.Refines (Value.lt (some (((0) : Int) : ℝ)) v_x) (some true))
    (hp1 : Value.Refines (Value.lt v_x (some (((1) : Int) : ℝ))) (some true)) :
    Value.Refines (Value.lt (Functions.powRN.apply v_x v_n) (Functions.powRN.apply v_x v_m)) (Functions.ltN.apply v_m v_n) := by
  rcases v_x with _ | x
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_n with _ | n
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_m with _ | m
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  simp only [leN_some, ltN_some, leZ_some, ltZ_some, leQ_some, ltQ_some, leR_some, ltR_some, powNN_some, powZN_some, powQN_some, powRN_some, Option.map_some', Option.map_some, div_one, Int.cast_zero, Int.cast_one] at hp0 hp1 ⊢
  have H0 := of_true hp0
  have H1 := of_true hp1
  exact decided (same_lt_below H0 H1)

theorem refines_natural_indexed_le_literal (v_x : Option (Ty.denote .natural)) (v_n : Option (Ty.denote .natural)) (v_c : Option (Ty.denote .natural)) (v_k : Nat)
    (hp0 : Value.Refines (Functions.ltN.apply (some ((1) : ℕ)) v_x) (some true))
    (hp1 : Value.Refines (Functions.leN.apply (v_x.map (fun x => x ^ v_k)) v_c) (some true))
    (hp2 : Value.Refines (Functions.ltN.apply v_c (v_x.map (fun x => x ^ (v_k + (1))))) (some true)) :
    Value.Refines (Functions.leN.apply (Functions.powNN.apply v_x v_n) v_c) (Functions.leN.apply v_n (some (v_k : ℕ))) := by
  rcases v_x with _ | x
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_n with _ | n
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_c with _ | c
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  simp only [leN_some, ltN_some, leZ_some, ltZ_some, leQ_some, ltQ_some, leR_some, ltR_some, powNN_some, powZN_some, powQN_some, powRN_some, Option.map_some', Option.map_some, div_one, Int.cast_zero, Int.cast_one] at hp0 hp1 hp2 ⊢
  have H0 := of_true hp0
  have H1 := of_true hp1
  have H2 := of_true hp2
  exact decided (le_literal H0 H1 H2)

theorem refines_natural_literal_le_indexed (v_x : Option (Ty.denote .natural)) (v_n : Option (Ty.denote .natural)) (v_c : Option (Ty.denote .natural)) (v_k : Nat)
    (hp0 : Value.Refines (Functions.ltN.apply (some ((1) : ℕ)) v_x) (some true))
    (hp1 : Value.Refines (Functions.ltN.apply (v_x.map (fun x => x ^ v_k)) v_c) (some true))
    (hp2 : Value.Refines (Functions.leN.apply v_c (v_x.map (fun x => x ^ (v_k + (1))))) (some true)) :
    Value.Refines (Functions.leN.apply v_c (Functions.powNN.apply v_x v_n)) (Functions.ltN.apply (some (v_k : ℕ)) v_n) := by
  rcases v_x with _ | x
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_n with _ | n
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_c with _ | c
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  simp only [leN_some, ltN_some, leZ_some, ltZ_some, leQ_some, ltQ_some, leR_some, ltR_some, powNN_some, powZN_some, powQN_some, powRN_some, Option.map_some', Option.map_some, div_one, Int.cast_zero, Int.cast_one] at hp0 hp1 hp2 ⊢
  have H0 := of_true hp0
  have H1 := of_true hp1
  have H2 := of_true hp2
  exact decided (literal_le H0 H1 H2)

theorem refines_rational_indexed_le_literal (v_x : Option (Ty.denote .rational)) (v_n : Option (Ty.denote .natural)) (v_c : Option (Ty.denote .rational)) (v_k : Nat)
    (hp0 : Value.Refines (Functions.ltQ.apply (some (((1) : ℚ) / (1))) v_x) (some true))
    (hp1 : Value.Refines (Functions.leQ.apply (v_x.map (fun x => x ^ v_k)) v_c) (some true))
    (hp2 : Value.Refines (Functions.ltQ.apply v_c (v_x.map (fun x => x ^ (v_k + (1))))) (some true)) :
    Value.Refines (Functions.leQ.apply (Functions.powQN.apply v_x v_n) v_c) (Functions.leN.apply v_n (some (v_k : ℕ))) := by
  rcases v_x with _ | x
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_n with _ | n
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_c with _ | c
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  simp only [leN_some, ltN_some, leZ_some, ltZ_some, leQ_some, ltQ_some, leR_some, ltR_some, powNN_some, powZN_some, powQN_some, powRN_some, Option.map_some', Option.map_some, div_one, Int.cast_zero, Int.cast_one] at hp0 hp1 hp2 ⊢
  have H0 := of_true hp0
  have H1 := of_true hp1
  have H2 := of_true hp2
  exact decided (le_literal H0 H1 H2)

theorem refines_rational_literal_le_indexed (v_x : Option (Ty.denote .rational)) (v_n : Option (Ty.denote .natural)) (v_c : Option (Ty.denote .rational)) (v_k : Nat)
    (hp0 : Value.Refines (Functions.ltQ.apply (some (((1) : ℚ) / (1))) v_x) (some true))
    (hp1 : Value.Refines (Functions.ltQ.apply (v_x.map (fun x => x ^ v_k)) v_c) (some true))
    (hp2 : Value.Refines (Functions.leQ.apply v_c (v_x.map (fun x => x ^ (v_k + (1))))) (some true)) :
    Value.Refines (Functions.leQ.apply v_c (Functions.powQN.apply v_x v_n)) (Functions.ltN.apply (some (v_k : ℕ)) v_n) := by
  rcases v_x with _ | x
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_n with _ | n
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_c with _ | c
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  simp only [leN_some, ltN_some, leZ_some, ltZ_some, leQ_some, ltQ_some, leR_some, ltR_some, powNN_some, powZN_some, powQN_some, powRN_some, Option.map_some', Option.map_some, div_one, Int.cast_zero, Int.cast_one] at hp0 hp1 hp2 ⊢
  have H0 := of_true hp0
  have H1 := of_true hp1
  have H2 := of_true hp2
  exact decided (literal_le H0 H1 H2)

theorem refines_rational_indexed_lt_literal (v_x : Option (Ty.denote .rational)) (v_n : Option (Ty.denote .natural)) (v_c : Option (Ty.denote .rational)) (v_k : Nat)
    (hp0 : Value.Refines (Functions.ltQ.apply (some (((1) : ℚ) / (1))) v_x) (some true))
    (hp1 : Value.Refines (Functions.ltQ.apply (v_x.map (fun x => x ^ v_k)) v_c) (some true))
    (hp2 : Value.Refines (Functions.leQ.apply v_c (v_x.map (fun x => x ^ (v_k + (1))))) (some true)) :
    Value.Refines (Functions.ltQ.apply (Functions.powQN.apply v_x v_n) v_c) (Functions.leN.apply v_n (some (v_k : ℕ))) := by
  rcases v_x with _ | x
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_n with _ | n
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_c with _ | c
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  simp only [leN_some, ltN_some, leZ_some, ltZ_some, leQ_some, ltQ_some, leR_some, ltR_some, powNN_some, powZN_some, powQN_some, powRN_some, Option.map_some', Option.map_some, div_one, Int.cast_zero, Int.cast_one] at hp0 hp1 hp2 ⊢
  have H0 := of_true hp0
  have H1 := of_true hp1
  have H2 := of_true hp2
  exact decided (lt_literal H0 H1 H2)

theorem refines_rational_literal_lt_indexed (v_x : Option (Ty.denote .rational)) (v_n : Option (Ty.denote .natural)) (v_c : Option (Ty.denote .rational)) (v_k : Nat)
    (hp0 : Value.Refines (Functions.ltQ.apply (some (((1) : ℚ) / (1))) v_x) (some true))
    (hp1 : Value.Refines (Functions.leQ.apply (v_x.map (fun x => x ^ v_k)) v_c) (some true))
    (hp2 : Value.Refines (Functions.ltQ.apply v_c (v_x.map (fun x => x ^ (v_k + (1))))) (some true)) :
    Value.Refines (Functions.ltQ.apply v_c (Functions.powQN.apply v_x v_n)) (Functions.ltN.apply (some (v_k : ℕ)) v_n) := by
  rcases v_x with _ | x
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_n with _ | n
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_c with _ | c
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  simp only [leN_some, ltN_some, leZ_some, ltZ_some, leQ_some, ltQ_some, leR_some, ltR_some, powNN_some, powZN_some, powQN_some, powRN_some, Option.map_some', Option.map_some, div_one, Int.cast_zero, Int.cast_one] at hp0 hp1 hp2 ⊢
  have H0 := of_true hp0
  have H1 := of_true hp1
  have H2 := of_true hp2
  exact decided (literal_lt H0 H1 H2)

theorem refines_rational_indexed_le_literal_below (v_x : Option (Ty.denote .rational)) (v_n : Option (Ty.denote .natural)) (v_c : Option (Ty.denote .rational)) (v_k : Nat)
    (hp0 : Value.Refines (Functions.ltQ.apply (some (((0) : ℚ) / (1))) v_x) (some true))
    (hp1 : Value.Refines (Functions.ltQ.apply v_x (some (((1) : ℚ) / (1)))) (some true))
    (hp2 : Value.Refines (Functions.leQ.apply (v_x.map (fun x => x ^ (v_k + (1)))) v_c) (some true))
    (hp3 : Value.Refines (Functions.ltQ.apply v_c (v_x.map (fun x => x ^ v_k))) (some true)) :
    Value.Refines (Functions.leQ.apply (Functions.powQN.apply v_x v_n) v_c) (Functions.ltN.apply (some (v_k : ℕ)) v_n) := by
  rcases v_x with _ | x
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_n with _ | n
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_c with _ | c
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  simp only [leN_some, ltN_some, leZ_some, ltZ_some, leQ_some, ltQ_some, leR_some, ltR_some, powNN_some, powZN_some, powQN_some, powRN_some, Option.map_some', Option.map_some, div_one, Int.cast_zero, Int.cast_one] at hp0 hp1 hp2 hp3 ⊢
  have H0 := of_true hp0
  have H1 := of_true hp1
  have H2 := of_true hp2
  have H3 := of_true hp3
  exact decided (le_literal_below H0 H1 H2 H3)

theorem refines_rational_indexed_lt_literal_below (v_x : Option (Ty.denote .rational)) (v_n : Option (Ty.denote .natural)) (v_c : Option (Ty.denote .rational)) (v_k : Nat)
    (hp0 : Value.Refines (Functions.ltQ.apply (some (((0) : ℚ) / (1))) v_x) (some true))
    (hp1 : Value.Refines (Functions.ltQ.apply v_x (some (((1) : ℚ) / (1)))) (some true))
    (hp2 : Value.Refines (Functions.ltQ.apply (v_x.map (fun x => x ^ (v_k + (1)))) v_c) (some true))
    (hp3 : Value.Refines (Functions.leQ.apply v_c (v_x.map (fun x => x ^ v_k))) (some true)) :
    Value.Refines (Functions.ltQ.apply (Functions.powQN.apply v_x v_n) v_c) (Functions.ltN.apply (some (v_k : ℕ)) v_n) := by
  rcases v_x with _ | x
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_n with _ | n
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_c with _ | c
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  simp only [leN_some, ltN_some, leZ_some, ltZ_some, leQ_some, ltQ_some, leR_some, ltR_some, powNN_some, powZN_some, powQN_some, powRN_some, Option.map_some', Option.map_some, div_one, Int.cast_zero, Int.cast_one] at hp0 hp1 hp2 hp3 ⊢
  have H0 := of_true hp0
  have H1 := of_true hp1
  have H2 := of_true hp2
  have H3 := of_true hp3
  exact decided (lt_literal_below H0 H1 H2 H3)

theorem refines_rational_literal_le_indexed_below (v_x : Option (Ty.denote .rational)) (v_n : Option (Ty.denote .natural)) (v_c : Option (Ty.denote .rational)) (v_k : Nat)
    (hp0 : Value.Refines (Functions.ltQ.apply (some (((0) : ℚ) / (1))) v_x) (some true))
    (hp1 : Value.Refines (Functions.ltQ.apply v_x (some (((1) : ℚ) / (1)))) (some true))
    (hp2 : Value.Refines (Functions.ltQ.apply (v_x.map (fun x => x ^ (v_k + (1)))) v_c) (some true))
    (hp3 : Value.Refines (Functions.leQ.apply v_c (v_x.map (fun x => x ^ v_k))) (some true)) :
    Value.Refines (Functions.leQ.apply v_c (Functions.powQN.apply v_x v_n)) (Functions.leN.apply v_n (some (v_k : ℕ))) := by
  rcases v_x with _ | x
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_n with _ | n
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_c with _ | c
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  simp only [leN_some, ltN_some, leZ_some, ltZ_some, leQ_some, ltQ_some, leR_some, ltR_some, powNN_some, powZN_some, powQN_some, powRN_some, Option.map_some', Option.map_some, div_one, Int.cast_zero, Int.cast_one] at hp0 hp1 hp2 hp3 ⊢
  have H0 := of_true hp0
  have H1 := of_true hp1
  have H2 := of_true hp2
  have H3 := of_true hp3
  exact decided (literal_le_below H0 H1 H2 H3)

theorem refines_rational_literal_lt_indexed_below (v_x : Option (Ty.denote .rational)) (v_n : Option (Ty.denote .natural)) (v_c : Option (Ty.denote .rational)) (v_k : Nat)
    (hp0 : Value.Refines (Functions.ltQ.apply (some (((0) : ℚ) / (1))) v_x) (some true))
    (hp1 : Value.Refines (Functions.ltQ.apply v_x (some (((1) : ℚ) / (1)))) (some true))
    (hp2 : Value.Refines (Functions.leQ.apply (v_x.map (fun x => x ^ (v_k + (1)))) v_c) (some true))
    (hp3 : Value.Refines (Functions.ltQ.apply v_c (v_x.map (fun x => x ^ v_k))) (some true)) :
    Value.Refines (Functions.ltQ.apply v_c (Functions.powQN.apply v_x v_n)) (Functions.leN.apply v_n (some (v_k : ℕ))) := by
  rcases v_x with _ | x
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_n with _ | n
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_c with _ | c
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  simp only [leN_some, ltN_some, leZ_some, ltZ_some, leQ_some, ltQ_some, leR_some, ltR_some, powNN_some, powZN_some, powQN_some, powRN_some, Option.map_some', Option.map_some, div_one, Int.cast_zero, Int.cast_one] at hp0 hp1 hp2 hp3 ⊢
  have H0 := of_true hp0
  have H1 := of_true hp1
  have H2 := of_true hp2
  have H3 := of_true hp3
  exact decided (literal_lt_below H0 H1 H2 H3)

theorem refines_rational_indexed_le_small (v_x : Option (Ty.denote .rational)) (v_n : Option (Ty.denote .natural)) (v_c : Option (Ty.denote .rational))
    (hp0 : Value.Refines (Functions.leQ.apply (some (((1) : ℚ) / (1))) v_x) (some true))
    (hp1 : Value.Refines (Functions.ltQ.apply v_c (some (((1) : ℚ) / (1)))) (some true)) :
    Value.Refines (Functions.leQ.apply (Functions.powQN.apply v_x v_n) v_c) (some false) := by
  rcases v_x with _ | x
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_n with _ | n
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_c with _ | c
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  simp only [leN_some, ltN_some, leZ_some, ltZ_some, leQ_some, ltQ_some, leR_some, ltR_some, powNN_some, powZN_some, powQN_some, powRN_some, Option.map_some', Option.map_some, div_one, Int.cast_zero, Int.cast_one] at hp0 hp1 ⊢
  have H0 := of_true hp0
  have H1 := of_true hp1
  exact fails (not_le.2 (H1.trans_le (one_le_pow₀ H0)))

theorem refines_rational_indexed_lt_small (v_x : Option (Ty.denote .rational)) (v_n : Option (Ty.denote .natural)) (v_c : Option (Ty.denote .rational))
    (hp0 : Value.Refines (Functions.leQ.apply (some (((1) : ℚ) / (1))) v_x) (some true))
    (hp1 : Value.Refines (Functions.leQ.apply v_c (some (((1) : ℚ) / (1)))) (some true)) :
    Value.Refines (Functions.ltQ.apply (Functions.powQN.apply v_x v_n) v_c) (some false) := by
  rcases v_x with _ | x
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_n with _ | n
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_c with _ | c
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  simp only [leN_some, ltN_some, leZ_some, ltZ_some, leQ_some, ltQ_some, leR_some, ltR_some, powNN_some, powZN_some, powQN_some, powRN_some, Option.map_some', Option.map_some, div_one, Int.cast_zero, Int.cast_one] at hp0 hp1 ⊢
  have H0 := of_true hp0
  have H1 := of_true hp1
  exact fails (not_lt.2 (H1.trans (one_le_pow₀ H0)))

theorem refines_rational_small_le_indexed (v_x : Option (Ty.denote .rational)) (v_n : Option (Ty.denote .natural)) (v_c : Option (Ty.denote .rational))
    (hp0 : Value.Refines (Functions.leQ.apply (some (((1) : ℚ) / (1))) v_x) (some true))
    (hp1 : Value.Refines (Functions.leQ.apply v_c (some (((1) : ℚ) / (1)))) (some true))
    (hp2 : Value.Defined v_n) :
    Value.Refines (Functions.leQ.apply v_c (Functions.powQN.apply v_x v_n)) (some true) := by
  rcases v_x with _ | x
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_n with _ | n
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_c with _ | c
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  simp only [leN_some, ltN_some, leZ_some, ltZ_some, leQ_some, ltQ_some, leR_some, ltR_some, powNN_some, powZN_some, powQN_some, powRN_some, Option.map_some', Option.map_some, div_one, Int.cast_zero, Int.cast_one] at hp0 hp1 ⊢
  have H0 := of_true hp0
  have H1 := of_true hp1
  exact holds (H1.trans (one_le_pow₀ H0))

theorem refines_rational_small_lt_indexed (v_x : Option (Ty.denote .rational)) (v_n : Option (Ty.denote .natural)) (v_c : Option (Ty.denote .rational))
    (hp0 : Value.Refines (Functions.leQ.apply (some (((1) : ℚ) / (1))) v_x) (some true))
    (hp1 : Value.Refines (Functions.ltQ.apply v_c (some (((1) : ℚ) / (1)))) (some true))
    (hp2 : Value.Defined v_n) :
    Value.Refines (Functions.ltQ.apply v_c (Functions.powQN.apply v_x v_n)) (some true) := by
  rcases v_x with _ | x
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_n with _ | n
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_c with _ | c
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  simp only [leN_some, ltN_some, leZ_some, ltZ_some, leQ_some, ltQ_some, leR_some, ltR_some, powNN_some, powZN_some, powQN_some, powRN_some, Option.map_some', Option.map_some, div_one, Int.cast_zero, Int.cast_one] at hp0 hp1 ⊢
  have H0 := of_true hp0
  have H1 := of_true hp1
  exact holds (H1.trans_le (one_le_pow₀ H0))

theorem refines_rational_indexed_le_large (v_x : Option (Ty.denote .rational)) (v_n : Option (Ty.denote .natural)) (v_c : Option (Ty.denote .rational))
    (hp0 : Value.Refines (Functions.leQ.apply (some (((0) : ℚ) / (1))) v_x) (some true))
    (hp1 : Value.Refines (Functions.leQ.apply v_x (some (((1) : ℚ) / (1)))) (some true))
    (hp2 : Value.Refines (Functions.leQ.apply (some (((1) : ℚ) / (1))) v_c) (some true))
    (hp3 : Value.Defined v_n) :
    Value.Refines (Functions.leQ.apply (Functions.powQN.apply v_x v_n) v_c) (some true) := by
  rcases v_x with _ | x
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_n with _ | n
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_c with _ | c
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  simp only [leN_some, ltN_some, leZ_some, ltZ_some, leQ_some, ltQ_some, leR_some, ltR_some, powNN_some, powZN_some, powQN_some, powRN_some, Option.map_some', Option.map_some, div_one, Int.cast_zero, Int.cast_one] at hp0 hp1 hp2 ⊢
  have H0 := of_true hp0
  have H1 := of_true hp1
  have H2 := of_true hp2
  exact holds ((pow_le_one₀ H0 H1).trans H2)

theorem refines_rational_indexed_lt_large (v_x : Option (Ty.denote .rational)) (v_n : Option (Ty.denote .natural)) (v_c : Option (Ty.denote .rational))
    (hp0 : Value.Refines (Functions.leQ.apply (some (((0) : ℚ) / (1))) v_x) (some true))
    (hp1 : Value.Refines (Functions.leQ.apply v_x (some (((1) : ℚ) / (1)))) (some true))
    (hp2 : Value.Refines (Functions.ltQ.apply (some (((1) : ℚ) / (1))) v_c) (some true))
    (hp3 : Value.Defined v_n) :
    Value.Refines (Functions.ltQ.apply (Functions.powQN.apply v_x v_n) v_c) (some true) := by
  rcases v_x with _ | x
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_n with _ | n
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_c with _ | c
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  simp only [leN_some, ltN_some, leZ_some, ltZ_some, leQ_some, ltQ_some, leR_some, ltR_some, powNN_some, powZN_some, powQN_some, powRN_some, Option.map_some', Option.map_some, div_one, Int.cast_zero, Int.cast_one] at hp0 hp1 hp2 ⊢
  have H0 := of_true hp0
  have H1 := of_true hp1
  have H2 := of_true hp2
  exact holds ((pow_le_one₀ H0 H1).trans_lt H2)

theorem refines_rational_large_le_indexed (v_x : Option (Ty.denote .rational)) (v_n : Option (Ty.denote .natural)) (v_c : Option (Ty.denote .rational))
    (hp0 : Value.Refines (Functions.leQ.apply (some (((0) : ℚ) / (1))) v_x) (some true))
    (hp1 : Value.Refines (Functions.leQ.apply v_x (some (((1) : ℚ) / (1)))) (some true))
    (hp2 : Value.Refines (Functions.ltQ.apply (some (((1) : ℚ) / (1))) v_c) (some true)) :
    Value.Refines (Functions.leQ.apply v_c (Functions.powQN.apply v_x v_n)) (some false) := by
  rcases v_x with _ | x
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_n with _ | n
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_c with _ | c
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  simp only [leN_some, ltN_some, leZ_some, ltZ_some, leQ_some, ltQ_some, leR_some, ltR_some, powNN_some, powZN_some, powQN_some, powRN_some, Option.map_some', Option.map_some, div_one, Int.cast_zero, Int.cast_one] at hp0 hp1 hp2 ⊢
  have H0 := of_true hp0
  have H1 := of_true hp1
  have H2 := of_true hp2
  exact fails (not_le.2 ((pow_le_one₀ H0 H1).trans_lt H2))

theorem refines_rational_large_lt_indexed (v_x : Option (Ty.denote .rational)) (v_n : Option (Ty.denote .natural)) (v_c : Option (Ty.denote .rational))
    (hp0 : Value.Refines (Functions.leQ.apply (some (((0) : ℚ) / (1))) v_x) (some true))
    (hp1 : Value.Refines (Functions.leQ.apply v_x (some (((1) : ℚ) / (1)))) (some true))
    (hp2 : Value.Refines (Functions.leQ.apply (some (((1) : ℚ) / (1))) v_c) (some true)) :
    Value.Refines (Functions.ltQ.apply v_c (Functions.powQN.apply v_x v_n)) (some false) := by
  rcases v_x with _ | x
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_n with _ | n
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_c with _ | c
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  simp only [leN_some, ltN_some, leZ_some, ltZ_some, leQ_some, ltQ_some, leR_some, ltR_some, powNN_some, powZN_some, powQN_some, powRN_some, Option.map_some', Option.map_some, div_one, Int.cast_zero, Int.cast_one] at hp0 hp1 hp2 ⊢
  have H0 := of_true hp0
  have H1 := of_true hp1
  have H2 := of_true hp2
  exact fails (not_lt.2 ((pow_le_one₀ H0 H1).trans H2))

theorem refines_rational_indexed_le_nonpositive (v_x : Option (Ty.denote .rational)) (v_n : Option (Ty.denote .natural)) (v_c : Option (Ty.denote .rational))
    (hp0 : Value.Refines (Functions.ltQ.apply (some (((0) : ℚ) / (1))) v_x) (some true))
    (hp1 : Value.Refines (Functions.leQ.apply v_c (some (((0) : ℚ) / (1)))) (some true)) :
    Value.Refines (Functions.leQ.apply (Functions.powQN.apply v_x v_n) v_c) (some false) := by
  rcases v_x with _ | x
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_n with _ | n
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_c with _ | c
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  simp only [leN_some, ltN_some, leZ_some, ltZ_some, leQ_some, ltQ_some, leR_some, ltR_some, powNN_some, powZN_some, powQN_some, powRN_some, Option.map_some', Option.map_some, div_one, Int.cast_zero, Int.cast_one] at hp0 hp1 ⊢
  have H0 := of_true hp0
  have H1 := of_true hp1
  exact fails (not_le.2 (H1.trans_lt (pow_pos H0 _)))

theorem refines_rational_indexed_lt_nonpositive (v_x : Option (Ty.denote .rational)) (v_n : Option (Ty.denote .natural)) (v_c : Option (Ty.denote .rational))
    (hp0 : Value.Refines (Functions.leQ.apply (some (((0) : ℚ) / (1))) v_x) (some true))
    (hp1 : Value.Refines (Functions.leQ.apply v_c (some (((0) : ℚ) / (1)))) (some true)) :
    Value.Refines (Functions.ltQ.apply (Functions.powQN.apply v_x v_n) v_c) (some false) := by
  rcases v_x with _ | x
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_n with _ | n
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_c with _ | c
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  simp only [leN_some, ltN_some, leZ_some, ltZ_some, leQ_some, ltQ_some, leR_some, ltR_some, powNN_some, powZN_some, powQN_some, powRN_some, Option.map_some', Option.map_some, div_one, Int.cast_zero, Int.cast_one] at hp0 hp1 ⊢
  have H0 := of_true hp0
  have H1 := of_true hp1
  exact fails (not_lt.2 (H1.trans (pow_nonneg H0 _)))

theorem refines_rational_nonpositive_le_indexed (v_x : Option (Ty.denote .rational)) (v_n : Option (Ty.denote .natural)) (v_c : Option (Ty.denote .rational))
    (hp0 : Value.Refines (Functions.leQ.apply (some (((0) : ℚ) / (1))) v_x) (some true))
    (hp1 : Value.Refines (Functions.leQ.apply v_c (some (((0) : ℚ) / (1)))) (some true))
    (hp2 : Value.Defined v_n) :
    Value.Refines (Functions.leQ.apply v_c (Functions.powQN.apply v_x v_n)) (some true) := by
  rcases v_x with _ | x
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_n with _ | n
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_c with _ | c
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  simp only [leN_some, ltN_some, leZ_some, ltZ_some, leQ_some, ltQ_some, leR_some, ltR_some, powNN_some, powZN_some, powQN_some, powRN_some, Option.map_some', Option.map_some, div_one, Int.cast_zero, Int.cast_one] at hp0 hp1 ⊢
  have H0 := of_true hp0
  have H1 := of_true hp1
  exact holds (H1.trans (pow_nonneg H0 _))

theorem refines_rational_nonpositive_lt_indexed (v_x : Option (Ty.denote .rational)) (v_n : Option (Ty.denote .natural)) (v_c : Option (Ty.denote .rational))
    (hp0 : Value.Refines (Functions.ltQ.apply (some (((0) : ℚ) / (1))) v_x) (some true))
    (hp1 : Value.Refines (Functions.leQ.apply v_c (some (((0) : ℚ) / (1)))) (some true))
    (hp2 : Value.Defined v_n) :
    Value.Refines (Functions.ltQ.apply v_c (Functions.powQN.apply v_x v_n)) (some true) := by
  rcases v_x with _ | x
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_n with _ | n
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  rcases v_c with _ | c
  · refine fun w hw => ?_; simp [Function2.apply, Value.le, Value.lt] at hw
  simp only [leN_some, ltN_some, leZ_some, ltZ_some, leQ_some, ltQ_some, leR_some, ltR_some, powNN_some, powZN_some, powQN_some, powRN_some, Option.map_some', Option.map_some, div_one, Int.cast_zero, Int.cast_one] at hp0 hp1 ⊢
  have H0 := of_true hp0
  have H1 := of_true hp1
  exact holds (H1.trans_lt (pow_pos H0 _))

theorem refines_real_log_indexed_power (v_x : Option (Ty.denote .real)) (v_n : Option (Ty.denote .natural))
    (hp0 : Value.Refines (Value.lt (some (((0) : Int) : ℝ)) v_x) (some true)) :
    Value.Refines (Functions.logR.apply (Functions.powRN.apply v_x v_n)) (Value.mul (Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply v_n))) (Functions.logR.apply v_x)) := by
  rcases v_x with _ | x
  · refine fun w hw => ?_; simp [Function2.apply, Function1.apply] at hw
  rcases v_n with _ | n
  · refine fun w hw => ?_; simp [Function2.apply, Function1.apply] at hw
  simp only [ltR_some, Int.cast_zero] at hp0
  have H0 := of_true hp0
  refine refines_of_eq ?_
  simp [Function2.apply, Function1.apply, Functions.powRN, Functions.logR, Functions.castNZ, Functions.castZQ, Functions.castQR, Value.mul, H0, pow_pos H0 n, Real.log_pow]

theorem refines_real_log_signed_indexed_power (v_x : Option (Ty.denote .real)) (v_k : Option (Ty.denote .integer))
    (hp0 : Value.Refines (Value.lt (some (((0) : Int) : ℝ)) v_x) (some true)) :
    Value.Refines (Functions.logR.apply (Functions.powRZ.apply v_x v_k)) (Value.mul (Functions.castQR.apply (Functions.castZQ.apply v_k)) (Functions.logR.apply v_x)) := by
  rcases v_x with _ | x
  · refine fun w hw => ?_; simp [Function2.apply, Function1.apply] at hw
  rcases v_k with _ | k
  · refine fun w hw => ?_; simp [Function2.apply, Function1.apply] at hw
  simp only [ltR_some, Int.cast_zero] at hp0
  have H0 := of_true hp0
  refine refines_of_eq ?_
  simp [Function2.apply, Function1.apply, Functions.powRZ, Functions.logR, Functions.castZQ, Functions.castQR, Value.mul, H0, H0.ne', zpow_pos H0 k, Real.log_zpow]

theorem refines_real_sqrt_indexed_power (v_x : Option (Ty.denote .real)) (v_n : Option (Ty.denote .natural))
    (hp0 : Value.Refines (Value.le (some (((0) : Int) : ℝ)) v_x) (some true)) :
    Value.Refines (Functions.sqrtR.apply (Functions.powRN.apply v_x v_n)) (Functions.powRN.apply (Functions.sqrtR.apply v_x) v_n) := by
  rcases v_x with _ | x
  · refine fun w hw => ?_; simp [Function2.apply, Function1.apply] at hw
  rcases v_n with _ | n
  · refine fun w hw => ?_; simp [Function2.apply, Function1.apply] at hw
  simp only [leR_some, Int.cast_zero] at hp0
  have H0 := of_true hp0
  have h : ((Real.sqrt x)^n)^2 = x^n := by rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt H0]
  have e : Real.sqrt (x^n) = (Real.sqrt x)^n := by rw [← h, Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg x) n)]
  refine refines_of_eq ?_
  simp [Function2.apply, Function1.apply, Functions.powRN, Functions.sqrtR, H0, pow_nonneg H0 n, e]

end QSym.Value
