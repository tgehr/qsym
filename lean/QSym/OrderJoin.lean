import QSym.RefinementBase
import QSym.Functions

/-! A half line of rationals joined with its end, and without its end. -/
namespace QSym.Value.OrderJoin
open Functions

theorem missing {α : Type} (y : Option α) : Refines none y := fun _ h => by cases h
noncomputable abbrev minusQ (x : Option ℚ) : Option ℚ := mulQ.apply (some (((-1) : ℚ) / (1))) x
theorem leQ_some (a b : ℚ) : leQ.apply (some a) (some b) = some (decide (a ≤ b)) := by simp [Function2.apply, leQ]
theorem ltQ_some (a b : ℚ) : ltQ.apply (some a) (some b) = some (decide (a < b)) := by simp [Function2.apply, ltQ]
theorem nonzeroQ_some (a : ℚ) : nonzeroQ.apply (some a) = some (decide (a ≠ 0)) := by simp [Function1.apply, nonzeroQ]
theorem differenceQ_some (a b : ℚ) : addQ.apply (some a) (minusQ (some b)) = some (a - b) := by
  simp [Function2.apply, addQ, mulQ, sub_eq_add_neg]
theorem not_decide {p q : Prop} {d : Decidable p} {e : Decidable q} (h : p ↔ ¬q) : not (some (@decide p d)) = some (@decide q e) := by
  by_cases hq : q <;> simp [not, hq, h]
theorem equalQ {a b : ℚ} (h : Refines (not (nonzeroQ.apply (addQ.apply (some a) (minusQ (some b))))) (some true)) : a = b := by
  rw [differenceQ_some, nonzeroQ_some] at h
  by_contra n
  have : a - b ≠ 0 := sub_ne_zero.mpr n
  simp [not, this] at h
  exact absurd (h _ rfl) (by simp)

end QSym.Value.OrderJoin
namespace QSym.Value
open OrderJoin Functions

theorem refines_rational_weak_apart (x y d : Option ℚ)
    (h : Refines (not (nonzeroQ.apply (addQ.apply d (minusQ (addQ.apply x (minusQ y)))))) (some true)) :
    Refines (and (leQ.apply x y) (nonzeroQ.apply d)) (ltQ.apply x y) := by
  rcases x with _ | x
  · exact missing _
  rcases y with _ | y
  · exact missing _
  rcases d with _ | d
  · rw [leQ_some]; by_cases c : x ≤ y
    · simp only [c, decide_true]; exact missing _
    · rw [ltQ_some]; simp only [c, decide_false]; exact refines_of_eq (congrArg some (by simp [not_lt.mpr (le_of_lt (not_le.mp c))]))
  rw [differenceQ_some] at h; have e := equalQ h; subst e
  rw [leQ_some, nonzeroQ_some, ltQ_some]
  refine refines_of_eq ?_
  by_cases c : x ≤ y
  · by_cases k : x = y
    · subst k; simp [and]
    · have l : x < y := lt_of_le_of_ne c k
      simp [and, c, l, sub_ne_zero.mpr k]
  · simp [and, c, not_lt.mpr (le_of_lt (not_le.mp c))]

theorem refines_rational_apart_weak (x y d : Option ℚ)
    (h : Refines (not (nonzeroQ.apply (addQ.apply d (minusQ (addQ.apply x (minusQ y)))))) (some true)) (hx : Defined x) (hy : Defined y) :
    Refines (and (nonzeroQ.apply d) (leQ.apply x y)) (ltQ.apply x y) := by
  obtain ⟨x, rfl⟩ := hx; obtain ⟨y, rfl⟩ := hy
  rcases d with _ | d
  · exact missing _
  rw [differenceQ_some] at h; have e := equalQ h; subst e
  rw [leQ_some, nonzeroQ_some, ltQ_some]
  refine refines_of_eq ?_
  by_cases k : x = y
  · subst k; simp [and]
  · have s := sub_ne_zero.mpr k
    by_cases c : x ≤ y
    · simp [and, c, lt_of_le_of_ne c k, s]
    · simp [and, c, not_lt.mpr (le_of_lt (not_le.mp c)), s]

private theorem join_open {x y d : ℚ} (e : d = 0 ↔ x = y) : (x < y ∨ d = 0) ↔ x ≤ y := by rw [e]; exact le_iff_lt_or_eq.symm

private theorem open_point (x y d : Option ℚ) (e : ∀ a b c, x = some a → y = some b → d = some c → (c = 0 ↔ a = b)) :
    Refines (or (ltQ.apply x y) (not (nonzeroQ.apply d))) (leQ.apply x y) := by
  rcases x with _ | x
  · exact missing _
  rcases y with _ | y
  · exact missing _
  rcases d with _ | d
  · rw [ltQ_some, leQ_some]; by_cases c : x < y
    · simp only [c, decide_true]; exact refines_of_eq (congrArg some (by simp [c.le]))
    · simp only [c, decide_false]; exact missing _
  have e := join_open (e _ _ _ rfl rfl rfl)
  rw [ltQ_some, nonzeroQ_some, leQ_some]
  refine refines_of_eq ?_
  by_cases c : x < y <;> by_cases k : d = 0 <;> simp [or, not, c, k, ← e]

private theorem point_open (x y d : Option ℚ) (hx : Defined x) (hy : Defined y) (e : ∀ a b c, x = some a → y = some b → d = some c → (c = 0 ↔ a = b)) :
    Refines (or (not (nonzeroQ.apply d)) (ltQ.apply x y)) (leQ.apply x y) := by
  obtain ⟨x, rfl⟩ := hx; obtain ⟨y, rfl⟩ := hy
  rcases d with _ | d
  · exact missing _
  have e := join_open (e _ _ _ rfl rfl rfl)
  rw [ltQ_some, nonzeroQ_some, leQ_some]
  refine refines_of_eq ?_
  by_cases c : x < y <;> by_cases k : d = 0 <;> simp [or, not, c, k, ← e]

private theorem from_difference {x y d : Option ℚ} (h : Refines (not (nonzeroQ.apply (addQ.apply d (minusQ (addQ.apply x (minusQ y)))))) (some true)) :
    ∀ a b c, x = some a → y = some b → d = some c → (c = 0 ↔ a = b) := by
  rintro a b c rfl rfl rfl
  rw [differenceQ_some] at h; rw [equalQ h]; exact sub_eq_zero

theorem refines_rational_open_point_join (x y d : Option ℚ)
    (h : Refines (not (nonzeroQ.apply (addQ.apply d (minusQ (addQ.apply x (minusQ y)))))) (some true)) :
    Refines (or (ltQ.apply x y) (not (nonzeroQ.apply d))) (leQ.apply x y) := open_point x y d (from_difference h)
theorem refines_rational_open_point_join_opposite (x y d : Option ℚ)
    (h : Refines (not (nonzeroQ.apply (addQ.apply d (minusQ (addQ.apply y (minusQ x)))))) (some true)) :
    Refines (or (ltQ.apply x y) (not (nonzeroQ.apply d))) (leQ.apply x y) :=
  open_point x y d (fun a b c ha hb hc => (from_difference h b a c hb ha hc).trans eq_comm)
theorem refines_rational_point_open_join (x y d : Option ℚ)
    (h : Refines (not (nonzeroQ.apply (addQ.apply d (minusQ (addQ.apply x (minusQ y)))))) (some true)) (hx : Defined x) (hy : Defined y) :
    Refines (or (not (nonzeroQ.apply d)) (ltQ.apply x y)) (leQ.apply x y) := point_open x y d hx hy (from_difference h)
theorem refines_rational_point_open_join_opposite (x y d : Option ℚ)
    (h : Refines (not (nonzeroQ.apply (addQ.apply d (minusQ (addQ.apply y (minusQ x)))))) (some true)) (hx : Defined x) (hy : Defined y) :
    Refines (or (not (nonzeroQ.apply d)) (ltQ.apply x y)) (leQ.apply x y) :=
  point_open x y d hx hy (fun a b c ha hb hc => (from_difference h b a c hb ha hc).trans eq_comm)

end QSym.Value
