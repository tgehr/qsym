import QSym.Binding

/-! The lesser and the greater of two values and an absolute value as sums of
the two sides of the order at which they turn. -/

namespace QSym.TurningCases
open Value Functions Binding

theorem lesser (x y : Option ℝ) : minR.apply x y = Value.add (Value.mask (Value.le x y) x) (Value.mask (Value.lt y x) y) := by
  cases x with
  | none => cases y <;> rfl
  | some a =>
    cases y with
    | none => rfl
    | some b =>
      by_cases h : a ≤ b
      · simp [Function2.apply, minR, Value.le, Value.lt, Value.mask, Value.add, h, not_lt_of_le h]
      · simp [Function2.apply, minR, Value.le, Value.lt, Value.mask, Value.add, h, lt_of_not_le h, min_eq_right (le_of_not_le h)]

theorem greater (x y : Option ℝ) : maxR.apply x y = Value.add (Value.mask (Value.le x y) y) (Value.mask (Value.lt y x) x) := by
  cases x with
  | none => cases y <;> rfl
  | some a =>
    cases y with
    | none => rfl
    | some b =>
      by_cases h : a ≤ b
      · simp [Function2.apply, maxR, Value.le, Value.lt, Value.mask, Value.add, h, not_lt_of_le h]
      · simp [Function2.apply, maxR, Value.le, Value.lt, Value.mask, Value.add, h, lt_of_not_le h, max_eq_left (le_of_not_le h)]

theorem absolute {z m : Option ℝ} (hz : z = some ((0 : ℚ) : ℝ)) (hm : m = some ((-1 : ℚ) : ℝ)) (x : Option ℝ) :
    Value.abs x = Value.add (Value.mask (Value.le z x) x) (Value.mask (Value.lt x z) (Value.mul m x)) := by
  subst hz hm
  cases x with
  | none => rfl
  | some a =>
    by_cases h : 0 ≤ a
    · simp [Value.abs, Value.le, Value.lt, Value.mask, Value.add, Value.mul, h, not_lt_of_le h, abs_of_nonneg h]
    · simp [Value.abs, Value.le, Value.lt, Value.mask, Value.add, Value.mul, h, lt_of_not_le h, abs_of_neg (lt_of_not_le h)]

end QSym.TurningCases
