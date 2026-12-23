import QSym.RecursionMoment

/-! Moments of draws under any weight that is there at every point, 0 at one
point and 1 at another, as the test that a point is zero is, or the truth of
a Boolean: the affine functions of such a weight are read at these two points
as those of the point itself are at 0 and 1. -/

namespace QSym.Recursion

/-- A weight whose definedness reads true at every point has a value there. -/
theorem weight_total {β : Type} {w : β → Option ℝ}
    (h : (some fun v => Binding.definedValue (w v) : Option (β → Option Bool)) = some fun _ => some true) :
    ∀ x, ∃ r, w x = some r := fun x => by
  have h' := congrFun (Option.some.inj h) x
  cases hw : w x with
  | none => simp [Binding.definedValue, hw] at h'
  | some r => exact ⟨r, rfl⟩

/-- A power of the point as its weight, at zero and at one. -/
theorem weight_power_zero (k : ℕ) (h : k ≠ 0) : some (((0 : ℤ) : ℝ) ^ k) = some (0 : ℝ) := by simp [h]

theorem weight_power_one (k : ℕ) : some (((1 : ℤ) : ℝ) ^ k) = some (1 : ℝ) := by simp

/-- Two values that agree where the weight of a point is not zero and where it
is, as the masks of the two by either test do, agree. -/
theorem split_weight {w : Option ℝ} (hw : ∃ r, w = some r) {x y : Option ℝ}
    (h1 : Value.mask (Value.nonzero w) x = Value.mask (Value.nonzero w) y)
    (h2 : Value.mask (Value.not (Value.nonzero w)) x = Value.mask (Value.not (Value.nonzero w)) y) : x = y := by
  obtain ⟨r, rfl⟩ := hw
  by_cases hr : r = 0
  · simpa [Value.nonzero, Value.not, Value.mask, hr] using h2
  · simpa [Value.nonzero, Value.not, Value.mask, hr] using h1

/-- The mask of a value is that multiple of the mask of one. -/
theorem mask_unit (c : Option Bool) {q one : Option ℝ} {r : ℝ} (hq : q = some r) (h1 : one = some 1) :
    Value.mask c q = Value.mul (Value.mask c one) q := by
  subst hq h1
  rcases c with _ | _ | _ <;> simp [Value.mask, Value.mul]

end QSym.Recursion
