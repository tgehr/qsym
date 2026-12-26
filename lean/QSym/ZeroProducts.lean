import QSym.Functions

/-! A product of zero and a value that is there is that zero. -/
namespace QSym.ZeroProducts

theorem left {α : Type} [MulZeroClass α] {op : Option α → Option α → Option α} (hop : ∀ a b, op (some a) (some b) = some (a * b))
    {z x : Option α} (hz : z = some 0) (hx : ∃ a, x = some a) : op z x = z := by
  obtain ⟨a, rfl⟩ := hx; subst hz; rw [hop, zero_mul]
theorem right {α : Type} [MulZeroClass α] {op : Option α → Option α → Option α} (hop : ∀ a b, op (some a) (some b) = some (a * b))
    {z x : Option α} (hz : z = some 0) (hx : ∃ a, x = some a) : op x z = z := by
  obtain ⟨a, rfl⟩ := hx; subst hz; rw [hop, mul_zero]

theorem mulN (a b : ℕ) : Functions.mulN.apply (some a) (some b) = some (a * b) := by simp [Function2.apply, Functions.mulN]
theorem mulZ (a b : ℤ) : Functions.mulZ.apply (some a) (some b) = some (a * b) := by simp [Function2.apply, Functions.mulZ]
theorem mulQ (a b : ℚ) : Functions.mulQ.apply (some a) (some b) = some (a * b) := by simp [Function2.apply, Functions.mulQ]
theorem mulR (a b : ℝ) : Value.mul (some a) (some b) = some (a * b) := rfl
theorem zeroR : (some ((0 : ℚ) : ℝ)) = some (0 : ℝ) := congrArg some Rat.cast_zero
theorem zeroQ : some ((0) / (1) : ℚ) = some (0 : ℚ) := by simp

end QSym.ZeroProducts
