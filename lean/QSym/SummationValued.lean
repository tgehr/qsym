import QSym.Summation
import QSym.Functions

/-! A finite sum whose terms all need a value that does not read the index: with
that value as a parameter, and applied to it where the range is not empty. -/
namespace QSym.SummationValued

variable {A K : Type} [AddCommMonoid K]

theorem range_valued (v : Option A) (B : Option A → ℕ → Option K) (h : v = none → ∀ i, B v i = none) (n : Option ℕ) :
    Summation.rangeValue (some (B v)) n =
      Value.mask (Functions.nonzeroN.apply n) (v.bind (fun x => Summation.rangeValue (some (B (some x))) n)) := by
  rcases n with _ | n
  · rfl
  rcases v with _ | x
  · rcases n with _ | n
    · simp [Summation.rangeValue, Summation.finite, Value.mask, Function1.apply, Functions.nonzeroN]
    · have e : Summation.finite (Finset.range (n+1)) (B none) = none := by
        rw [Summation.finite, if_neg]; intro all
        have := all 0 (Finset.mem_range.mpr (Nat.succ_pos n)); rw [h rfl 0] at this; exact absurd this (by simp)
      simp [Summation.rangeValue, e, Value.mask, Function1.apply, Functions.nonzeroN]
  · rcases n with _ | n
    · simp [Summation.rangeValue, Summation.finite, Value.mask, Function1.apply, Functions.nonzeroN]
    · simp [Summation.rangeValue, Value.mask, Function1.apply, Functions.nonzeroN]

end QSym.SummationValued
