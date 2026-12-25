import QSym.RecursionEmpty
import QSym.NaturalLog

/-! Functions of a natural that agree at 0 and above it. -/

namespace QSym.Recursion

/-- Two functions of a natural that are the same at 0 and, applied to it, at m+1. -/
theorem index_cases {α : Type} {f g : Option ℕ → Option α} (first : f (some 0) = g (some 0))
    (next : ∀ m : ℕ, (Functions.addN.apply (some m) (some 1)).bind (fun x => f (some x)) =
      (Functions.addN.apply (some m) (some 1)).bind (fun x => g (some x))) (n : ℕ) :
    f (some n) = g (some n) := by
  cases n with
  | zero => exact first
  | succ m => have h := next m; rw [Value.NaturalLog.addN_some] at h; exact h

end QSym.Recursion
