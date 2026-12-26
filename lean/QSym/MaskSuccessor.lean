import QSym.Functions

/-! Terms under the test that a natural n is not zero, with n as m+1: what reads n-1
reads m there, which is never missing. -/

namespace QSym.Value.Successor

theorem under {α : Type} [Zero α] {n : Option ℕ} {F G : Option ℕ → Option α} (h : ∀ m : ℕ, F (Functions.addN.apply (some m) (some 1)) = G (some m)) :
    Value.mask (Functions.nonzeroN.apply n) (F n) = Value.mask (Functions.nonzeroN.apply n) (G (Functions.subN.apply n (some 1))) := by
  rcases n with _ | _ | m
  · simp [Function1.apply, Value.mask]
  · simp [Function1.apply, Functions.nonzeroN, Value.mask]
  · have e : Functions.addN.apply (some m) (some 1) = some (m+1) := by simp [Function2.apply, Functions.addN]
    have e' : Functions.subN.apply (some (m+1)) (some 1) = some m := by simp [Function2.apply, Functions.subN]
    rw [e', ← h m, e]

end QSym.Value.Successor
