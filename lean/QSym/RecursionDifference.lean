import QSym.RecursionVerified

/-! Two values are equal where each plus the same third is zero, on a run of the
arguments of a recursion. -/
namespace QSym.Recursion

theorem same_beside {β : Type} [AddGroup β] {add : Option β → Option β → Option β} (ha : add = Value.add) {T : Option Bool} {x y w z c : Option β} {v : β}
    (hc : c = some v) (hx : Value.mask T (add x w) = z) (hy : Value.mask T (add y w) = z) (h0 : Value.mask T c = z) : Value.mask T x = Value.mask T y := by
  subst ha hc
  rcases T with _ | _ | _
  · rfl
  · rfl
  · simp only [Value.mask] at hx hy h0 ⊢
    subst h0
    rcases x with _ | x <;> rcases y with _ | y <;> rcases w with _ | w <;> simp [Value.add] at hx hy ⊢
    exact add_right_cancel (hx.trans hy.symm)

theorem same_beside_nat {add : Option ℤ → Option ℤ → Option ℤ} (ha : add = Value.add) {T : Option Bool} {x y : Option ℕ} {w z c : Option ℤ} {v : ℤ}
    (hc : c = some v) (hx : Value.mask T (add (Functions.castNZ.apply x) w) = z) (hy : Value.mask T (add (Functions.castNZ.apply y) w) = z) (h0 : Value.mask T c = z) :
    Value.mask T x = Value.mask T y := by
  have h := same_beside ha hc hx hy h0
  rcases T with _ | _ | _
  · rfl
  · rfl
  · simp only [Value.mask] at h ⊢
    rcases x with _ | x <;> rcases y with _ | y <;> simp [Function1.apply, Functions.castNZ] at h ⊢
    exact h

end QSym.Recursion
