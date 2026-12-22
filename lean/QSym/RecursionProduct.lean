import QSym.RecursionPascal

/-! Recursions on the naturals whose value at n+1 is a factor, which reads n,
times the value at n: the value at 0 times the product of the factors, which is
the recursion with the value 1 at 0. -/

namespace QSym.Recursion

variable {α : Type}

/-- The values of a recursion that multiplies by the factor A n at n+1, where
some factors and the value C at 0 may be missing. -/
theorem product_value [CommSemiring α] {p q : Program ℕ α α} {mul : Option α → Option α → Option α} {A B : ℕ → Option α} {C : Option α}
    (hm : mul = Value.mul) (h0 : ∀ g, p.eval g 0 = C) (hs : ∀ g n, p.eval g (n+1) = mul (A n) (g n))
    (q0 : ∀ g, q.eval g 0 = some 1) (qs : ∀ g n, q.eval g (n+1) = mul (B n) (g n)) (h : ∀ n, A n = B n) (n : ℕ) :
    FixedPoint.value p.functional n = mul C (FixedPoint.value q.functional n) := by
  subst hm
  induction n with
  | zero =>
    rw [← p.unfold, h0, ← q.unfold, q0]
    cases C <;> simp [Value.mul]
  | succ n ih =>
    rw [← p.unfold, hs, ih, ← q.unfold (n+1), qs, h]
    generalize B n = a
    generalize FixedPoint.value q.functional n = x
    cases a <;> cases C <;> cases x <;> first | rfl | exact congrArg some (mul_left_comm _ _ _)

/-- The guard of a multiple of a value is one of its factor. -/
theorem guarded_factor [Mul α] {mul : Option α → Option α → Option α} (hm : mul = Value.mul) (p : Option Bool) {v A x : Option α}
    (h : v = mul A x) : Binding.guardValue p v = mul (Binding.guardValue p A) x := by
  subst hm; subst h
  rcases p with _ | b
  · rfl
  · cases b
    · rfl
    · rfl

end QSym.Recursion
