import QSym.Accumulate

/-! A recursion on a counter and an accumulator that calls itself one below the
counter, at several accumulators, has the values of any function that its rows
keep: of a polynomial in the accumulator, with its coefficients as recursions
on the counter alone. -/

namespace QSym.Accumulate
open Recursion

variable {α R S : Type}

/-- The function `h` has the rows of a program on states that reads its
recursion one below the counter only. -/
theorem value_of_rows (p : Program α R R) (mk : ℕ → S → α) (cnt : α → ℕ) (acc : α → S)
    (hmk : ∀ x, mk (cnt x) (acc x) = x) (h : α → Option R)
    (h0 : ∀ g s, p.eval g (mk 0 s) = h (mk 0 s))
    (low : ∀ g k n s, (∀ t, g (mk n t) = k (mk n t)) → p.eval g (mk (n+1) s) = p.eval k (mk (n+1) s))
    (hs : ∀ n s, p.eval h (mk (n+1) s) = h (mk (n+1) s)) :
    FixedPoint.value p.functional = h := by
  have all (n : ℕ) : ∀ s, FixedPoint.value p.functional (mk n s) = h (mk n s) := by
    induction n with
    | zero => exact fun s => (value_unfold p _).trans (h0 _ s)
    | succ n ih => exact fun s => (value_unfold p _).trans ((low _ h n s ih).trans (hs n s))
  funext x
  rw [← hmk x]
  exact all _ _

/-- Two recursions that agree one below the counter agree at a call there. -/
theorem low_pair (g k : ℕ × (Fin 1 → S) → Option R) (n : ℕ) (h : ∀ t, g (pairState n t) = k (pairState n t))
    {w w' : Option S} (e : w = w') :
    (Tensor.pairValue (Functions.subN.apply (some (n+1)) (some 1)) (Tensor.consValue w Tensor.nilValue)).bind g =
      (Tensor.pairValue (Functions.subN.apply (some (n+1)) (some 1)) (Tensor.consValue w' Tensor.nilValue)).bind k := by
  subst e
  rw [call_pair, call_pair]
  exact congrArg w.bind (funext h)

theorem low_vector (g k : (Fin 2 → ℕ) → Option R) (n : ℕ) (h : ∀ t, g (vectorState n t) = k (vectorState n t))
    {w w' : Option ℕ} (e : w = w') :
    (Tensor.consValue (Functions.subN.apply (some (n+1)) (some 1)) (Tensor.consValue w Tensor.nilValue)).bind g =
      (Tensor.consValue (Functions.subN.apply (some (n+1)) (some 1)) (Tensor.consValue w' Tensor.nilValue)).bind k := by
  subst e
  rw [call_vector, call_vector]
  exact congrArg w.bind (funext h)

/-- The rows of a recursion on one index at an index that has a value are its
value there. -/
theorem solved_at (p : Program ℕ R R) (r : ℕ → Option R) (hr : ∀ m, r m = p.eval (FixedPoint.value p.functional) m)
    (o : Option ℕ) (m : ℕ) (ho : o = some m) : o.bind r = FixedPoint.value p.functional m := by
  subst ho
  exact (hr m).trans (value_unfold p m).symm

/-- Values that agree as ones of a larger sort agree. -/
theorem of_castNZ {x y : Option ℕ} (h : Functions.castNZ.apply x = Functions.castNZ.apply y) : x = y := by
  cases x <;> cases y <;> simp_all [Function1.apply, Functions.castNZ]

theorem of_castZQ {x y : Option ℤ} (h : Functions.castZQ.apply x = Functions.castZQ.apply y) : x = y := by
  cases x <;> cases y <;> simp_all [Function1.apply, Functions.castZQ]

theorem of_castQR {x y : Option ℚ} (h : Functions.castQR.apply x = Functions.castQR.apply y) : x = y := by
  cases x <;> cases y <;> simp_all [Function1.apply, Functions.castQR]

end QSym.Accumulate
