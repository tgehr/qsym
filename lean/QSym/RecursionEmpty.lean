import QSym.RecursionPeel

/-! A test of a natural that fails at 0 alone goes before a term that is what
stands beside it, or nothing, there, as n≠0 before a sum over what is below n. -/

namespace QSym.Recursion

/-- The term at 0 is 0. -/
theorem tested_empty {α : Type} [Zero α] {p : ℕ → Option Bool} {t : ℕ → Option α}
    (hp : ∀ n, p n = Value.not (Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply (some n))))) (h : t 0 = some 0) (n : ℕ) :
    Value.mask (p n) (t n) = t n := by
  rw [hp]
  cases n with
  | zero => rw [h]; simp [Function1.apply, Functions.nonzeroZ, Functions.castNZ, Value.not, Value.mask]
  | succ n =>
    have e : Functions.nonzeroZ.apply (Functions.castNZ.apply (some (n+1))) = some true := by
      simp [Function1.apply, Functions.nonzeroZ, Functions.castNZ]; omega
    rw [e]; rfl

/-- The term at 0 is the one beside it there. -/
theorem joined_empty {α : Type} [AddZeroClass α] {add : Option α → Option α → Option α} (ha : add = Value.add) {p q : ℕ → Option Bool} {s t : ℕ → Option α}
    (hq : ∀ n, q n = Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply (some n))))
    (hp : ∀ n, p n = Value.not (Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply (some n))))) (h : s 0 = t 0) (n : ℕ) :
    add (Value.mask (q n) (s n)) (Value.mask (p n) (t n)) = t n := by
  subst ha
  rw [hp, hq]
  cases n with
  | zero =>
    have e : Functions.nonzeroZ.apply (Functions.castNZ.apply (some 0)) = some false := by simp [Function1.apply, Functions.nonzeroZ, Functions.castNZ]
    rw [e, h]; show Value.add (t 0) (some 0) = t 0
    cases t 0 <;> simp [Value.add]
  | succ n =>
    have e : Functions.nonzeroZ.apply (Functions.castNZ.apply (some (n+1))) = some true := by
      simp [Function1.apply, Functions.nonzeroZ, Functions.castNZ]; omega
    rw [e]; show Value.add (some 0) (t (n+1)) = t (n+1)
    cases t (n+1) <;> simp [Value.add]

/-- So with the two terms the other way round. -/
theorem joined_empty_flipped {α : Type} [AddZeroClass α] {add : Option α → Option α → Option α} (ha : add = Value.add) {p q : ℕ → Option Bool} {s t : ℕ → Option α}
    (hq : ∀ n, q n = Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply (some n))))
    (hp : ∀ n, p n = Value.not (Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply (some n))))) (h : s 0 = t 0) (n : ℕ) :
    add (Value.mask (p n) (t n)) (Value.mask (q n) (s n)) = t n := by
  subst ha
  rw [hp, hq]
  cases n with
  | zero =>
    have e : Functions.nonzeroZ.apply (Functions.castNZ.apply (some 0)) = some false := by simp [Function1.apply, Functions.nonzeroZ, Functions.castNZ]
    rw [e, h]; show Value.add (some 0) (t 0) = t 0
    cases t 0 <;> simp [Value.add]
  | succ n =>
    have e : Functions.nonzeroZ.apply (Functions.castNZ.apply (some (n+1))) = some true := by
      simp [Function1.apply, Functions.nonzeroZ, Functions.castNZ]; omega
    rw [e]; show Value.add (t (n+1)) (some 0) = t (n+1)
    cases t (n+1) <;> simp [Value.add]

end QSym.Recursion
