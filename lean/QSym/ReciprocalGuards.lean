import QSym.Binding
import QSym.AxiomCheck

/-! Guards by the test that a natural is nonzero that a value makes redundant:
where the test fails, the reciprocal of the embedding of the natural in ℚ or ℝ
is missing, and so is a value that is strict in it. Such a test goes as a
conjunct of the guard of a value that is strict in the reciprocal, and inside
an operand of a sum or a product whose other operand is strict in it: where
the reciprocal is defined the test holds (`Ascent.absorb_left`/`_right`). -/
namespace QSym.ReciprocalGuards

theorem guard_none {α : Type} (p : Option Bool) : Binding.guardValue p (none : Option α) = none := by
  unfold Binding.guardValue; split <;> rfl

/-- Where a natural is not known to be nonzero, the reciprocals of its
embeddings are missing. -/
theorem real_none {n : Option ℕ} (h : Functions.nonzeroN.apply n ≠ some true) :
    Value.inv (Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply n))) = none := by
  rcases n with _ | _ | k
  · simp [Function1.apply, Value.inv]
  · simp [Function1.apply, Functions.castNZ, Functions.castZQ, Functions.castQR, Value.inv]
  · exact absurd (by simp [Function1.apply, Functions.nonzeroN]) h

theorem rational_none {n : Option ℕ} (h : Functions.nonzeroN.apply n ≠ some true) :
    Functions.invQ.apply (Functions.castZQ.apply (Functions.castNZ.apply n)) = none := by
  rcases n with _ | _ | k
  · simp [Function1.apply]
  · simp [Function1.apply, Functions.castNZ, Functions.castZQ, Functions.invQ]
  · exact absurd (by simp [Function1.apply, Functions.nonzeroN]) h

/-- A conjunct of a guard of a value that is missing where the conjunct
fails: the guard by the other conjunct. -/
theorem guard_and_left {β : Type} (p q : Option Bool) (e : Option β) (h : p ≠ some true → e = none) :
    Binding.guardValue (Value.and p q) e = Binding.guardValue q e := by
  by_cases hp : p = some true
  · subst hp; rfl
  · rw [h hp, guard_none, guard_none]

theorem guard_and_right {β : Type} (p q : Option Bool) (e : Option β) (h : q ≠ some true → e = none) :
    Binding.guardValue (Value.and p q) e = Binding.guardValue p e := by
  by_cases hq : q = some true
  · subst hq
    cases p with
    | none => rfl
    | some b => cases b <;> rfl
  · rw [h hq, guard_none, guard_none]

theorem guard_and_nonzero_left_real {β : Type} (n : Option ℕ) (q : Option Bool) (e : Option β)
    (h : Value.inv (Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply n))) = none → e = none) :
    Binding.guardValue (Value.and (Functions.nonzeroN.apply n) q) e = Binding.guardValue q e :=
  guard_and_left _ q e (fun hp => h (real_none hp))

theorem guard_and_nonzero_right_real {β : Type} (n : Option ℕ) (p : Option Bool) (e : Option β)
    (h : Value.inv (Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply n))) = none → e = none) :
    Binding.guardValue (Value.and p (Functions.nonzeroN.apply n)) e = Binding.guardValue p e :=
  guard_and_right p _ e (fun hq => h (real_none hq))

theorem guard_and_nonzero_left_rational {β : Type} (n : Option ℕ) (q : Option Bool) (e : Option β)
    (h : Functions.invQ.apply (Functions.castZQ.apply (Functions.castNZ.apply n)) = none → e = none) :
    Binding.guardValue (Value.and (Functions.nonzeroN.apply n) q) e = Binding.guardValue q e :=
  guard_and_left _ q e (fun hp => h (rational_none hp))

theorem guard_and_nonzero_right_rational {β : Type} (n : Option ℕ) (p : Option Bool) (e : Option β)
    (h : Functions.invQ.apply (Functions.castZQ.apply (Functions.castNZ.apply n)) = none → e = none) :
    Binding.guardValue (Value.and p (Functions.nonzeroN.apply n)) e = Binding.guardValue p e :=
  guard_and_right p _ e (fun hq => h (rational_none hq))

/-- Where the reciprocal of the embedding of a natural is defined, the natural
is nonzero, and a guard by that test, or by a conjunction with it, reads as
the rest. -/
theorem nonzero_of_real {n : Option ℕ} {v : ℝ}
    (hv : Value.inv (Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply n))) = some v) :
    Functions.nonzeroN.apply n = some true := by
  by_contra h; rw [real_none h] at hv; exact Option.noConfusion hv

theorem nonzero_of_rational {n : Option ℕ} {v : ℚ}
    (hv : Functions.invQ.apply (Functions.castZQ.apply (Functions.castNZ.apply n)) = some v) :
    Functions.nonzeroN.apply n = some true := by
  by_contra h; rw [rational_none h] at hv; exact Option.noConfusion hv

theorem guard_some {β : Type} {p : Option Bool} (hp : p = some true) (e : Option β) :
    Binding.guardValue p e = e := by
  subst hp; rfl

theorem guard_and_some_left {β : Type} {p : Option Bool} (hp : p = some true) (q : Option Bool) (e : Option β) :
    Binding.guardValue (Value.and p q) e = Binding.guardValue q e := by
  subst hp; rfl

theorem guard_and_some_right {β : Type} (p : Option Bool) {q : Option Bool} (hq : q = some true) (e : Option β) :
    Binding.guardValue (Value.and p q) e = Binding.guardValue p e := by
  subst hq
  cases p with
  | none => rfl
  | some b => cases b <;> rfl

theorem guard_nonzero_some_real {β : Type} (n : Option ℕ) {v : ℝ}
    (hv : Value.inv (Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply n))) = some v) (e : Option β) :
    Binding.guardValue (Functions.nonzeroN.apply n) e = e :=
  guard_some (nonzero_of_real hv) e

theorem guard_nonzero_some_rational {β : Type} (n : Option ℕ) {v : ℚ}
    (hv : Functions.invQ.apply (Functions.castZQ.apply (Functions.castNZ.apply n)) = some v) (e : Option β) :
    Binding.guardValue (Functions.nonzeroN.apply n) e = e :=
  guard_some (nonzero_of_rational hv) e

theorem guard_and_nonzero_some_left_real {β : Type} (n : Option ℕ) (q : Option Bool) {v : ℝ}
    (hv : Value.inv (Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply n))) = some v) (e : Option β) :
    Binding.guardValue (Value.and (Functions.nonzeroN.apply n) q) e = Binding.guardValue q e :=
  guard_and_some_left (nonzero_of_real hv) q e

theorem guard_and_nonzero_some_right_real {β : Type} (n : Option ℕ) (p : Option Bool) {v : ℝ}
    (hv : Value.inv (Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply n))) = some v) (e : Option β) :
    Binding.guardValue (Value.and p (Functions.nonzeroN.apply n)) e = Binding.guardValue p e :=
  guard_and_some_right p (nonzero_of_real hv) e

theorem guard_and_nonzero_some_left_rational {β : Type} (n : Option ℕ) (q : Option Bool) {v : ℚ}
    (hv : Functions.invQ.apply (Functions.castZQ.apply (Functions.castNZ.apply n)) = some v) (e : Option β) :
    Binding.guardValue (Value.and (Functions.nonzeroN.apply n) q) e = Binding.guardValue q e :=
  guard_and_some_left (nonzero_of_rational hv) q e

theorem guard_and_nonzero_some_right_rational {β : Type} (n : Option ℕ) (p : Option Bool) {v : ℚ}
    (hv : Functions.invQ.apply (Functions.castZQ.apply (Functions.castNZ.apply n)) = some v) (e : Option β) :
    Binding.guardValue (Value.and p (Functions.nonzeroN.apply n)) e = Binding.guardValue p e :=
  guard_and_some_right p (nonzero_of_rational hv) e

end QSym.ReciprocalGuards
