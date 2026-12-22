import QSym.SetFixedTuple

/-! A recursion that tests its own values is there where the tests and all that
they choose from are, whichever of it they choose: a set within its domain,
which is all of it where that set is. -/

namespace QSym.SetFixed

/-- Where the calls below an argument give the predicate at each argument, and
the predicate gives the rows, the recursion is there at every argument. -/
theorem domain_univ_within (p : Recursion.Program ℕ β β) (d : Predicate ℕ) (f : Option (ℕ → Option β))
    (hf : f = some (FixedPoint.value p.functional))
    (hd : ∀ g x, d.eval {y | Value.Defined (g y)} x → Value.Defined (p.eval g x))
    (hr : ∀ n, d.eval {m | m < n} n) : Binding.inputDomain f = some Set.univ := by
  subst hf
  have total : ∀ n, Value.Defined (FixedPoint.value p.functional n) := fun n => by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have h := hd (FixedPoint.value p.functional) n (d.monotone (fun m (hm : m < n) => ih m hm) (hr n))
      rw [p.unfold n] at h
      exact h
  refine congrArg some (Set.eq_univ_of_forall fun n => ?_)
  obtain ⟨v, hv⟩ := total n
  show ((some (FixedPoint.value p.functional)).bind (fun g => g n)).isSome
  simp [hv]

theorem within_choice {α : Type} {p : Option Bool} {a b : Option α} {P A B : Prop}
    (hp : P → Value.Defined p) (ha : A → Value.Defined a) (hb : B → Value.Defined b) (h : (P ∧ A) ∧ B) :
    Value.Defined (Binding.conditionalValue p a b) := by
  obtain ⟨c, rfl⟩ := hp h.1.1
  cases c
  · exact hb h.2
  · exact ha h.1.2

theorem within_cases {α : Type} {p : Option Bool} {a b : Option α} {A B : Prop}
    (ha : A → Value.Defined a) (hb : B → Value.Defined b) (h : (p = some true ∧ A) ∨ (p = some false ∧ B)) :
    Value.Defined (Binding.conditionalValue p a b) :=
  (defined_choice p a b).mpr (h.imp (And.imp id ha) (And.imp id hb))

theorem within_mask {α : Type} [Zero α] {p : Option Bool} {a : Option α} {P A : Prop}
    (hp : P → Value.Defined p) (ha : A → Value.Defined a) (h : P ∧ A) : Value.Defined (Value.mask p a) := by
  obtain ⟨c, rfl⟩ := hp h.1
  obtain ⟨v, rfl⟩ := ha h.2
  cases c <;> exact ⟨_, rfl⟩

theorem within_and {p q : Option Bool} {P Q : Prop}
    (hp : P → Value.Defined p) (hq : Q → Value.Defined q) (h : P ∧ Q) : Value.Defined (Value.and p q) := by
  obtain ⟨c, rfl⟩ := hp h.1
  obtain ⟨v, rfl⟩ := hq h.2
  cases c <;> cases v <;> exact ⟨_, rfl⟩

theorem within_or {p q : Option Bool} {P Q : Prop}
    (hp : P → Value.Defined p) (hq : Q → Value.Defined q) (h : P ∧ Q) : Value.Defined (Value.or p q) := by
  obtain ⟨c, rfl⟩ := hp h.1
  obtain ⟨v, rfl⟩ := hq h.2
  cases c <;> cases v <;> exact ⟨_, rfl⟩

end QSym.SetFixed
