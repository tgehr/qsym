import QSym.Binding

/-! A guard by the test that an argument is in the domain of a function, as
the simplifier writes the definedness of a call, around a value that is
undefined where the call is: the value alone, also where the test is a
conjunct; and conjuncts that a conjunction beside them holds absorb. -/

namespace QSym.Binding

private theorem guard_none' {α : Type} (p : Option Bool) : guardValue p (none : Option α) = none := by
  unfold guardValue; split <;> rfl

theorem guard_member_domain {α β γ : Type} (f : Option (α → Option β)) (y : Option α) (e : Option γ)
    (h : f.bind (fun g => y.bind g) = none → e = none) :
    guardValue (memberValue (inputDomain f) y) e = e := by
  cases y with
  | none => rw [h (by cases f <;> rfl), guard_none']
  | some v =>
    cases f with
    | none => rw [h rfl, guard_none']
    | some g =>
      cases hg : g v with
      | none => rw [h (by simp [hg]), guard_none']
      | some w => simp [guardValue, memberValue, inputDomain, hg]

theorem guard_and_member_domain_left {α β γ : Type} (f : Option (α → Option β)) (y : Option α) (q : Option Bool)
    (e : Option γ) (h : f.bind (fun g => y.bind g) = none → e = none) :
    guardValue (Value.and (memberValue (inputDomain f) y) q) e = guardValue q e := by
  cases y with
  | none => rw [h (by cases f <;> rfl), guard_none', guard_none']
  | some v =>
    cases f with
    | none => rw [h rfl, guard_none', guard_none']
    | some g =>
      cases hg : g v with
      | none => rw [h (by simp [hg]), guard_none', guard_none']
      | some w => simp [memberValue, inputDomain, hg, Value.and]

theorem guard_and_member_domain_right {α β γ : Type} (f : Option (α → Option β)) (y : Option α) (q : Option Bool)
    (e : Option γ) (h : f.bind (fun g => y.bind g) = none → e = none) :
    guardValue (Value.and q (memberValue (inputDomain f) y)) e = guardValue q e := by
  cases y with
  | none => rw [h (by cases f <;> rfl), guard_none', guard_none']
  | some v =>
    cases f with
    | none => rw [h rfl, guard_none', guard_none']
    | some g =>
      cases hg : g v with
      | none => rw [h (by simp [hg]), guard_none', guard_none']
      | some w =>
        have hm : memberValue (inputDomain (some g)) (some v) = some true := by
          simp [memberValue, inputDomain, hg]
        rw [hm]
        cases q with
        | none => rfl
        | some b => cases b <;> rfl

/-! A conjunct repeated beside a conjunction that holds it absorbs, as the
guards of the rows of masses repeat the tests of their calls. -/

theorem and_absorb_left (p q : Option Bool) : Value.and p (Value.and p q) = Value.and p q := by
  revert p q; decide

theorem and_absorb_left_swap (p q : Option Bool) : Value.and p (Value.and q p) = Value.and p q := by
  revert p q; decide

theorem and_absorb_right (p q : Option Bool) : Value.and (Value.and p q) p = Value.and p q := by
  revert p q; decide

theorem and_absorb_right_self (p q : Option Bool) : Value.and (Value.and p q) q = Value.and p q := by
  revert p q; decide

end QSym.Binding
