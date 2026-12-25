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

/-- A guard asks that its test holds: a test that is held to be true, as the
conjuncts of a domain are, is that test there. -/
theorem guard_holds {γ : Type} (p : Option Bool) (e : Option γ) : guardValue (holdsValue p) e = guardValue p e := by
  rcases p with _ | (_ | _) <;> simp [guardValue, holdsValue]

theorem guard_and_holds_left {γ : Type} (p q : Option Bool) (e : Option γ) :
    guardValue (Value.and (holdsValue p) q) e = guardValue (Value.and p q) e := by
  rcases p with _ | (_ | _) <;> rcases q with _ | (_ | _) <;> simp [guardValue, holdsValue, Value.and]

theorem guard_and_holds_right {γ : Type} (p q : Option Bool) (e : Option γ) :
    guardValue (Value.and q (holdsValue p)) e = guardValue (Value.and q p) e := by
  rcases p with _ | (_ | _) <;> rcases q with _ | (_ | _) <;> simp [guardValue, holdsValue, Value.and]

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

/-! The mask by a test moves out of a product whose other factor is defined
wherever the test is: from the condition under which the factor is defined,
whose conjuncts test values that the test is strict in. -/

theorem defined_holds {α : Type} (x : Option α) (h : x = none → False) : definedValue x = some true := by
  cases x with
  | none => exact (h rfl).elim
  | some _ => rfl

theorem member_holds {α β : Type} (f : Option (α → Option β)) (y : Option α)
    (h : f.bind (fun g => y.bind g) = none → False) : memberValue (inputDomain f) y = some true := by
  cases f with
  | none => exact (h rfl).elim
  | some g =>
    cases y with
    | none => exact (h rfl).elim
    | some v =>
      cases hg : g v with
      | none => exact (h (by simp [hg])).elim
      | some w => simp [memberValue, inputDomain, hg]

theorem holds_holds {p : Option Bool} (h : p = some true) : holdsValue p = some true := by
  subst h; rfl

theorem and_holds {p q : Option Bool} (hp : p = some true) (hq : q = some true) : Value.and p q = some true := by
  subst hp hq; rfl

theorem ne_none_of_defined {α : Type} {x : Option α} {c : Option Bool} (h : definedValue x = c) (hc : c = some true) :
    x ≠ none := by
  rintro rfl
  rw [hc] at h
  simp [definedValue] at h

theorem mul_mask_within (p : Option Bool) (a b : Option ℝ) (left : Bool) (h : p ≠ none → b ≠ none) :
    (if left then Value.mul (Value.mask p a) b else Value.mul b (Value.mask p a)) =
      Value.mask p (if left then Value.mul a b else Value.mul b a) := by
  rcases p with _ | _ | _
  · cases left <;> cases b <;> simp [Value.mul, Value.mask]
  · cases b with
    | none => exact (h (by simp) rfl).elim
    | some v => cases left <;> simp [Value.mul, Value.mask]
  · cases left <;> simp [Value.mul, Value.mask]

/-- Elsewhere under the test that the other factor is there. -/
theorem mul_mask_guarded (p : Option Bool) (a b : Option ℝ) {d : Option Bool} (h : definedValue b = d) (left : Bool) :
    (if left then Value.mul (Value.mask p a) b else Value.mul b (Value.mask p a)) =
      guardValue d (Value.mask p (if left then Value.mul a b else Value.mul b a)) := by
  subst h
  cases b with
  | none => cases left <;> rcases p with _ | _ | _ <;> cases a <;> simp [Value.mul, Value.mask, definedValue, guardValue]
  | some v => cases left <;> rcases p with _ | _ | _ <;> cases a <;> simp [Value.mul, Value.mask, definedValue, guardValue]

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
