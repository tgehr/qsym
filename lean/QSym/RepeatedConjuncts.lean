import QSym.BindingGuard

/-! Conjuncts that stand before a conjunct already: a conjunction is the same
without them, as it reads its second part only where the first one holds. -/

namespace QSym.Binding

/-- Two tests that are the same where another one holds. -/
def SameWhere (p a b : Option Bool) : Prop := p = some true → a = b

namespace SameWhere
variable {p q r s t u : Option Bool}

theorem left (h : Value.and p q = some true) : p = some true := by revert h; revert p q; decide
theorem right (h : Value.and p q = some true) : q = some true := by revert h; revert p q; decide

theorem holding (h : p = some true) : holdsValue p = some true := by subst h; rfl

theorem refl (p a : Option Bool) : SameWhere p a a := fun _ => rfl
/-- Without the first part, which holds there, and without the second one. -/
theorem first (h : p = some true → r = some true) (k : SameWhere p s t) : SameWhere p (Value.and r s) t :=
  fun x => by rw [h x]; exact k x
theorem second (k : SameWhere p r t) (h : p = some true → s = some true) : SameWhere p (Value.and r s) t :=
  fun x => by rw [h x, k x]; rcases t with _ | _ | _ <;> rfl
theorem both (k : SameWhere p r t) (l : SameWhere p s u) : SameWhere p (Value.and r s) (Value.and t u) :=
  fun x => by rw [k x, l x]

theorem conjunction (h : SameWhere p r t) : Value.and p r = Value.and p t := by
  rcases p with _ | _ | _
  · rfl
  · rfl
  · exact h rfl
/-- All of the second part holds where the first one does. -/
theorem held (h : p = some true → r = some true) : Value.and p r = p := by
  rcases p with _ | _ | _
  · rfl
  · rfl
  · exact h rfl
theorem and_true (h : p = some true → r = some true) (k : p = some true → s = some true) : p = some true → Value.and r s = some true :=
  fun x => by rw [h x, k x]; rfl
end SameWhere
end QSym.Binding
