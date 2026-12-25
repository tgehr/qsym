import QSym.Binding

/-! Where a conjunction or a disjunction is defined: where its first part is,
and its second one where the first one does not decide it. -/

namespace QSym.Binding

theorem defined_and (p q : Option Bool) :
    definedValue (Value.and p q) = Value.and (definedValue p) (Value.or (Value.not p) (definedValue q)) := by
  rcases p with _ | _ | _ <;> rcases q with _ | _ | _ <;> rfl

theorem defined_or (p q : Option Bool) :
    definedValue (Value.or p q) = Value.and (definedValue p) (Value.or p (definedValue q)) := by
  rcases p with _ | _ | _ <;> rcases q with _ | _ | _ <;> rfl

theorem defined_and_there (p : Option Bool) {q : Option Bool} (h : definedValue q = some true) :
    definedValue (Value.and p q) = definedValue p := by
  rcases q with _ | _ | _
  · cases h
  all_goals rcases p with _ | _ | _ <;> rfl

theorem defined_or_there (p : Option Bool) {q : Option Bool} (h : definedValue q = some true) :
    definedValue (Value.or p q) = definedValue p := by
  rcases q with _ | _ | _
  · cases h
  all_goals rcases p with _ | _ | _ <;> rfl

end QSym.Binding
