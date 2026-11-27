import QSym.Binding

/-! Guards observe whether a partial Boolean is true. A reciprocal contributes
a nonzero input test that remains meaningful under higher-order binders. -/
namespace QSym.Binding

theorem guard_holds_value (p : Option Bool) (x : Option α) : guardValue (holdsValue p) x = guardValue p x := by
  rcases p with _ | _ | _ <;> rfl

theorem truth_of_holds {p : Option Bool} (h : holdsValue p = some true) : p = some true := by
  rcases p with _ | _ | _ <;> simp_all [holdsValue]

theorem holds_idempotent (p : Option Bool) : holdsValue (holdsValue p) = holdsValue p := by
  rcases p with _ | _ | _ <;> rfl

theorem holds_defined_value (x : Option α) : holdsValue (definedValue x) = definedValue x := by
  cases x <;> rfl

theorem defined_reciprocal [Zero α] [Inv α] (x : Option α) :
    definedValue (Value.inv x) = holdsValue (Value.nonzero x) := by
  rcases x with _ | x
  · rfl
  · by_cases hx : x = 0 <;> simp [definedValue, holdsValue, Value.inv, Value.nonzero, hx]

theorem defined_reciprocal_rat (x : Option ℚ) :
    definedValue (Functions.invQ.apply x) = holdsValue (Functions.nonzeroQ.apply x) := by
  rcases x with _ | x
  · rfl
  · by_cases hx : x = 0 <;> simp [definedValue, holdsValue, Functions.invQ, Functions.nonzeroQ, Function1.apply, hx]

end QSym.Binding
