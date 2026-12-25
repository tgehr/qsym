import QSym.BindingGuard

/-! Whether a test holds is the test itself under the condition that it is
defined. -/

namespace QSym.Binding

theorem holds_after {p c : Option Bool} (h : definedValue p = c) : holdsValue p = Value.and c p := by
  subst h; rcases p with _ | _ | _ <;> rfl

end QSym.Binding
