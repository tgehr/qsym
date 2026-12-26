import QSym.BindingGuard

/-! Tests that hold hold together. -/

namespace QSym.Binding

theorem both_active {p q : Option Bool} (hp : p = some true) (hq : q = some true) : Value.and p q = some true := by
  subst hp hq; rfl

end QSym.Binding
