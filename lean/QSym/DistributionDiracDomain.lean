import QSym.Binding

namespace QSym.Distribution

/-- If the ordinary domain rules prove the payload is missing, constructing
the point mass is a missing computation at every environment. -/
theorem reduce_dirac_missing {p : Binding.Expr Γ a}
    (h : Binding.Reduction (.defined p) (.scalar (.bool false))) :
    Binding.Reduction (.unary (b := .distribution a) diracValue p) (.constant none) :=
  .ofEq (fun ξ ρ => by
    have bad := h.sound ξ ρ
    change Binding.definedValue (p.eval ξ ρ) = some false at bad
    cases hp : p.eval ξ ρ with
    | none => simp [Binding.Expr.eval, hp, diracValue]
    | some x => simp [Binding.definedValue, hp] at bad)

end QSym.Distribution
