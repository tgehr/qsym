import QSym.Binding

namespace QSym.Binding

/-- Factor a total decision out of an arbitrary expression under a binder.
The second certificate identifies the expression after substituting the
decision for a fresh Boolean. No assumption about recursive convergence is
needed, since every occurrence receives exactly the same Boolean. -/
theorem Reduction.invariantCases {a b : Ty} {Γ : List Ty}
    {p : Expr (a :: Γ) (.scalar .bool)} {s : Expr (a :: Γ) b}
    {body : Expr (.scalar .bool :: a :: Γ) b}
    (total : Reduction (.lam (.defined p)) (.lam (.scalar (.bool true))))
    (fact : Reduction (.app (.lam body) p) (.seq p s)) :
    Reduction (.lam s)
      (.lam (.conditional p (.app (.lam body) (.scalar (.bool true)))
        (.app (.lam body) (.scalar (.bool false))))) := by
  apply Reduction.ofEq
  intro ξ ρ
  apply congrArg some
  funext x
  have ht := congrFun (Option.some.inj (total.sound ξ ρ)) x
  have h := fact.sound ξ (ρ.cons (some x))
  change definedValue (p.eval ξ (ρ.cons (some x))) = some true at ht
  cases hp : p.eval ξ (ρ.cons (some x)) with
  | none => simp [definedValue, hp] at ht
  | some y =>
    change Bool at y
    cases y <;> simp [Expr.eval, hp, conditionalValue, QSym.Expr.eval] at h ⊢ <;> exact h.symm

end QSym.Binding
