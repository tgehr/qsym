import QSym.RecursionPeel

namespace QSym.Binding

/-- Replace the innermost variable by a term of the same context. -/
def Substitution.atHere (x : Expr (a :: Γ) a) : Substitution (a :: Γ) (a :: Γ)
  | _, .here => x
  | _, .there v => .var (.there v)

/-- A term reads the innermost variable at a term with the same value. -/
theorem Expr.eval_atHere (e : Expr (a :: Γ) c) (x : Expr (a :: Γ) a) (ξ : QSym.Env)
    (ρ : Env (a :: Γ)) (h : x.eval ξ ρ = ρ .here) :
    (e.subst (Substitution.atHere x)).eval ξ ρ = e.eval ξ ρ := by
  rw [Expr.eval_subst]
  apply congrArg (fun (env : Env (a :: Γ)) => e.eval ξ env)
  funext s v
  cases v with
  | here => exact h
  | there v => rfl

end QSym.Binding

namespace QSym.Recursion

/-- Under the base test `n = 0`, a masked value reads the argument at zero:
it may be replaced by any value that agrees with it there. -/
theorem mask_zero_base {β : Type} [Zero β] (v : Option ℕ) (b b0 : Option β)
    (h : v = some 0 → b0 = b) :
    Value.mask (Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply v))) b =
      Value.mask (Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply v))) b0 := by
  rcases v with _ | n
  · rfl
  · by_cases hn : n = 0
    · subst hn; rw [h rfl]
    · simp [hn, Value.mask, Value.not, Function1.apply, Functions.nonzeroZ, Functions.castNZ]

end QSym.Recursion
