import QSym.DistributionAtomicKernel

/-! A reduction of the partial input update under its source binder can be
applied inside a silent distribution fixed point. -/
namespace QSym.Distribution.Atomic

theorem reduce_forward_update {a b : Binding.Ty}
    (src dst : Binding.Expr (.arrow a (.distribution b) :: Γ) (.arrow a (.distribution b)))
    (step next : Binding.Expr (a :: Γ) a) (checked : Binding.Reduction (.lam step) (.lam next))
    (source : ∀ ξ (ρ : Binding.Env Γ) k, src.eval ξ (ρ.cons (some k)) = some (fun x => (step.eval ξ (ρ.cons (some x))).bind k))
    (target : ∀ ξ (ρ : Binding.Env Γ) k, dst.eval ξ (ρ.cons (some k)) = some (fun x => (next.eval ξ (ρ.cons (some x))).bind k)) :
    Binding.Reduction (.unary (a := .arrow (.arrow a (.distribution b)) (.arrow a (.distribution b)))
      (b := .arrow a (.distribution b)) functionValue (.lam src)) (.unary functionValue (.lam dst)) := by
  apply Binding.Reduction.ofEq
  intro ξ ρ
  have same := Option.some.inj (checked.sound ξ ρ)
  apply congrArg (fun body => functionValue (some body))
  funext k
  rw [source, target]
  exact congrArg some (funext fun x => congrArg (·.bind k) (congrFun same x))

end QSym.Distribution.Atomic
