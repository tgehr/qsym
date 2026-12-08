import QSym.Binding

namespace QSym.Binding

def Var.slot : Var Γ a → Nat
  | .here => 0
  | .there v => v.slot + 1

/-- Whether a reified term reads the given de Bruijn variable. -/
def Expr.reads (index : Nat) : Expr Γ a → Bool
  | .var v => v.slot == index
  | .scalar _ | .constant _ => false
  | .unary _ x => x.reads index
  | .binary _ x y | .app x y | .seq x y => x.reads index || y.reads index
  | .lam b | .set b => b.reads (index + 1)
  | .conditional p x y => p.reads index || x.reads index || y.reads index

private def AgreeExcept (index : Nat) (ρ θ : Env Γ) : Prop :=
  ∀ {a} (v : Var Γ a), v.slot ≠ index → ρ v = θ v

private theorem AgreeExcept.cons {a : Ty} {ρ θ : Env Γ} (h : AgreeExcept i ρ θ) (x : Option a.denote) :
    AgreeExcept (i + 1) (ρ.cons x) (θ.cons x) := by
  intro _ v hv
  cases v with
  | here => rfl
  | there w => exact h w (fun he => hv (congrArg Nat.succ he))

private theorem Expr.eval_agreeExcept (e : Expr Γ a) (ξ : QSym.Env) (ρ θ : Env Γ)
    (h : AgreeExcept i ρ θ) (hr : e.reads i = false) : e.eval ξ ρ = e.eval ξ θ := by
  induction e generalizing i with
  | var v => exact h v (by simpa [reads] using hr)
  | constant | scalar => rfl
  | unary f x ih => exact congrArg f (ih ρ θ h hr)
  | binary f x y ihx ihy =>
    simp only [reads, Bool.or_eq_false_iff] at hr
    exact congrArg₂ f (ihx ρ θ h hr.1) (ihy ρ θ h hr.2)
  | conditional p x y ihp ihx ihy =>
    simp only [reads, Bool.or_eq_false_iff] at hr
    exact conditional_congr (ihp ρ θ h hr.1.1) (ihx ρ θ h hr.1.2) (ihy ρ θ h hr.2)
  | lam b ih =>
    exact congrArg some (funext fun x => ih _ _ (h.cons (some x)) hr)
  | set b ih =>
    exact congrArg some (Set.ext fun x => (congrArg (· = some true) (ih _ _ (h.cons (some x)) hr)).to_iff)
  | app f x ihf ihx =>
    simp only [reads, Bool.or_eq_false_iff] at hr
    simp only [eval, ihf ρ θ h hr.1, ihx ρ θ h hr.2]
  | seq x y ihx ihy =>
    simp only [reads, Bool.or_eq_false_iff] at hr
    simp only [eval, ihx ρ θ h hr.1, ihy ρ θ h hr.2]

/-- An independent subterm of a fixed-point body may be evaluated with any
approximation to its recursive function. The argument stays in slot zero. -/
theorem Expr.eval_unused_recursion (e : Expr (a :: r :: Γ) b) (hr : e.reads 1 = false)
    (ξ : QSym.Env) (ρ : Env Γ) (g k : r.denote) (x : a.denote) :
    e.eval ξ (Env.cons (some x) (Env.cons (some g) ρ)) = e.eval ξ (Env.cons (some x) (Env.cons (some k) ρ)) := by
  apply e.eval_agreeExcept ξ _ _ _ hr
  intro _ v hv
  cases v with
  | here => rfl
  | there w => cases w with
    | here => exact False.elim (hv rfl)
    | there => rfl

end QSym.Binding
