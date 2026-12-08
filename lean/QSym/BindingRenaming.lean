import QSym.BindingSubstitution

namespace QSym.Binding

def Renaming.ident : Renaming Γ Γ := fun v => v

def Renaming.comp (r : Renaming Γ Δ) (s : Renaming Δ Θ) : Renaming Γ Θ := fun v => s (r v)

private theorem Renaming.lift_ident : @Renaming.lift Γ Γ a (@Renaming.ident Γ) =
    @Renaming.ident (a :: Γ) := by
  funext t v
  cases v <;> rfl

private theorem Renaming.lift_comp (r : Renaming Γ Δ) (s : Renaming Δ Θ) :
    @Renaming.lift Γ Θ a (r.comp s) = @Renaming.comp (a :: Γ) (a :: Δ) (a :: Θ) r.lift s.lift := by
  funext t v
  cases v <;> rfl

theorem Expr.rename_ident (e : Expr Γ a) : e.rename Renaming.ident = e := by
  induction e <;> simp only [rename, Renaming.ident, Renaming.lift_ident, *]

theorem Expr.rename_comp (e : Expr Γ a) (r : Renaming Γ Δ) (s : Renaming Δ Θ) :
    (e.rename r).rename s = e.rename (r.comp s) := by
  induction e generalizing Δ Θ <;> simp only [rename, Renaming.comp, Renaming.lift_comp, *]

def Substitution.vars (r : Renaming Γ Δ) : Substitution Γ Δ := fun v => .var (r v)

private theorem Substitution.lift_vars (r : Renaming Γ Δ) :
    @Substitution.lift Γ Δ a (Substitution.vars r) = @Substitution.vars (a :: Γ) (a :: Δ) r.lift := by
  funext t v
  cases v <;> rfl

theorem Expr.subst_vars (e : Expr Γ a) (r : Renaming Γ Δ) :
    e.subst (Substitution.vars r) = e.rename r := by
  induction e generalizing Δ <;> simp only [subst, rename, Substitution.lift_vars, Substitution.vars, *]

/-- A lookup can be delayed beneath new binders without traversing the
inserted expression. Its accumulated renaming is checked once at the leaf. -/
def VariableImage (σ : Substitution Γ Δ) (v : Var Γ a) (x : Expr Θ a) (r : Renaming Θ Δ) : Prop :=
  σ v = x.rename r

theorem VariableImage.start (σ : Substitution Γ Δ) (v : Var Γ a) (x : Expr Δ a) (h : σ v = x) :
    VariableImage σ v x Renaming.ident :=
  h.trans x.rename_ident.symm

theorem VariableImage.there {σ : Substitution Γ Δ} {v : Var Γ a} {x : Expr Θ a} {r : Renaming Θ Δ} (h : VariableImage σ v x r) :
    VariableImage (Substitution.lift (a := b) σ) (v.there) x (r.comp Var.there) :=
  (congrArg (fun (e : Expr Δ a) => e.rename (Var.there (b := b))) h).trans (x.rename_comp r Var.there)

theorem Substitutes.variableImage {σ : Substitution Γ Δ} {v : Var Γ a} {x : Expr Θ a} {r : Renaming Θ Δ} (h : VariableImage σ v x r)
    (target : Expr Δ a) (hc : Substitutes (Substitution.vars r) x target) :
    Substitutes σ (.var v) target :=
  h.trans ((x.subst_vars r).symm.trans hc)

end QSym.Binding
