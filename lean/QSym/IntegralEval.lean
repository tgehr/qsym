import QSym.Readable

/-! Evaluation rules for integral arithmetic written with the scoped
operators of the readable syntax. These expose the checked applications,
including the possibility of undefined inputs. -/
namespace QSym.Distribution
open scoped QSym.Readable
variable {Γ : List Binding.Ty} (ξ : Env) (ρ : Binding.Env Γ)

theorem eval_addN (x y : Binding.Expr Γ (.scalar .natural)) :
    (x + y).eval ξ ρ = Functions.addN.apply (x.eval ξ ρ) (y.eval ξ ρ) := rfl

theorem eval_mulN (x y : Binding.Expr Γ (.scalar .natural)) :
    (x * y).eval ξ ρ = Functions.mulN.apply (x.eval ξ ρ) (y.eval ξ ρ) := rfl

theorem eval_addZ (x y : Binding.Expr Γ (.scalar .integer)) :
    (x + y).eval ξ ρ = Functions.addZ.apply (x.eval ξ ρ) (y.eval ξ ρ) := rfl

theorem eval_mulZ (x y : Binding.Expr Γ (.scalar .integer)) :
    (x * y).eval ξ ρ = Functions.mulZ.apply (x.eval ξ ρ) (y.eval ξ ρ) := rfl

end QSym.Distribution
