import QSym.AxiomCheck
import QSym.Expr

/-! Preserve a symbolic point alongside an independently solved kernel.
The expression is embedded unchanged and needs its own domain proof. -/
noncomputable section
namespace QSym.Distribution.Uniform.Spline

def location (ξ : Env) (t : Expr .real) : ℝ := (t.eval ξ).getD 0

theorem eval_location (ξ : Env) (t : Expr .real) (h : t.Defined ξ) :
    t.eval ξ = some (location ξ t) := by
  obtain ⟨x, hx⟩ := h
  simp [location, hx]

#qsym_check_axioms eval_location

end QSym.Distribution.Uniform.Spline
