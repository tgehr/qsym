import QSym.Statistics
import QSym.AxiomCheck

namespace QSym.StatisticTests
open Readable Distribution
noncomputable section

-- Mirror the shared nodes emitted for a closed reduction endpoint.
-- Only the readable alias takes a globals argument.
def z : Expr .integer := .castNZ (.nat 7)
def q : Expr .rational := .castZQ z
def term (Γ : List Binding.Ty) : Binding.Expr Γ (.scalar .real) :=
  .scalar (.castQR q)
abbrev shared (_ : Binding.Globals) := term []
def answer (_ : Binding.Globals) : Binding.Expr [] (.scalar .real) := natR 7

theorem answer_eq (γ : Binding.Globals) : answer γ = shared γ := rfl

theorem specialized (ξ : Env) (ρ : Binding.Env []) (x : Option ℝ)
    (h : x = Binding.Expr.evalDirect ξ ρ (term [])) : x = some 7 := by
  qsym_stat h answer_eq answer
#qsym_check_axioms specialized

def half : Binding.Expr [] (.scalar .real) := .scalar (.castQR (.rat (1/2)))
abbrev halfNode (_ : Binding.Globals) := half
def fraction (_ : Binding.Globals) : Binding.Expr [] (.scalar .real) := fracR (1/2)

theorem fraction_eq (γ : Binding.Globals) : fraction γ = halfNode γ := rfl

theorem rational (ξ : Env) (ρ : Binding.Env []) (x : Option ℝ)
    (h : x = Binding.Expr.evalDirect ξ ρ half) : x = some (1/2) := by
  qsym_stat h fraction_eq fraction
#qsym_check_axioms rational

end
end QSym.StatisticTests
