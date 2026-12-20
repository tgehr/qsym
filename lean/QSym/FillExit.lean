import QSym.KernelExit
import QSym.FillProduct
import QSym.UniformLaw

noncomputable section
namespace QSym.Distribution.IndependentProduct

theorem uniform_exit {β : Type} (a b : ℝ) {p : ℝ → Option ℝ}
    {k l : ℝ → Option (D β)} (weight : ∀ x, p x = some (Uniform.pdf a b x))
    (rest : ∀ x, k x = l x) :
    bindValue (weightValue (some p) lebesgueValue) (some k) =
      bindValue (Convolution.law (Uniform.pdf a b)) (some l) := by
  rw [Convolution.weight_law weight, funext rest]

#qsym_check_axioms uniform_exit

end QSym.Distribution.IndependentProduct
