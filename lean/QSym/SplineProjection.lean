import QSym.TerminalSpline

/-! A coordinate with zero coefficient still contributes the mass of
its source. Discard it only after exhibiting a normalized interval.
This proof works for every score allowed by the surrounding tree. -/
noncomputable section
namespace QSym.Distribution.Uniform.Spline.Tree

theorem discard (a b : ℝ) {p : ℝ → Option ℝ} {t : ℝ} (hab : a < b)
    (hp : ∀ x, p x = some (Uniform.pdf a b x)) :
    Model (weightValue (some p) lebesgueValue) [] (fun y => t+(0*y+0)) t := by
  rw [Convolution.weight_law hp]
  intro f _
  simp only [zero_mul, add_zero]
  exact integrate_constant (w := (a,b)) hab (some (f t))

#qsym_check_axioms discard

macro "qsym_tree_discard " a:term:max b:term:max : tactic => `(tactic| (
  first
  | apply discard $a $b (by norm_num)
  | apply recenter 0 0
    · intro y; simp [id_eq] <;> ring
    apply discard $a $b (by norm_num)
  qsym_uniform_weight $a $b
))

end QSym.Distribution.Uniform.Spline.Tree
