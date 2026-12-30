import QSym.CylinderLaw
import QSym.CountedSpline
import QSym.CellGrowth

/-! Discard a draw whose continuation produces the same observation at
every sample. This also preserves an undefined observation. -/
noncomputable section
namespace QSym.Distribution.Cylinder.Obs

theorem discardUniform (a b : ℝ) (hab : a < b)
    {w t : ℝ → Option ℝ} {u : Option ℝ}
    (hw : ∀ x, w x = some (Uniform.pdf a b x)) (h : ∀ x, t x = u) :
    Obs (weightValue (some w) lebesgueValue) t u := by
  rw [Convolution.weight_law hw, funext h]
  exact Uniform.Spline.integrate_constant (w := (a,b)) hab u

#qsym_check_axioms discardUniform

open RealTerm MeasureTheory
variable [Values] [Knowledge] [Sound]

/-- The same argument with a checked one-dimensional integral.  The
    density may depend on preceding draws. -/
theorem discardDraw (W : Piece) (xs : List ℝ) (d : Cells.Drawn)
    (pos : W.sure [] = true) (mass : d.is W = true) (unit : d.m.denote xs = 1)
    {w t : ℝ → Option ℝ} {u : Option ℝ}
    (hw : ∀ x, w x = some (W.denote (x :: xs))) (h : ∀ x, t x = u) :
    Obs (weightValue (some w) lebesgueValue) t u := by
  obtain ⟨i, m⟩ := Cells.Drawn.is_spec
    (fun _ => Piece.sure_spec pos fun _ e => absurd e List.not_mem_nil) mass xs
  rw [Convolution.weight_law (p := fun x => W.denote (x :: xs)) hw, funext h]
  change partialIntegral volume (fun x => Value.mul (some (W.denote (x :: xs))) u) = u
  cases u with
  | none => simp [partialIntegral, Value.mul, Value.Defined]
  | some c =>
    change partialIntegral volume (fun x => some (W.denote (x :: xs) * c)) = _
    rw [Convolution.partial_of_integrable (i.mul_const c), integral_mul_const, m, unit, one_mul]

#qsym_check_axioms discardDraw

end QSym.Distribution.Cylinder.Obs
