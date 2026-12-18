import QSym.MarkedSpline
import QSym.Nested

/-! A returned distribution is an outcome, not a sample. Test the outcome
by the family of all bounded measurable scores on its successful points.
The outer law can distinguish any two such families and can test failure.
No rewriting is permitted under a subsequent program continuation. -/
namespace QSym.Distribution
noncomputable section

def markedView (d : D (D ℝ)) :
    {f : D ℝ → ℝ // Measurable (fun x => f (.dirac x)) ∧
      ∃ C, ∀ x, ‖f (.dirac x)‖ ≤ C} → Option ℝ :=
  fun f => integrate d (fun x => some (f.val x))

/-- Definedness of each returned presentation is checked independently.
Equality of observations alone cannot separate an absent result from an
existing law for which every integral is undefined. -/
theorem checkedBoundedPoint {x y : Option (D (D ℝ))}
    (hx : x.isSome) (hy : y.isSome) (h : MarkedBoundedEq x y) :
    ViewNormalized (lawView markedView) (diracValue (diracValue x))
      (withFailure (diracValue y) 0) ∧
    ViewEq (lawView markedView) (diracValue (diracValue x))
      (withFailure (diracValue y) 0) := by
  obtain ⟨x, rfl⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨y, rfl⟩ := Option.isSome_iff_exists.mp hy
  apply checkedViewPoint rfl
  apply congrArg Option.some
  funext f
  exact h f.val f.property.1 f.property.2

namespace MarkedBoundedEq

theorem point {m : Option (D (D ℝ))} {x : ℝ} (h : m = some (.dirac (.dirac x))) :
    MarkedBoundedEq m (withFailure (some (.dirac x)) 0) := by
  subst m
  exact (Marks.point x).bounded (fun _ _ _ => rfl)

theorem add {a b x y} (ha : MarkedBoundedEq a (withFailure x 0))
    (hb : MarkedBoundedEq b (withFailure y 0)) :
    MarkedBoundedEq (addValue a b) (withFailure (addValue x y) 0) := by
  intro f hf hbnd
  rw [integrate_addValue, ha f hf hbnd, hb f hf hbnd, Marks.with_failure_zero,
    Marks.with_failure_zero, Marks.with_failure_zero, integrate_addValue]

theorem scale {w : Option ℝ} {c : ℝ} {a x} (hw : w = some c)
    (ha : MarkedBoundedEq a (withFailure x 0)) :
    MarkedBoundedEq (scaleValue w a) (withFailure (scaleValue (some c) x) 0) := by
  intro f hf hbnd
  rw [hw, integrate_scaleValue, ha f hf hbnd, Marks.with_failure_zero,
    Marks.with_failure_zero, integrate_scaleValue]

theorem uniform {m} {u v : ℝ}
    (hm : Marks m (Uniform.Spline.program [(u,v)] 0)) :
    MarkedBoundedEq m (withFailure (Convolution.law (Uniform.pdf u v)) 0) := by
  apply hm.bounded
  intro f _ _
  rw [Uniform.Spline.program, Convolution.applyLaw]
  simp only [zero_add, Uniform.Spline.program]
  rfl

macro "qsym_marked_point" : tactic => `(tactic| (
  apply point
  norm_num [Readable.δ, Readable.natR, Readable.intR, Readable.fracR, Readable.real,
    Readable.ratR, Binding.Expr.eval, Expr.eval, Functions.castQR, Functions.castZQ,
    Functions.castNZ, Function1.apply, diracValue]
))

end MarkedBoundedEq
end
end QSym.Distribution
