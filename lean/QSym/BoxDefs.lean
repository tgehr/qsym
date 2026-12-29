import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! Radial images of the product of two symmetric triangular kernels.
The two cap terms remove the portions outside the sides of the box. -/
noncomputable section
namespace QSym.Distribution.BoxRadius
open Real

def tent (a x : ℝ) := max (a - |x|) 0

theorem continuous_tent (a : ℝ) : Continuous (tent a) :=
  (continuous_const.sub continuous_id.abs).max continuous_const

def cap (a b r : ℝ) :=
  if a < r then b * √(r^2-a^2) - a*b*arccos (a/r) - (r-a)^2/2 else 0

def angle (a b r : ℝ) :=
  a*b*π/2 - (a+b)*r + r^2/2 + cap a b r + cap b a r

end QSym.Distribution.BoxRadius
