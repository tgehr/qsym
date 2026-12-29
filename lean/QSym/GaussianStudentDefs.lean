import QSym.GaussianRadius

/-! Residual sum of squares and radial laws of the three-coordinate
Gaussian projection onto the sample mean and its orthogonal complement. -/
noncomputable section
namespace QSym.Distribution.Gaussian.Student
open Real

def residual (x y z : ℝ) := (x-y)^2/2 + (x+y-2*z)^2/6

def radial (v q : ℝ) :=
  if 0 < q then (2*v)⁻¹ * exp (-(2*v)⁻¹*q) else 0

theorem radial_eq (v : ℝ) : radial v = Radius.density v := by
  funext q
  by_cases h : 0 < q <;> simp [radial, Radius.density, ImageDensity.erlang, h]

def density (r : ℝ) :=
  ((1/2*r^2+1)^((3:ℝ)/2))⁻¹ * (√(2*π))⁻¹ * (1/2) * √π

end QSym.Distribution.Gaussian.Student
