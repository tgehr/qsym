import QSym.DistributionCauchy
import QSym.MarkedSpline
import QSym.LinearTests
import QSym.GaussianConvolution

/-! A normalized reciprocal quadratic is a location-scale Cauchy density.
Keep the partial inverse in the source weight until its denominator is
proved nonzero. This observation makes no claim about a first moment. -/
noncomputable section
namespace QSym.Distribution.Cauchy
open MeasureTheory

def pdf (m s x : ℝ) : ℝ := s * ((x-m)^2+s^2)⁻¹ * Real.pi⁻¹

theorem mass_one (m : ℝ) {s : ℝ} (hs : 0 < s) :
    massValue (Convolution.law (pdf m s)) = some 1 := by
  obtain ⟨hi, he⟩ := StepSource.quadratic_integral (a := 1) (b := -m)
    (c := m^2+s^2) (k := s^2) one_ne_zero (by positivity) (by ring)
  have eq (x : ℝ) : m^2+s^2+2*(-m)*x+1*x^2 = (x-m)^2+s^2 := by ring
  simp_rw [eq] at hi he
  change partialIntegral volume (fun x => some (pdf m s x * 1)) = some 1
  simp only [mul_one, pdf]
  rw [Convolution.partial_of_integrable ((hi.const_mul s).mul_const Real.pi⁻¹)]
  simp only [integral_mul_const, integral_const_mul, he, abs_one, one_div, inv_one, one_mul,
    Real.sqrt_sq hs.le]
  congr 1
  field_simp [Real.pi_pos.ne', hs.ne']

theorem marked {f p} (h : ∀ x, f x = some (p x)) :
    TotalEq (bindValue (weightValue (some f) lebesgueValue)
      (some fun x => diracValue (diracValue (some x))))
      (withFailure (Convolution.law p) 0) := by
  rw [Convolution.weight_law h]
  intro g
  rw [Marks.with_failure_zero]
  rfl

theorem direct {f p} (h : ∀ x, f x = some (p x)) :
    TotalEq (weightValue (some f) lebesgueValue) (Convolution.law p) := by
  rw [Convolution.weight_law h]
  exact fun _ => rfl

theorem inverse (m s a x : ℝ) (hs : 0 < s) (ha : a ≠ 0) {t : Option ℝ}
    (ht : t = some (a*((x-m)^2+s^2))) :
    Value.inv t = some ((a*((x-m)^2+s^2))⁻¹) := by
  rw [ht]
  have nz : a*((x-m)^2+s^2) ≠ 0 := mul_ne_zero ha (by positivity)
  simp [Value.inv, nz]

/-- Expose the scale of an inverse only after checking the completed
square. Both factors are nonzero, including at the location itself. -/
theorem factored (m s a x : ℝ) (hs : 0 < s) (ha : 0 < a) {t : Option ℝ}
    (ht : t = some (a*((x-m)^2+s^2))) :
    Value.inv t = some (a⁻¹ * ((x-m)^2+s^2)⁻¹) := by
  rw [inverse m s a x hs ha.ne' ht, mul_inv]

#qsym_check_axioms factored

theorem inv_pi : Value.inv (some Functions.pi) = some Real.pi⁻¹ := by
  simp [Value.inv, Functions.pi, Real.pi_ne_zero]

macro "qsym_quadratic " m:term:max s:term:max a:term:max : tactic => `(tactic| (
  first | apply marked | apply direct
  intro x
  try simp only [inv_pi]
  rw [inverse $m $s $a x (by norm_num) (by norm_num [Real.pi_ne_zero])]
  all_goals norm_num [pdf, Functions.pi, Function1.apply, Functions.castQR, Functions.castNZ,
    Functions.castZQ, Value.mul, Value.add, Value.inv, Real.pi_ne_zero, mul_inv_rev]
  all_goals ring
))

#qsym_check_axioms mass_one
#qsym_check_axioms direct
#qsym_check_axioms marked
end QSym.Distribution.Cauchy
