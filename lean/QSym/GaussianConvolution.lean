import QSym.Convolution
import QSym.IntegrationLaws
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

namespace QSym.Distribution
open MeasureTheory
noncomputable section
namespace Gaussian

def pdf (m v x : ℝ) : ℝ := (√(2 * Real.pi * v))⁻¹ * Real.exp (-(2*v)⁻¹ * (x-m)^2)

theorem integrable (m : ℝ) {v : ℝ} (hv : 0 < v) : Integrable (pdf m v) :=
  ((integrable_exp_neg_mul_sq (show 0 < (2*v)⁻¹ by positivity)).comp_sub_right m).const_mul _

theorem integral (m : ℝ) {v : ℝ} (hv : 0 < v) : (∫ x, pdf m v x) = 1 := by
  unfold pdf
  rw [integral_const_mul, integral_sub_right_eq_self (fun x : ℝ => Real.exp (-(2*v)⁻¹ * x^2)) m,
      integral_gaussian, div_inv_eq_mul]
  rw [show Real.pi * (2*v) = 2 * Real.pi * v by ring]
  exact inv_mul_cancel₀ (by positivity)

/-- The same completion of the square gives the posterior, its evidence
and, after integrating the latent variable, the predictive distribution. -/
theorem product (m n : ℝ) {v w : ℝ} (hv : 0 < v) (hw : 0 < w) (x : ℝ) :
    pdf m v x * pdf n w x =
      pdf m (v+w) n * pdf ((w*m + v*n)/(v+w)) (v*w/(v+w)) x := by
  unfold pdf
  rw [mul_mul_mul_comm, mul_mul_mul_comm (√(2 * Real.pi * (v+w)))⁻¹,
      ← Real.exp_add, ← Real.exp_add]
  congr 1
  · rw [← mul_inv, ← mul_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 2
    field_simp
    ring
  · congr 1
    field_simp
    ring

theorem convolution (m n : ℝ) {v w : ℝ} (hv : 0 < v) (hw : 0 < w) (z : ℝ) :
    (∫ x, pdf m v x * pdf n w (z-x)) = pdf (m+n) (v+w) z := by
  let c := (w*m + v*(z-n)) / (v+w)
  let u := v*w / (v+w)
  have hu : 0 < u := by dsimp [u]; positivity
  have square (x : ℝ) : pdf m v x * pdf n w (z-x) = pdf (m+n) (v+w) z * pdf c u x := by
    have h : pdf n w (z-x) = pdf (z-n) w x := by
      unfold pdf
      rw [show (z-x-n)^2 = (x-(z-n))^2 by ring]
    rw [h, product m (z-n) hv hw]
    unfold pdf
    rw [show z-n-m = z-(m+n) by ring]
  simp_rw [square]
  rw [integral_const_mul, integral c hu, mul_one]

theorem sum (m n : ℝ) {v w : ℝ} (hv : 0 < v) (hw : 0 < w) :
    BoundedEq (Convolution.sumLaw (pdf m v) (pdf n w)) (Convolution.law (pdf (m+n) (v+w))) :=
  Convolution.sum_eq (integrable m hv) (integrable n hw) (integrable _ (add_pos hv hw))
    (by unfold pdf; fun_prop) (by unfold pdf; fun_prop) (convolution m n hv hw)

theorem mass_one (m : ℝ) {v : ℝ} (hv : 0 < v) :
    massValue (Convolution.law (pdf m v)) = some 1 := by
  change partialIntegral volume (fun x => some (pdf m v x * 1)) = some 1
  simp only [mul_one]
  rw [Convolution.partial_of_integrable (integrable m hv), integral m hv]

/-- An unbounded score needs a separate proof of integrability. Split off
the odd centered first moment before integrating the remaining constant. -/
theorem shift_mean (m : ℝ) {v : ℝ} (hv : 0 < v) (t : ℝ) :
    partialIntegral volume (fun x => some (pdf m v x * (x+t))) = some (m+t) := by
  let centered (u : ℝ) := (√(2 * Real.pi * v))⁻¹ * (u * Real.exp (-(2*v)⁻¹ * u^2))
  have hi : Integrable centered :=
    (integrable_mul_exp_neg_mul_sq (show 0 < (2*v)⁻¹ by positivity)).const_mul _
  have hz : (∫ u, centered u) = 0 := by
    apply eq_zero_of_neg_eq
    simpa only [centered, neg_sq, neg_mul, mul_neg, integral_neg] using
      integral_neg_eq_self centered volume
  have split (x : ℝ) : pdf m v x * (x+t) = centered (x-m) + pdf m v x * (m+t) := by
    unfold pdf
    dsimp [centered]
    ring
  have h1 := hi.comp_sub_right m
  have h2 := (integrable m hv).mul_const (m+t)
  simp_rw [split]
  rw [Convolution.partial_of_integrable (u := fun x => centered (x-m) + pdf m v x * (m+t)) (h1.add h2),
      integral_add h1 h2,
      integral_sub_right_eq_self centered m, hz, integral_mul_const, integral m hv]
  simp

theorem first_moment (m : ℝ) {v : ℝ} (hv : 0 < v) :
    ((Convolution.law (pdf m v)).bind fun d => integrate d (fun x => some x)) = some m := by
  simpa only [add_zero] using shift_mean m hv 0

open scoped QSym.Readable
macro "qsym_gauss_weight" : tactic => `(tactic| (
  norm_num [pdf, Functions.castQR, Functions.castNZ, Functions.castZQ, Functions.sqrtR, Functions.expR, Functions.pi, Function1.apply,
    Value.inv, Value.mul, Real.pi_pos.le, Real.pi_pos.ne'] <;>
    first
    | ring1
    | apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
      simp (disch := positivity) only [mul_pow, inv_pow, div_pow, Real.sq_sqrt]
      ring
))

macro "qsym_gauss_eval" : tactic => `(tactic| (
  simp only [Binding.Expr.evalDirect_eq, Convolution.eval_mul, Convolution.eval_add, Binding.Expr.eval, Binding.Env.cons,
    Binding.definedValue, Binding.guardValue, diracValue, Value.add, Option.map_some, Option.isSome,
    Expr.eval_productR, Expr.eval_sumR, Region.fold, Positive.repeat, Expr.eval]
))

end Gaussian
end
end QSym.Distribution
