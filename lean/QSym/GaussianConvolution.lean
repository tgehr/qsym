import QSym.Convolution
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

theorem convolution (m n : ℝ) {v w : ℝ} (hv : 0 < v) (hw : 0 < w) (z : ℝ) :
    (∫ x, pdf m v x * pdf n w (z-x)) = pdf (m+n) (v+w) z := by
  let c := (w*m + v*(z-n)) / (v+w)
  let u := v*w / (v+w)
  have hu : 0 < u := by dsimp [u]; positivity
  have square (x : ℝ) : pdf m v x * pdf n w (z-x) = pdf (m+n) (v+w) z * pdf c u x := by
    unfold pdf
    rw [mul_mul_mul_comm, mul_mul_mul_comm (√(2 * Real.pi * (v+w)))⁻¹,
        ← Real.exp_add, ← Real.exp_add]
    congr 1
    · rw [← mul_inv, ← mul_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
      congr 2
      dsimp [u]
      field_simp
      ring
    · congr 1
      dsimp [c, u]
      field_simp
      ring
  simp_rw [square]
  rw [integral_const_mul, integral c hu, mul_one]

theorem sum (m n : ℝ) {v w : ℝ} (hv : 0 < v) (hw : 0 < w) :
    BoundedEq (Convolution.sumLaw (pdf m v) (pdf n w)) (Convolution.law (pdf (m+n) (v+w))) :=
  Convolution.sum_eq (integrable m hv) (integrable n hw) (integrable _ (add_pos hv hw))
    (by unfold pdf; fun_prop) (by unfold pdf; fun_prop) (convolution m n hv hw)

/-- A rule for certificates whose simplified kernels are qsym weights. Only scalar
identities remain to be proved by the certificate after applying this rule. -/
theorem sum_weights (m n : ℝ) {v w : ℝ} (hv : 0 < v) (hw : 0 < w)
    {p q : ℝ → Option ℝ}
    (hp : ∀ x, p x = some (pdf m v x)) (hq : ∀ y, q y = some (pdf n w y)) :
    BoundedEq (GraphFibre.realBindValue (weightValue (some p) lebesgueValue) (some fun x =>
      GraphFibre.realBindValue (weightValue (some q) lebesgueValue)
        (some fun y => some (.dirac (x + y)))))
      (Convolution.law (pdf (m+n) (v+w))) := by
  rw [Convolution.weight_law hp, Convolution.weight_law hq]
  exact sum m n hv hw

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

/-- Integrate the two draws in their original order, without using Fubini
on a signed unbounded test. -/
theorem sum_mean (m n : ℝ) {v w : ℝ} (hv : 0 < v) (hw : 0 < w) :
    ConditionalMean (Convolution.sumLaw (pdf m v) (pdf n w)) (fun x => x) (m+n) := by
  exact Convolution.sum_mean (mass_one m hv) (mass_one n hw) (shift_mean m hv) (shift_mean n hw)

/-- The checked report allows either order of addition and any provably total
guard in the final continuation. No data-dependent weight is discarded. -/
theorem report (m v n w : ℝ) {m' v' : ℝ} (hv : 0 < v) (hw : 0 < w)
    {p q : ℝ → Option ℝ} {k : ℝ → ℝ → Option (D ℝ)}
    (hm : m' = m + n) (hs : v' = v + w)
    (hp : ∀ x, p x = some (pdf m v x)) (hq : ∀ y, q y = some (pdf n w y))
    (hk : ∀ x y, k x y = some (.dirac (x + y))) :
    BoundedEq (GraphFibre.realBindValue (weightValue (some p) lebesgueValue) (some fun x =>
      GraphFibre.realBindValue (weightValue (some q) lebesgueValue) (some (k x))))
      (Convolution.law (pdf m' v')) := by
  rw [hm, hs, show k = (fun x y => some (.dirac (x + y))) from
    funext (fun x => funext (hk x))]
  exact sum_weights m n hv hw hp hq

theorem report_mean (m v n w : ℝ) {m' : ℝ} (hv : 0 < v) (hw : 0 < w)
    {p q : ℝ → Option ℝ} {k : ℝ → ℝ → Option (D ℝ)}
    (hm : m' = m + n)
    (hp : ∀ x, p x = some (pdf m v x)) (hq : ∀ y, q y = some (pdf n w y))
    (hk : ∀ x y, k x y = some (.dirac (x + y))) :
    ConditionalMean (GraphFibre.realBindValue (weightValue (some p) lebesgueValue) (some fun x =>
      GraphFibre.realBindValue (weightValue (some q) lebesgueValue) (some (k x))))
      (fun x => x) m' := by
  rw [hm, Convolution.weight_law hp, Convolution.weight_law hq,
      show k = (fun x y => some (.dirac (x + y))) from funext (fun x => funext (hk x))]
  exact sum_mean m n hv hw

open scoped QSym.Readable
macro "qsym_gauss_weight" : tactic => `(tactic| (
  norm_num [pdf, Functions.sqrtR, Functions.expR, Functions.pi, Function1.apply,
    Value.inv, Value.mul, Real.pi_pos.le, Real.pi_pos.ne'] <;>
    first
    | ring1
    | apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
      simp (disch := positivity) only [mul_pow, inv_pow, div_pow, Real.sq_sqrt]
      ring
))

/-- Supply the two means and variances, in binder order. The kernel checks
the actual weights, their domains and the reported parameters. -/
macro "qsym_gauss " m:term:max v:term:max n:term:max w:term:max : tactic => `(tactic| (
  simp only [Binding.Expr.evalDirect_eq, Convolution.eval_mul, Convolution.eval_add, Binding.Expr.eval, Binding.Env.cons,
    Binding.definedValue, Binding.guardValue, diracValue, Value.add, Option.map_some, Option.isSome,
    Expr.eval_productR, Expr.eval_sumR, Region.fold, Positive.repeat, Expr.eval]
  first
  | apply report $m $v $n $w (by norm_num) (by norm_num)
    · norm_num
  | apply report_mean $m $v $n $w (by norm_num) (by norm_num)
  · norm_num
  · intro x
    qsym_gauss_weight
  · intro x
    qsym_gauss_weight
  · intro x y
    first | rfl | simp [add_comm]
))

end Gaussian
end
end QSym.Distribution
