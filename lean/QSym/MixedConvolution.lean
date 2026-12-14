import QSym.GaussianConvolution
import QSym.UniformLaw
import QSym.DistributionGaussianInterval

/-! Adding an independent uniform variate averages a density over a sliding
interval. Any primitive gives a closed form, in either sampling order. -/
namespace QSym.Distribution
open MeasureTheory
noncomputable section

/-- The normal CDF up to an additive constant, which cancels in differences. -/
def Gaussian.primitive (m v x : ℝ) : ℝ :=
  (1/2 : ℝ) * Functions.erfR.value ((x-m) / √(2*v))

theorem Gaussian.hasDerivAt_primitive (m : ℝ) {v : ℝ} (hv : 0 < v) (x : ℝ) :
    HasDerivAt (Gaussian.primitive m v) (Gaussian.pdf m v x) x := by
  have h := ((StepSource.erf_hasDerivAt ((x-m) / √(2*v))).comp x
    (((hasDerivAt_id' x).sub_const m).div_const (√(2*v)))).const_mul (1/2 : ℝ)
  convert h using 1
  unfold Gaussian.pdf
  rw [show 2 * Real.pi * v = 2 * v * Real.pi by ring,
    Real.sqrt_mul (by positivity), div_pow, Real.sq_sqrt (by positivity),
    show -(2*v)⁻¹ * (x-m)^2 = -((x-m)^2 / (2*v)) by ring]
  field_simp
  ring

/-- Average of a density with primitive F over [z-b,z-a]. -/
def Uniform.average (a b : ℝ) (F : ℝ → ℝ) (z : ℝ) :=
  (b-a)⁻¹ * (F (z-a) - F (z-b))

theorem Uniform.convolution_of_primitive {a b : ℝ} (hab : a ≤ b)
    {p F : ℝ → ℝ} (hp : Integrable p) (hF : ∀ x, HasDerivAt F (p x) x) (z : ℝ) :
    (∫ x, Uniform.pdf a b x * p (z-x)) = Uniform.average a b F z := by
  rw [Uniform.pairing hab (fun x => p (z-x)), intervalIntegral.integral_comp_sub_left p,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x) hp.intervalIntegrable]
  rfl

theorem Convolution.swap {p q r : ℝ → ℝ}
    (conv : ∀ z, (∫ x, p x * q (z-x)) = r z) (z : ℝ) :
    (∫ x, q x * p (z-x)) = r z := by
  rw [← integral_sub_left_eq_self (fun x => q x * p (z-x)) volume z, ← conv z]
  simp only [sub_sub_cancel, mul_comm]

theorem Uniform.sum_of_primitive {a b : ℝ} (hab : a ≤ b)
    {p F : ℝ → ℝ} (hp : Integrable p) (mp : Measurable p) (hF : ∀ x, HasDerivAt F (p x) x) :
    BoundedEq (Convolution.sumLaw p (Uniform.pdf a b)) (Convolution.law (Uniform.average a b F)) ∧
    BoundedEq (Convolution.sumLaw (Uniform.pdf a b) p) (Convolution.law (Uniform.average a b F)) := by
  have hc := Uniform.convolution_of_primitive hab hp hF
  exact ⟨Convolution.sum_eq_of_convolution hp (Uniform.integrable a b) mp (Uniform.measurable a b)
      (Convolution.swap hc),
    Convolution.sum_eq_of_convolution (Uniform.integrable a b) hp (Uniform.measurable a b) mp hc⟩

namespace Mixed

def sumPdf (m v a b : ℝ) := Uniform.average a b (Gaussian.primitive m v)

theorem sum (m : ℝ) {v a b : ℝ} (hv : 0 < v) (hab : a < b) :
    BoundedEq (Convolution.sumLaw (Gaussian.pdf m v) (Uniform.pdf a b))
      (Convolution.law (sumPdf m v a b)) ∧
    BoundedEq (Convolution.sumLaw (Uniform.pdf a b) (Gaussian.pdf m v))
      (Convolution.law (sumPdf m v a b)) :=
  Uniform.sum_of_primitive hab.le (Gaussian.integrable m hv) (by unfold Gaussian.pdf; fun_prop)
    (Gaussian.hasDerivAt_primitive m hv)

theorem sum_mass_one {m v a b : ℝ} (hv : 0 < v) (hab : a < b) :
    massValue (Convolution.law (sumPdf m v a b)) = some 1 := by
  rw [← (sum m hv hab).1.mass]
  exact Convolution.sum_mass_one (Gaussian.mass_one m hv) (Uniform.mass_one hab)

/-- Check the actual densities and addition map before observing the sum. -/
theorem identify (P Q : ℝ → ℝ)
    {p q : ℝ → Option ℝ} {k : ℝ → ℝ → Option (D ℝ)}
    (hp : ∀ x, p x = some (P x)) (hq : ∀ y, q y = some (Q y))
    (hk : ∀ x y, k x y = some (.dirac (x + y))) :
    GraphFibre.realBindValue (weightValue (some p) lebesgueValue) (some fun x =>
      GraphFibre.realBindValue (weightValue (some q) lebesgueValue) (some (k x))) =
      Convolution.sumLaw P Q := by
  rw [Convolution.weight_law hp, Convolution.weight_law hq,
    show k = (fun x y => some (.dirac (x + y))) from funext (fun x => funext (hk x))]
  rfl

theorem mean {p q : ℝ → ℝ} {m n v : ℝ}
    (hp : massValue (Convolution.law p) = some 1) (hq : massValue (Convolution.law q) = some 1)
    (mp : ∀ t, partialIntegral volume (fun x => some (p x * (x+t))) = some (m+t))
    (mq : ∀ t, partialIntegral volume (fun y => some (q y * (y+t))) = some (n+t))
    (hv : m+n = v) :
    ConditionalMean (Convolution.sumLaw p q) (fun x => x) v :=
  hv ▸ Convolution.sum_mean hp hq mp mq

macro "qsym_gauss_uniform " m:term:max v:term:max a:term:max b:term:max : tactic => `(tactic| (
  qsym_uniform_eval
  rw [identify (Gaussian.pdf $m $v) (Uniform.pdf $a $b)]
  · first
    | exact (sum $m (by norm_num) (by norm_num)).1
    | apply mean (Gaussian.mass_one $m (by norm_num)) (Uniform.mass_one (by norm_num))
        (Gaussian.shift_mean $m (by norm_num)) (Uniform.shift_mean (by norm_num)) (by norm_num)
  · intro x
    qsym_gauss_weight
  · qsym_uniform_weight $a $b
  · intro x y
    first | rfl | simp [add_comm]
))

macro "qsym_uniform_gauss " m:term:max v:term:max a:term:max b:term:max : tactic => `(tactic| (
  qsym_uniform_eval
  rw [identify (Uniform.pdf $a $b) (Gaussian.pdf $m $v)]
  · first
    | exact (sum $m (by norm_num) (by norm_num)).2
    | apply mean (Uniform.mass_one (by norm_num)) (Gaussian.mass_one $m (by norm_num))
        (Uniform.shift_mean (by norm_num)) (Gaussian.shift_mean $m (by norm_num)) (by norm_num)
  · qsym_uniform_weight $a $b
  · intro x
    qsym_gauss_weight
  · intro x y
    first | rfl | simp [add_comm]
))

end Mixed
end
end QSym.Distribution
