import QSym.DistributionTrigonometricIntegral
import QSym.DistributionGaussianInterval

noncomputable section
namespace QSym.Distribution.StepSource
open MeasureTheory Set

/-- `exp(-u²)/√π`, as the frontend writes it. -/
def errorBell (v : Option ℝ) : Option ℝ :=
  Value.mul (Functions.expR.apply (Value.mul (some ((-1:ℤ):ℝ)) (Value.mul v v)))
    (Value.inv (Functions.sqrtR.apply (some Functions.pi)))

private theorem errorBell_apply (x : ℝ) :
    errorBell (some x) = some (Real.exp (-(x * x)) * (√Real.pi)⁻¹) := by
  have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  simp [errorBell, Value.mul, Value.inv, Function1.apply, Functions.expR, Functions.sqrtR,
    Functions.pi, Real.pi_pos.le, hpi]

private theorem errorBell_deriv (x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.exp (-(y * y)) * (√Real.pi)⁻¹)
      (-(x * (2 / √Real.pi * Real.exp (-x ^ 2)))) x := by
  have h := (((hasDerivAt_id x).mul (hasDerivAt_id x)).neg.exp).mul_const (√Real.pi)⁻¹
  convert h using 1
  simp only [id]
  ring_nf

namespace HasPrimitive

/-- The error function: `u·erf(u) + exp(-u²)/√π`. -/
theorem erf : HasPrimitive Functions.erfR.apply
    (fun v => Value.add (Value.mul v (Functions.erfR.apply v)) (errorBell v)) := by
  refine ⟨Functions.erfR.value,
    fun x => x * Functions.erfR.value x + Real.exp (-(x * x)) * (√Real.pi)⁻¹, erf_apply,
    fun x => ?_, continuous_iff_continuousAt.2 fun x => (erf_hasDerivAt x).continuousAt,
    fun x => ?_⟩
  · show Value.add (Value.mul (some x) (Functions.erfR.apply (some x))) (errorBell (some x)) = _
    rw [erf_apply, errorBell_apply]; rfl
  · have h := ((hasDerivAt_id x).mul (erf_hasDerivAt x)).add (errorBell_deriv x)
    convert h using 1
    simp only [id]
    ring

/-- Its complement: `u·erfc(u) - exp(-u²)/√π`. -/
theorem erfc : HasPrimitive Functions.erfcR.apply
    (fun v => Value.add (Value.mul v (Functions.erfcR.apply v))
      (Value.mul (some ((-1:ℤ):ℝ)) (errorBell v))) := by
  refine ⟨Functions.erfcR.value,
    fun x => x * Functions.erfcR.value x + (-1) * (Real.exp (-(x * x)) * (√Real.pi)⁻¹), erfc_apply,
    fun x => ?_, continuous_iff_continuousAt.2 fun x => (erfc_hasDerivAt x).continuousAt,
    fun x => ?_⟩
  · show Value.add (Value.mul (some x) (Functions.erfcR.apply (some x)))
      (Value.mul (some ((-1:ℤ):ℝ)) (errorBell (some x))) = _
    rw [erfc_apply, errorBell_apply]; simp [Value.add, Value.mul]
  · have h := ((hasDerivAt_id x).mul (erfc_hasDerivAt x)).add ((errorBell_deriv x).const_mul (-1))
    convert h using 1
    simp only [id]
    ring

end HasPrimitive
end QSym.Distribution.StepSource
