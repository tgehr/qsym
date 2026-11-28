import QSym.DistributionCoordinateInterval
import QSym.DistributionGaussianInterval

/-! Signed chain rules for the Gaussian error function and its complement. -/
noncomputable section
namespace QSym.Distribution.GraphFibre.Coordinates.Grid

private def erfJacobian (v : Option ℝ) : Option ℝ :=
  Value.mul (Value.mul (some ((2 : ℤ) : ℝ)) (Value.inv (Functions.sqrtR.apply (some Functions.pi))))
    (Functions.expR.apply (Value.mul (some ((-1 : ℤ) : ℝ)) (v.map (fun x => x ^ 2))))

private theorem erfJacobian_some (x : ℝ) :
    erfJacobian (some x) = some (2 / √Real.pi * Real.exp (-x^2)) := by
  have h : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  simp [erfJacobian, Functions.pi, Functions.sqrtR, Functions.expR, Function1.apply,
    Value.inv, Value.mul, Real.pi_pos.le, h.ne', div_eq_mul_inv]

private theorem erf_contDiff : ContDiff ℝ 1 Functions.erfR.value := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun x => (StepSource.erf_hasDerivAt x).differentiableAt, ?_⟩
  have dr : deriv Functions.erfR.value = fun x => 2 / √Real.pi * Real.exp (-x ^ 2) :=
    funext fun x => (StepSource.erf_hasDerivAt x).deriv
  rw [dr]
  fun_prop

namespace Slope

theorem erf {f d} (h : Slope f d) :
    Slope (fun x => Functions.erfR.apply (f x)) (fun x => Value.mul (erfJacobian (f x)) (d x)) :=
  chain h _ _ _ _ erf_contDiff StepSource.erf_hasDerivAt StepSource.erf_apply erfJacobian_some

theorem erfc {f d} (h : Slope f d) :
    Slope (fun x => Functions.erfcR.apply (f x))
      (fun x => Value.mul (Value.mul (some ((-1 : ℤ) : ℝ)) (erfJacobian (f x))) (d x)) := by
  apply chain h Functions.erfcR.apply (fun v => Value.mul (some ((-1 : ℤ) : ℝ)) (erfJacobian v)) Functions.erfcR.value (fun x => -(2 / √Real.pi * Real.exp (-x ^ 2)))
    (contDiff_const.sub erf_contDiff) StepSource.erfc_hasDerivAt StepSource.erfc_apply
  intro x
  simp [erfJacobian_some, Value.mul]

end Slope

private theorem erfJac_pos (x : ℝ) : 0 < 2 / √Real.pi * Real.exp (-x^2) :=
  mul_pos (div_pos (by norm_num) (Real.sqrt_pos.2 Real.pi_pos)) (Real.exp_pos _)

theorem erf_strictMono : StrictMono Functions.erfR.value :=
  strictMono_of_deriv_pos fun x => (StepSource.erf_hasDerivAt x).deriv.symm ▸ erfJac_pos x

theorem erfc_strictAnti : StrictAnti Functions.erfcR.value := strictAnti_of_deriv_neg fun x => by
  rw [(StepSource.erfc_hasDerivAt x).deriv]; exact neg_neg_of_pos (erfJac_pos x)

/-- The derivative gives a smooth local inverse on the image of either
error function, including at the actual values and traces of a piecewise chart. -/
def ScalarChange.erf : ScalarChange Set.univ Functions.erfR.value Functions.erfR.apply erfJacobian := by
  refine ⟨.ofInjOn isOpen_univ erf_strictMono.injective.injOn (fun _ _ => erf_contDiff.contDiffAt) ?_,
    fun x _ => StepSource.erf_apply x, ?_⟩
  · intro x _; rw [(StepSource.erf_hasDerivAt x).deriv]; exact (erfJac_pos x).ne'
  · intro x _; rw [(StepSource.erf_hasDerivAt x).deriv, abs_of_pos (erfJac_pos x)]; exact erfJacobian_some x

def ScalarChange.erfc : ScalarChange Set.univ Functions.erfcR.value Functions.erfcR.apply erfJacobian := by
  have smooth : ContDiff ℝ 1 Functions.erfcR.value := contDiff_const.sub erf_contDiff
  refine ⟨.ofInjOn isOpen_univ erfc_strictAnti.injective.injOn (fun _ _ => smooth.contDiffAt) ?_,
    fun x _ => StepSource.erfc_apply x, ?_⟩
  · intro x _; rw [(StepSource.erfc_hasDerivAt x).deriv]; exact neg_ne_zero.mpr (erfJac_pos x).ne'
  · intro x _; rw [(StepSource.erfc_hasDerivAt x).deriv, abs_neg, abs_of_pos (erfJac_pos x)]; exact erfJacobian_some x

theorem Directed.erf {down f} (v : Directed down f) :
    Directed down (fun x => Functions.erfR.apply (f x)) :=
  Directed.changeOn ScalarChange.erf false (fun x _ => (StepSource.erf_hasDerivAt x).deriv.symm ▸ (erfJac_pos x).le) (.univ _) v

theorem Directed.erfc {down f} (v : Directed down f) :
    Directed (!down) (fun x => Functions.erfcR.apply (f x)) :=
  Directed.changeOn ScalarChange.erfc true (fun x _ => (StepSource.erfc_hasDerivAt x).deriv.symm ▸ neg_nonpos.mpr (erfJac_pos x).le) (.univ _) v

end QSym.Distribution.GraphFibre.Coordinates.Grid
