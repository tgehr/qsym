import QSym.DistributionCoordinateGrid
import QSym.DistributionGaussianInterval

/-! Signed chain rules for the Gaussian error function and its complement. -/
noncomputable section
namespace QSym.Distribution.GraphFibre.Coordinates.Grid.Slope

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

end QSym.Distribution.GraphFibre.Coordinates.Grid.Slope
