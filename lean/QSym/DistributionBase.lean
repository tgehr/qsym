import QSym.DistributionGaussianSymbolic

/-!
A positive number to the power of a value.

`b^g` is `exp(log(b)·g)` wherever `g` is defined, for a number `b` above
zero. So it is a factor of a density as the exponential is, with the
logarithm of the number in front of the exponent. The simplifier writes
`exp(x·log(2))` as `2^x`, so this is also the exponential of a rate that is
the logarithm of a number.
-/

namespace QSym.Distribution.StepSource

/-- A positive number to the power of a value, as the exponential of the
value times the logarithm of the number. -/
theorem bell_base (q : ℚ) (hq : decide (0 < q) = true) {b : Option ℝ}
    (hb : b = some (Numeric.denote (s := .real) q)) (g : ℝ → Option ℝ) :
    Bell (fun x => Functions.powerR.apply b (g x)) none none [1]
      (some fun x => Value.mul (Functions.logR.apply b) (g x)) := by
  have hq' : (0 : ℝ) < (q : ℝ) := by exact_mod_cast of_decide_eq_true hq
  have hB : b = some (q : ℝ) := by rw [hb]; simp [Numeric.denote]
  subst hB
  refine ⟨fun x => ?_, rfl⟩
  show Functions.powerR.apply (some (q : ℝ)) (g x) = _
  cases hg : g x with
  | none =>
    simp [scaleBy, symPart, expPart, Value.mul, polyEval, Function2.apply, Function1.apply,
      Functions.powerR, Functions.logR, Functions.expR, hg]
  | some y =>
    simp [scaleBy, symPart, expPart, Value.mul, polyEval, Function2.apply, Function1.apply,
      Functions.powerR, Functions.logR, Functions.expR, hg, hq', Real.rpow_def_of_pos hq']

end QSym.Distribution.StepSource
