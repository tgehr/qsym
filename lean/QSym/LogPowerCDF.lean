import QSym.LogPowers

/-! Upper tails of products of independent uniforms. At a positive
threshold the CDF is the threshold times a truncated exponential series. -/
noncomputable section
namespace QSym.Distribution.Uniform.Mellin
open MeasureTheory Set

/-- Cumulative probability on the unit interval for the density of degree n. -/
def cdf : ℕ → ℝ → ℝ
  | 0, t => t
  | n+1, t => cdf n t + t * (-Real.log t)^(n+1) / (n+1).factorial

theorem cdf_one (n : ℕ) : cdf n 1 = 1 := by
  induction n <;> simp [cdf, *]

private theorem deriv (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (cdf n) ((-Real.log x)^n / n.factorial) x := by
  induction n with
  | zero => simpa using hasDerivAt_id x
  | succ n ih =>
    have next := ((hasDerivAt_id x).mul ((Real.hasDerivAt_log hx).neg.pow (n+1))).div_const
      ((n+1).factorial : ℝ)
    refine (ih.add next).congr_deriv ?_
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel, id]
    field_simp
    ring

theorem tail (n : ℕ) {t : ℝ} (hp : 0 < t) (hle : t ≤ 1) :
    (∫ x, pdf n x * (if t < x then (1 : ℝ) else 0)) = 1 - cdf n t := by
  let f (x : ℝ) := (-Real.log x)^n / n.factorial
  have cut (x : ℝ) :
      pdf n x * (if t < x then (1 : ℝ) else 0) = (Ioc t 1).indicator f x := by
    by_cases hx : t < x
    · simp [pdf, indicator, f, hx, hp.trans hx]
    · simp [indicator, hx]
  simp_rw [cut]
  rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hle]
  have d (x : ℝ) (hx : x ∈ uIcc t 1) : HasDerivAt (cdf n) (f x) x := by
    rw [uIcc_of_le hle] at hx
    exact deriv n (hp.trans_le hx.1).ne'
  have cont : ContinuousOn f (Icc t 1) := by
    intro x hx
    exact (((Real.continuousAt_log (hp.trans_le hx.1).ne').neg.pow n).div_const _).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d (cont.intervalIntegrable_of_Icc hle), cdf_one]

theorem tail_le (n : ℕ) {t : ℝ} (hp : 0 < t) (hle : t ≤ 1) :
    (∫ x, pdf n x * (if t ≤ x then (1 : ℝ) else 0)) = 1 - cdf n t := by
  rw [← tail n hp hle]
  apply integral_congr_ae
  filter_upwards [show ∀ᵐ x : ℝ, x ≠ t from by simp [ae_iff]] with x hx
  simp only [le_iff_lt_or_eq, Ne.symm hx, or_false]

theorem tail_bool (n : ℕ) (strict : Bool) {t : ℝ} (hp : 0 < t) (hle : t ≤ 1) :
    (∫ x, pdf n x * (if (if strict then decide (t < x) else decide (t ≤ x)) then (1 : ℝ) else 0)) =
      1 - cdf n t := by
  cases strict
  · simpa using tail_le n hp hle
  · simpa using tail n hp hle

#qsym_check_axioms tail
#qsym_check_axioms tail_le
#qsym_check_axioms tail_bool
end QSym.Distribution.Uniform.Mellin
