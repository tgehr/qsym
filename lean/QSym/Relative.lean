import QSym.CommonFactor

/-! Relative likelihoods at terminal observations. A normalized finite
measure is unchanged by a common positive scale. We first prove the
equality of each pair of weights by checking their squares, then use the
original measure to establish the reported mass and arbitrary score. -/

namespace QSym.Distribution

/-- Distinct square-root presentations can only be compared by their
squares after the signs have been checked independently. -/
macro "qsym_relative_weight" : tactic => `(tactic| (
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  simp (disch := positivity) only [← Real.exp_add, mul_pow, inv_pow,
    Real.sq_sqrt, mul_inv, Real.exp_zero]
  <;> ring_nf
))

/-- Keep the elementary factors intact during expansion. Constant zero
paths may be eliminated only after the partial operations in their
weights have been discharged by qsym_eval_factor. -/
macro "qsym_relative_sum" : tactic => `(tactic| (
  simp only [withFailure, bindValue, Distribution.bind,
    massValue, integrate, scaleValue, addValue, diracValue, zeroValue,
    Option.map_some', Option.pure_def, Option.bind_eq_bind, Option.some_bind,
    Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one,
    Option.some.injEq, Readable.bool, Expr.eval, Value.mul, Value.add,
    if_true, if_false, Option.bind_some]
))

end QSym.Distribution
