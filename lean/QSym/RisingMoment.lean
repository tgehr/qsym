import QSym.RisingSeries

/-! Evaluate an affine score against a rising factorial series. This is a
scalar equality, valid under binders and in partial higher-order programs.
In particular the score need not be a probability or a normalized weight. -/
noncomputable section
namespace QSym.Distribution.Rising

theorem affine_sum (r q a b : ℝ) (hr : 0 ≤ r) (hq : 0 ≤ q) (hc : q < 1)
    {row : ℕ → Option ℝ} {z : Option ℝ}
    (hrow : ∀ i, row i = some ((a + b*i) * coeff r i * q^i))
    (hz : z = some ((a + b*r*q/(1-q)) * (1-q)^(-r))) :
    Summation.value norm (some row) = z := by
  have h := ((total hr hq hc).mul_left a).add ((first hr hq hc).mul_left b)
  rw [hz]
  have hp := sub_pos.mpr hc
  have hp' := Real.rpow_pos_of_pos hp r
  rw [show (a + b*r*q/(1-q)) * (1-q)^(-r) =
      a*((1-q)^r)⁻¹ + b*(r*q*((1-q)^(r+1))⁻¹) by
    rw [Real.rpow_neg hp.le, Real.rpow_add hp, Real.rpow_one]
    field_simp
    ring]
  refine Summation.of_hasSum _ _ _ _ ?_ h.summable.norm h
  intro i
  rw [hrow]
  congr 1
  ring

#qsym_check_axioms affine_sum

theorem pascal (i k : ℕ) (r : ℝ) (h : r = k+1) :
    coeff r i = ((i+k).choose k : ℝ) := by
  rw [h, ← Nat.cast_add_one]
  exact rising_choose k i

macro "qsym_rising_moment " r:term:arg q:term:arg a:term:arg b:term:arg " qsym_pascal_column " k:term:arg : tactic => `(tactic| (
  simp only [Binding.Expr.eval, Binding.Env.cons, Expr.eval]
  refine affine_sum $r $q $a $b (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  · intro i
    rw [pascal i $k $r (by norm_num)]
    norm_num [Functions.castQR, Functions.castZQ, Functions.castNZ, Functions.addN, Functions.mulN,
      Functions.addZ, Functions.mulZ, Functions.addQ, Functions.mulQ, Binding.chooseValue,
      Functions.powQN, Functions.powRN, Function1.apply, Function2.apply, Value.add, Value.mul,
      Nat.choose_symm_add (b := $k), Nat.add_comm $k i] <;> ring
  · norm_num [Function2.apply, Functions.powerR, Value.mul]
))

macro "qsym_rising_moment " r:term:arg q:term:arg a:term:arg b:term:arg : tactic => `(tactic| (
  simp only [Binding.Expr.eval, Binding.Env.cons, Expr.eval]
  refine affine_sum $r $q $a $b (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  · intro i
    qsym_eval_products
    rw [product $r]
    · norm_num [Functions.castQR, Functions.castZQ, Functions.castNZ, Functions.addN, Functions.mulN,
        Functions.addZ, Functions.mulZ, Functions.addQ, Functions.mulQ,
        Functions.powQN, Functions.powRN, Function1.apply, Function2.apply, Value.add, Value.mul]
      <;> ring
    · intro j
      have hj : (1 : ℝ) + j ≠ 0 := by positivity
      have hj' : (j : ℝ) + 1 ≠ 0 := by positivity
      norm_num [Tensor.getValue, Tensor.consValue, Tensor.nilValue, Functions.castQR, Functions.castZQ,
        Functions.castNZ, Functions.addN, Functions.mulN, Functions.addZ, Functions.mulZ, Functions.addQ,
        Functions.mulQ, Function1.apply, Function2.apply, Value.add, Value.mul, Value.inv, hj, hj',
        div_eq_mul_inv] <;> ring_nf <;> simp
  · norm_num [Function2.apply, Functions.powerR, Value.mul]
))

end QSym.Distribution.Rising
