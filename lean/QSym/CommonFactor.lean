import QSym.Convolution

/-! A common positive factor can be canceled at a terminal normalization
by checking every total test against the original weighted tree. -/
namespace QSym.Distribution

theorem normalize_common {α : Type} {a b : Option (D α)} (z : ℝ) (positive : 0 < z)
    (mass : massValue a = some z)
    (pairing : ∀ f : α → ℝ, a.bind (fun d => integrate d (fun x => some (f x))) =
      Value.mul (some z) (b.bind fun d => integrate d (fun x => some (f x)))) :
    Normalized a b := by
  refine ⟨z, positive, mass, ?_⟩
  intro f
  have scale : ((scaleValue (some z⁻¹) a).bind fun d => integrate d (fun x => some (f x))) =
      Value.mul (some z⁻¹) (a.bind fun d => integrate d (fun x => some (f x))) := by
    cases a <;> rfl
  rw [scale, pairing]
  cases b.bind (fun d => integrate d (fun x => some (f x))) <;>
    simp [Value.mul, ← mul_assoc, positive.ne']

macro "qsym_eval_factor" : tactic => `(tactic| (
  simp only [Binding.Expr.evalDirect_eq, Convolution.eval_mul, Convolution.eval_add,
    Readable.addD, Readable.scaleD, Readable.scaleRatD, Readable.δ, Readable.zeroD,
    Readable.scalar, Readable.nat, Readable.int, Readable.real, Readable.rat, Readable.ratR,
    Readable.intR, Readable.natR, Readable.fracR, Readable.pair, Readable.vector,
    Readable.consV, Readable.nilV, Binding.Expr.eval, Expr.eval_productR, Expr.eval_sumR,
    Region.fold, Positive.repeat, Expr.eval]
  simp (disch := positivity) only [Functions.pi, Functions.sqrtR, Functions.expR,
    Functions.castQR, Functions.castNZ, Functions.castZQ, Function1.apply, Value.inv,
    Value.mul, Value.add, Option.bind_some, Option.some_bind, if_true, if_pos, if_neg]
))

/-- Compare a rational threshold with a scaled square root without
    approximating either side. -/
theorem root_gap_pos {x k r : ℝ} (hx : 0 < x) (hr : 0 ≤ r)
    (gap : k^2 * r < x^2) : 0 < x - k * Real.sqrt r := by
  have h : (k * Real.sqrt r)^2 < x^2 := by
    rwa [mul_pow, Real.sq_sqrt hr]
  exact sub_pos.mpr (lt_of_not_ge (fun le =>
    (not_le.mpr h) (pow_le_pow_left₀ hx.le le 2)))

/-- A decaying exponential lies at most one, strictly below one away
    from the origin. Keep the equality case separate. -/
theorem exp_gap_pos {x k r : ℝ} (hk : 0 < k) (hr : r ≤ 0)
    (gap : k < x ∨ k ≤ x ∧ r < 0) : 0 < x - k * Real.exp r := by
  apply sub_pos.mpr
  rcases gap with h|⟨h,hr'⟩
  · simpa using lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr hr) hk.le)
      (show k * 1 < x by simpa)
  · exact lt_of_lt_of_le (mul_lt_of_lt_one_right hk (Real.exp_lt_one_iff.mpr hr')) h

theorem mask_inverse {x : Option ℝ} {z : ℝ} (hz : 0 < z) (hx : x = some z) :
    Value.mask (Value.nonzero x) (Value.inv x) = some z⁻¹ := by
  subst x
  simp [Value.mask, Value.nonzero, Value.inv, hz.ne']

macro "qsym_factor_positive" : tactic => `(tactic| (
  repeat' first
    | positivity
    | apply root_gap_pos <;> norm_num
    | apply exp_gap_pos <;> norm_num
    | (apply sub_pos.mpr; apply Real.exp_lt_exp.mpr; norm_num)
    | (apply sub_pos.mpr; apply Real.exp_lt_one_iff.mpr; norm_num)
    | (apply sub_pos.mpr; apply Real.one_lt_exp_iff.mpr; norm_num)
    | apply mul_pos
    | apply add_pos
))

macro "qsym_common " z:term:arg : tactic => `(tactic| (
  qsym_eval_factor
  refine normalize_common $z (by qsym_factor_positive) ?_ ?_
  · qsym_collect_pairing <;> try simp
  · intro f
    qsym_collect_pairing <;> try simp
))

macro "qsym_common_mean " z:term:arg : tactic => `(tactic| (
  qsym_eval_factor
  refine ⟨$z, by qsym_factor_positive, ?_, ?_⟩
  · qsym_collect_pairing <;> try simp
  · qsym_collect_pairing <;> try simp
))

end QSym.Distribution
