import QSym.UniformLaw

/-! Closed forms for scalar cumulative projections. The case proofs only
use the reduced projection, so no assumption about the generator or the
underlying measure is made here. -/
namespace QSym.Cumulative

theorem mask {A : Type} [Zero A] {x : A} {p : Prop} [Decidable p] :
    Value.mask (some (decide p)) (some x) = some (if p then x else 0) := by
  by_cases h : p <;> simp [h, Value.mask]

theorem conj {p q : Prop} [Decidable p] [Decidable q] :
    Value.and (some (decide p)) (some (decide q)) = some (decide (p ∧ q)) := by
  by_cases h : p <;> simp [h, Value.and]

macro "qsym_cdf_eval" : tactic => `(tactic| (
  simp only [Binding.Expr.evalDirect_eq, Readable.scalar, Binding.Expr.eval, Expr.eval_productR,
    Expr.eval_sumR, Region.fold, Positive.repeat, Expr.eval, Value.add, Value.mul, mask, conj,
    Value.le, Value.lt, Functions.castQR, Functions.castZQ, Functions.castNZ, Function1.apply,
    Option.bind_eq_bind, Option.map_some, Option.map_some', Option.pure_def, Option.some_bind, Option.some.injEq]
  norm_num [← Bool.decide_and, Bool.cond_decide, Nat.cast_ite, Int.cast_ite, apply_ite (fun z : ℚ => (z:ℝ))]
))

-- Check each open cell by a polynomial identity. At the cuts themselves
-- evaluate both presentations independently, including strict endpoints.
macro "qsym_cdf_poly" : tactic => `(tactic| (
  simp only [ite_and]
  repeat' first | linarith | split
  all_goals ring
))

macro "qsym_cdf_cut " v:ident k:term:max : tactic => `(tactic| (
  rcases lt_trichotomy $v ($k : ℝ) with h | e | h
  · qsym_cdf_poly
  · subst $v; norm_num
))

-- Eliminate the clipping on the parameter before comparing the ramps.
macro "qsym_cdf_ramps " v:ident a:term:max b:term:max : tactic => `(tactic| (
  rcases le_or_gt $v ($a : ℝ) with h | h
  · simp (disch := linarith) only [ite_and, if_pos, if_neg, min_eq_left, min_eq_right, max_eq_left, max_eq_right]
    simp only [min_def, max_def, ite_and]
    repeat' first | linarith | split
  rcases le_or_gt $v ($b : ℝ) with k | k <;>
    simp (disch := linarith) only [ite_and, if_pos, if_neg, min_eq_left, min_eq_right, max_eq_left, max_eq_right] <;>
    simp only [min_def, max_def, ite_and] <;>
    repeat' first | linarith | split
))

end QSym.Cumulative
