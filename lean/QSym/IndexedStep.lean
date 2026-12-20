import QSym.IndexedProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
Arithmetic obligations for the indexed product rule are local to a
reachable prefix. For instance, the denominator in i/n is positive
because the step is only needed for a prefix of length i < n.
-/
noncomputable section
namespace QSym.Distribution.IndependentProduct

open scoped QSym.Readable
variable {Γ : List Binding.Ty} (ξ : Env) (ρ : Binding.Env Γ)

theorem eval_addQ (x y : Binding.Expr Γ (.scalar .rational)) :
    (x + y).eval ξ ρ = Functions.addQ.apply (x.eval ξ ρ) (y.eval ξ ρ) := rfl

theorem eval_mulQ (x y : Binding.Expr Γ (.scalar .rational)) :
    (x * y).eval ξ ρ = Functions.mulQ.apply (x.eval ξ ρ) (y.eval ξ ρ) := rfl

macro "qsym_indexed_expression" : tactic => `(tactic| (
  simp only [Readable.vector, eval_addZ, eval_mulZ, eval_addN, eval_mulN, eval_addQ, eval_mulQ,
    Distribution.Convolution.eval_mul, Distribution.Convolution.eval_add, Binding.Expr.evalDirect_eq,
    Binding.Expr.eval, Binding.Env.cons, Expr.eval]
))

macro "qsym_indexed_evaluate" : tactic => `(tactic| (
  qsym_indexed_expression
  try qsym_uniform_eval
  try simp (disch := positivity) only [initial, addLength, mulLength, powLength, divLength]
))

/-- A product of positive reciprocal powers at most one. The base
and coefficient are checked independently of the current position. -/
macro "qsym_power_bounds" : tactic => `(tactic| (
  solve
  | ring_nf
    try simp only [inv_pow]
    repeat' first
    | solve | norm_num
    | apply mul_le_one₀
    | apply inv_le_one_of_one_le₀
    | apply one_le_pow₀
    | positivity
))

/-- Check each probability guard in its own scalar type. Clearing a
positive denominator leaves affine inequalities in the index and size. -/
macro "qsym_index_bounds" : tactic => `(tactic| (
  try constructor
  all_goals first
  | omega
  | positivity
  | qsym_power_bounds
  | try field_simp
    try first
      | rw [div_le_iff₀ (by first | positivity | linarith)]
      | rw [le_div_iff₀ (by first | positivity | linarith)]
    linarith
))

macro "qsym_indexed_steps" : tactic => `(tactic| (
  all_goals
    intro g xs h
    -- Only the transition case has a strict index bound.
    try
      have hn := Nat.zero_lt_of_lt h
      have hn' := Nat.ne_of_gt hn
      have hle := Nat.le_of_lt h
    -- Keep a natural quotient intact through ℕ → ℤ → ℚ → ℝ. Rewriting
    -- the intermediate integer cast loses the prefix bound h.
    norm_num [-Int.natCast_ediv, buffer, row, consSome, Tensor.getValue, Tensor.nilValue, Tensor.pairValue,
      Value.mask, Function1.apply, Function2.apply, Functions.floorN, Functions.castNZ,
      Functions.castZQ, Functions.castQR, Functions.maxR, Functions.addZ, Functions.mulZ,
      Functions.powNN, Functions.ltN, Functions.leN, Functions.subN, Functions.addN, Functions.mulN,
      Binding.conditionalValue, Value.not, Functions.nonzeroZ, Functions.nonzeroN,
      Functions.ltZ, Functions.leZ, Functions.addQ, Functions.mulQ, Functions.invQ,
      Functions.ltQ, Functions.leQ, Functions.nonzeroQ, Value.lt, Value.le,
      h, *, max_eq_right, Nat.cast_nonneg]
    all_goals try simp (disch := omega) only [Nat.cast_sub, if_pos, Option.some_bind,
      Binding.definedValue, Binding.guardValue, Option.isSome]
    all_goals try simp (disch := positivity) only [if_neg, ne_of_gt, Option.some_bind]
    all_goals simp (disch := positivity) [-Int.natCast_ediv, Nat.floor_add_natCast, Nat.floor_add_one, Nat.floor_add_ofNat,
        add_neg_eq_zero, stagedAnd, put _ _ h, two_bind, massValue, integrate,
        Value.nonzero, Value.not, Binding.conditionalValue, BinaryWalk.point_bind] <;> first
      | rfl
      | have hs := Nat.succ_le_of_lt h
        have hq := (Nat.cast_le (α := ℚ)).mpr hs
        have hr := (Nat.cast_le (α := ℝ)).mpr hs
        norm_num at hq hr
        have hiq := Nat.cast_nonneg (α := ℚ) xs.length
        have hir := Nat.cast_nonneg (α := ℝ) xs.length
        -- Some kernels already have a statically discharged guard.
        try
          first
          | rw [if_pos]
            case hc => qsym_index_bounds
          | rw [if_neg]
            case hc =>
              try simp only [not_lt, not_le, not_or, not_not]
              qsym_index_bounds
        simp [two_bind, massValue, integrate, Value.nonzero, BinaryWalk.point_bind,
          sub_eq_add_neg, div_eq_mul_inv, add_comm]
        -- The rendered probabilities may have a common denominator.
        all_goals congr 3 <;> field_simp <;> ring_nf <;> simp
))


macro "qsym_indexed_product " n:term:max p:term:max : tactic => `(tactic| (
  qsym_indexed_evaluate
  first
  | refine indexed_normalized $n $p row ?_ ?_
  | refine indexed_raw $n $p row ?_ ?_
  | refine independent_image $n (coins $p) row row ?_ ?_
  · qsym_stage_open
    refine staged_indexed $n $p ?_ ?_
    qsym_indexed_steps
  · qsym_row_projection
))

end QSym.Distribution.IndependentProduct
