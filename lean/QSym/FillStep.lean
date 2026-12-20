import QSym.FillProduct
import QSym.PowerRegister

/-! Check a forward array write against the prefix invariant. Only the
transition branch uses a denominator, so the empty row needs no side
condition on any of the coordinate probabilities. -/
noncomputable section
namespace QSym.Distribution.IndependentProduct

macro "qsym_fill_prepare" : tactic => `(tactic| (
  try qsym_indexed_expression
  try simp (disch := positivity) only [addLength, mulLength, powLength, divLength]
  try simp only [fill_start, fill_start_le, initial, Tensor.pairValue, Tensor.nilValue,
    consSome, Option.map_some, Option.some_bind]
))

macro "qsym_fill_step" n:term:max p:term:max state:term:max : tactic => `(tactic| (
  first
  | refine fill_atomic $n $p $state ?_ ?_
  | refine fill_atomic_raw $n $p $state ?_ ?_
  | refine fill_eq $n $p $state ?_ ?_
  | refine fill_bind $n $p $state ?_ ?_
  all_goals
    intro g xs h
    try
      have hn := Nat.zero_lt_of_lt h
      have hn' := Nat.ne_of_gt hn
      have hle := Nat.le_of_lt h
    norm_num [fillRow, Binding.guardValue, diracValue, consSome, Tensor.getValue,
      Tensor.nilValue, Tensor.pairValue, Value.mask, Function1.apply, Function2.apply,
      Functions.floorN, Functions.castNZ, Functions.castZQ, Functions.castQR,
      Functions.addZ, Functions.mulZ, Functions.ltN, Functions.leN, Functions.subN,
      Functions.addN, Functions.mulN, Functions.powNN, Binding.conditionalValue, Value.not,
      Functions.nonzeroZ, Functions.nonzeroN, Functions.ltZ, Functions.leZ,
      Functions.addQ, Functions.mulQ, Functions.invQ, Functions.ltQ, Functions.leQ,
      Functions.nonzeroQ, Value.lt, Value.le, h, *, max_eq_right, Nat.cast_nonneg]
  -- A cast of a successor bound can be distributed over the addition.
  -- Discharge its signed comparison from the natural prefix length.
  all_goals try simp (disch := omega) only [if_pos, if_neg]
  try swap
  · try simp (disch := positivity) only [if_neg, ne_of_gt, Option.some_bind]
    simp (disch := positivity) [add_neg_eq_zero, fill_false _ _ _ h, fill_true _ _ _ h,
      fill_put _ _ _ h, stagedAnd, two_bind, massValue, integrate, Value.nonzero,
      BinaryWalk.point_bind, Value.add, Value.mul, ← Register.step, pow_succ, sq, ← mul_two, mul_assoc, add_mul, add_assoc]
    all_goals
      rw [if_pos]
      case hc =>
        first
        | qsym_power_bounds
        | have hs := Nat.succ_le_of_lt h
          have hq := (Nat.cast_le (α := ℚ)).mpr hs
          have hr := (Nat.cast_le (α := ℝ)).mpr hs
          norm_num at hq hr
          have hiq := Nat.cast_nonneg (α := ℚ) xs.length
          have hir := Nat.cast_nonneg (α := ℝ) xs.length
          qsym_index_bounds
      simp [two_bind, massValue, integrate, Value.nonzero, BinaryWalk.point_bind, Value.add,
        Value.mul, sub_eq_add_neg, div_eq_mul_inv]
      all_goals congr 3 <;> ring
  all_goals try simp only [row, h, fill_lookup_done _ _ _ h]
))

macro "qsym_fill_product " n:term:max p:term:max seed:term:max : tactic => `(tactic| (
  qsym_fill_prepare
  qsym_fill_step $n $p (fun xs => ((xs.length : ℤ),
    Fin.cases (motive := fun _ : Fin 1 => Row) (fillRow $n (fun _ => some $seed) xs) Fin.elim0))
))

syntax "qsym_fill_with " term:max term:max term:max term:max term:max : tactic
macro_rules
  | `(tactic| qsym_fill_with $n $p $seed $f true) => `(tactic| (
    qsym_fill_step $n $p (fun xs => ((xs.length : ℤ), $f xs.length,
      Fin.cases (motive := fun _ : Fin 1 => Row) (fillRow $n (fun _ => some $seed) xs) Fin.elim0))
  ))
  | `(tactic| qsym_fill_with $n $p $seed $f false) => `(tactic| (
    qsym_fill_step $n $p (fun xs => ((xs.length : ℤ), fillRow $n (fun _ => some $seed) xs,
      Fin.cases (motive := fun _ : Fin 1 => _) ($f xs.length) Fin.elim0))
  ))

/-- Prove a uniform step at an abstract bound before specializing it to
a concrete length. An auxiliary theorem prevents kernel reduction from
evaluating a rapidly growing register in the dead transition at exit.
When the length also occurs in a factor retain the original dependency. -/
macro "qsym_fill_register " n:term:max p:term:max seed:term:max f:term:max last:term:max : tactic =>
  `(tactic| (
    qsym_fill_prepare
    first
    | try simp only [Nat.reduceAdd]
      generalize ($n : ℕ) = bound
      as_aux_lemma => qsym_fill_with bound $p $seed $f $last
    | qsym_fill_with $n $p $seed $f $last
  ))

end QSym.Distribution.IndependentProduct
