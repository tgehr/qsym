import QSym.FillProduct

/-! Check a forward array write against the prefix invariant. Only the
transition branch uses a denominator, so the empty row needs no side
condition on any of the coordinate probabilities. -/
noncomputable section
namespace QSym.Distribution.IndependentProduct

macro "qsym_fill_step" n:term:max p:term:max state:term:max : tactic => `(tactic| (
  try qsym_indexed_expression
  try simp (disch := positivity) only [addLength, mulLength, powLength, divLength]
  try simp only [fill_start, fill_start_le, initial, Tensor.pairValue, Tensor.nilValue,
    consSome, Option.map_some, Option.some_bind]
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
      BinaryWalk.point_bind, Value.add, Value.mul, pow_succ, ← mul_two, mul_assoc, add_mul, add_assoc]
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
  qsym_fill_step $n $p (fun xs => ((xs.length : ℤ),
    Fin.cases (motive := fun _ : Fin 1 => Row) (fillRow $n (fun _ => some $seed) xs) Fin.elim0))
))

syntax "qsym_fill_register " term:max term:max term:max term:max term:max : tactic
macro_rules
  | `(tactic| qsym_fill_register $n $p $seed $f true) => `(tactic| (
    qsym_fill_step $n $p (fun xs => ((xs.length : ℤ), ($f xs.length : ℕ),
      Fin.cases (motive := fun _ : Fin 1 => Row) (fillRow $n (fun _ => some $seed) xs) Fin.elim0))
  ))
  | `(tactic| qsym_fill_register $n $p $seed $f false) => `(tactic| (
    qsym_fill_step $n $p (fun xs => ((xs.length : ℤ), fillRow $n (fun _ => some $seed) xs,
      Fin.cases (motive := fun _ : Fin 1 => ℕ) ($f xs.length) Fin.elim0))
  ))

end QSym.Distribution.IndependentProduct
