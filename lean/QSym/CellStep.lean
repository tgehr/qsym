import QSym.CellProduct
import QSym.Statistics

/-! Reify one loop iteration at a fresh scalar coordinate. The draw can
contain local binders, conditionals, continuous distributions and sums.
No commutation of integrations or cancellation of failure is required. -/
noncomputable section
namespace QSym.Distribution.IndependentProduct

def cellEnv (ξ : Env) (slot i : ℕ) : Env :=
  { ξ with natural := fun j => if j = slot then i else ξ.natural j }

/-- The scalar observer may use the graph presentation. Only transfer its
total scores. The product itself always uses ordinary ordered bind. -/
theorem cell_real_moment {α : Type} {m : Option (D α)} {k : Option (α → Option (D ℝ))}
    {score : ℝ → ℝ} {v : ℝ} (h : RawIntegral (GraphFibre.realBindValue m k) score v) :
    RawIntegral (bindValue m k) score v :=
  (GraphFibre.realBind_total m k score).symm.trans h

theorem bind_guard {α β : Type} (p : Option Bool) (x : Option (D α))
    (k : α → Option (D β)) :
    bindValue (Binding.guardValue p x) (some k) =
      Binding.guardValue p (bindValue x (some k)) := by
  rcases p with _|(_|_) <;> rfl

theorem bind_choice {α β : Type} (p : Option Bool) (x y : Option (D α))
    (k : α → Option (D β)) :
    bindValue (Binding.conditionalValue p x y) (some k) =
      Binding.conditionalValue p (bindValue x (some k)) (bindValue y (some k)) := by
  rcases p with _|(_|_) <;> rfl

#qsym_check_axioms cell_real_moment
#qsym_check_axioms bind_guard
#qsym_check_axioms bind_choice

theorem cell_advance {α β : Type} {n : ℕ} {seed : ℕ → Option α} {xs : List α} (h : xs.length < n)
    {x : α} {f : PointState α → β} {step : ℕ → Option α}
    (hit : step xs.length = some x)
    (keep : ∀ i, i < n → i ≠ xs.length → step i = cellLookup n seed xs i) :
    f (↑xs.length+1, Fin.cases (motive := fun _ : Fin 1 => PointRow α)
      (n, Fin.cases (motive := fun _ : Fin 1 => ℕ → Option α)
        (fun i => if i < n then step i else none) Fin.elim0) Fin.elim0) =
    f (↑xs.length+1, Fin.cases (motive := fun _ : Fin 1 => PointRow α)
      (n, Fin.cases (motive := fun _ : Fin 1 => ℕ → Option α)
        (cellLookup n seed (xs ++ [x])) Fin.elim0) Fin.elim0) := by
  rw [cell_update n seed xs h x hit keep]

#qsym_check_axioms cell_advance

macro "qsym_cell_congr " h:term:max : tactic => `(tactic| (
  repeat' first
    | rfl
    | (refine cell_advance $h ?_ ?_
       · simp [Binding.conditionalValue, Value.mask, Value.and, cell_or_false, Value.or.eq_2,
           Value.add, point_cons, point_empty]
       · intro j hj hne
         simp [hne, Binding.conditionalValue, Value.mask, Value.and, cell_or_false, Value.or.eq_2,
           Value.add_zero_left, Value.add_zero_right])
    | (apply congrArg (bindValue _); apply congrArg some; funext)
    | apply congrArg (scaleValue _)
    | apply congr (congrArg addValue ?_)
    | apply congrArg (Option.bind _); funext
    | apply congrArg (ite _ _)
))

macro "qsym_cell_step " n:term:max live:ident draw:ident kernel:ident : tactic => `(tactic| (
  try qsym_indexed_expression
  try simp (disch := positivity) only [addLength, mulLength, powLength, divLength]
  try simp only [initial, Tensor.pairValue, Tensor.nilValue, consSome, Option.map_some,
    Option.some_bind, cell_start, cell_start_le]
  first
  | refine cell_product_bind $n _ _ ?_ ?_
  | refine cell_checked_bind $n _ _ ?_ ?_
  swap
  · intro g xs h
    try unfold $live
    unfold $draw $kernel
    try qsym_indexed_expression
    have hi := (Nat.cast_lt (α := ℤ)).mpr h
    norm_num at hi
    try simp only [Expr.eval_productR, Expr.eval_sumR, Region.fold, Positive.repeat, Expr.eval]
    norm_num [cellState, cellEnv, Binding.guardValue, consSome, Tensor.getValue,
      Tensor.nilValue, Tensor.pairValue, Function1.apply, Function2.apply,
      Functions.floorN, Functions.castNZ, Functions.castZQ, Functions.castQR,
      Functions.addZ, Functions.mulZ, Functions.ltN, Functions.leN, Functions.addN,
      Functions.mulN, Binding.conditionalValue, Value.not, Functions.nonzeroZ,
      Functions.ltZ, h, hi, add_neg_eq_zero, cellChecked, Value.add.eq_1, Value.mul.eq_1]
    try simp only [bindValue_assoc, bind_addValue, bind_scaleValue, bind_guard, bind_choice,
      bind_diracValue, bind_zeroValue, Option.some_bind]
    try norm_num [diracValue, BinaryWalk.point_bind, massValue, integrate,
      Value.nonzero, Binding.conditionalValue, zeroValue]
    qsym_cell_congr h
  all_goals
    try
      intro g xs h
      rw [cell_done _ _ _ h]
      try simp only [mapSome, Option.some_bind, Tensor.getValue]
      try rw [point_exit $n]
))

end QSym.Distribution.IndependentProduct
