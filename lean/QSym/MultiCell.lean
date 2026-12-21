import QSym.CellStep
import QSym.FillStep
import QSym.RealFill

/-! A product over iterations, with a single joint sample at each index.
Projecting the history separately for each row preserves the order of
integration, even when the factors have different carriers. -/
noncomputable section
namespace QSym.Distribution.IndependentProduct

variable {α β γ S : Type}

/-- A single ordered draw, with the left coordinate sampled first. -/
def orderedPair (a : Option (D α)) (b : Option (D β)) : Option (D (α × β)) :=
  bindValue a (some fun x => bindValue b (some fun y => some (.dirac (x,y))))

theorem ordered_pair_mass {a : Option (D α)} {b : Option (D β)}
    (ha : massValue a = some 1) (hb : massValue b = some 1) :
    massValue (orderedPair a b) = some 1 :=
  unit_bind ha fun _ => unit_bind hb fun _ => rfl

theorem ordered_pair_left {a : Option (D α)} {b : Option (D β)} {f : α → ℝ} {z : ℝ}
    (ha : RawIntegral a f z) (hb : massValue b = some 1) :
    RawIntegral (orderedPair a b) (fun r => f r.1) z :=
  moment_bind f ha fun x => moment_bind (fun _ => f x) (moment_unit hb _) fun _ => rfl

theorem ordered_pair_right {a : Option (D α)} {b : Option (D β)} {f : β → ℝ} {z : ℝ}
    (ha : massValue a = some 1) (hb : RawIntegral b f z) :
    RawIntegral (orderedPair a b) (fun r => f r.2) z :=
  moment_bind (fun _ => z) (moment_unit ha z) fun _ => moment_bind f hb fun _ => rfl

theorem ordered_pair_bind {a : Option (D α)} {b : Option (D β)} (k : α × β → Option (D γ)) :
    bindValue (orderedPair a b) (some k) =
      bindValue a (some fun x => bindValue b (some fun y => k (x,y))) := by
  rw [orderedPair, bindValue_assoc]
  apply congrArg (bindValue a)
  apply congrArg some
  funext x
  rw [bindValue_assoc]
  rfl

def cellPrefix (n : ℕ) (seed : ℕ → Option α) (xs : List α) : PointRow α :=
  (n, Fin.cases (motive := fun _ : Fin 1 => ℕ → Option α) (cellLookup n seed xs) Fin.elim0)

theorem cellPrefix_done (n : ℕ) (seed : ℕ → Option α) (xs : List β) (f : β → α)
    (h : xs.length = n) : cellPrefix n seed (xs.map f) = cellRow (xs.map f) := by
  have e : (xs.map f).length = n := by simpa using h
  rw [cellPrefix, cell_lookup_done _ _ _ e, cellRow, e]

variable (n : ℕ) (d : ℕ → Option (D α)) (v : List α → γ)

/-- The output can be any packing of the joint sample history. -/
def cellImage : Option (D γ) := independent n (fun i => (d i).getD .invalid) v

theorem cell_image_bind (σ : List α → S)
    {F : BinaryWalk.Body S β} {k : γ → Option (D β)}
    (finish : ∀ g (xs : List α), xs.length = n →
      (F g).bind (· (σ xs)) = k (v xs))
    (step : ∀ g (xs : List α), xs.length < n →
      (F g).bind (· (σ xs)) = bindValue (d xs.length)
        (some fun x => g (σ (xs ++ [x])))) :
    ((Atomic.functionValue (some F)).bind (· (σ []))) =
      bindValue (cellImage n d v) (some k) := by
  refine prefix_bind n (fun i => (d i).getD .invalid) σ v finish ?_
  intro g xs h
  rw [step g xs h]
  dsimp only
  cases d xs.length <;> rfl

theorem cell_image_erase :
    bindValue (tagSuccess (cellImage n d v)) (some some) = cellImage n d v := by
  unfold tagSuccess cellImage
  rw [independent_bind _ _ v (fun xs => .dirac (v xs)) _ (by intros; rfl)]
  exact independent_bind _ _ _ v _ (by intros; rfl)

private theorem present_factor {m : Option (D α)} (h : massValue m = some 1) :
    some (m.getD .invalid) = m := by
  cases m with
  | none => contradiction
  | some _ => rfl

theorem cell_image_mass (unit : ∀ j < n, massValue (d j) = some 1) :
    massValue (cellImage n d v) = some 1 := by
  refine independent_mass n (fun i => (d i).getD .invalid) v ?_
  intro j h
  rw [present_factor (unit j h)]
  exact unit j h

theorem cell_image_moment (unit : ∀ j < n, massValue (d j) = some 1)
    (i : Fin n) {score : γ → ℝ} {f : α → ℝ} {value : ℝ}
    (one : RawIntegral (d i) f value)
    (eval : ∀ xs x, xs.length = n → xs[i.val]? = some x → score (v xs) = f x) :
    RawIntegral (cellImage n d v) score value := by
  refine independent_coordinate n (fun j => (d j).getD .invalid) v i score f value ?_ eval ?_
  · intro j h
    rw [present_factor (unit j h)]
    exact unit j h
  · rw [present_factor (unit i i.isLt)]
    exact one

theorem mapped_lookup (f : α → β) (g : β → ℝ) {i : ℕ} {xs : List α} {x : α}
    (h : xs[i]? = some x) : pointAt g i (cellRow (xs.map f)) = g (f x) := by
  change (((xs.map f)[i]?).map g).getD 0 = _
  rw [List.getElem?_map, h]
  rfl

#qsym_check_axioms ordered_pair_mass
#qsym_check_axioms ordered_pair_left
#qsym_check_axioms ordered_pair_right
#qsym_check_axioms ordered_pair_bind
#qsym_check_axioms cellPrefix_done
#qsym_check_axioms cell_image_bind
#qsym_check_axioms cell_image_erase
#qsym_check_axioms cell_image_mass
#qsym_check_axioms cell_image_moment
#qsym_check_axioms mapped_lookup

theorem unfold_two {α β : Type} (a b : α) (p q : ℝ) (k : α → Option (D β)) :
    bindValue (some (two p q a b)) (some k) =
      addValue (scaleValue (some p) (k a)) (scaleValue (some q) (k b)) := rfl

theorem interval_mask (P Q : Prop) [Decidable P] [Decidable Q] (x : ℝ) :
    Value.mask (some (decide P && decide Q)) (some x) =
      some (if P ∧ Q then x else 0) := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [Value.mask, hp, hq]

theorem cell_cons {n : ℕ} {x y : α} {xs ys : Fin n → α} (h : x = y) (hs : xs = ys) :
    Fin.cases (motive := fun _ => α) x xs = Fin.cases (motive := fun _ => α) y ys := by
  rw [h, hs]

theorem cell_scale {r s : ℝ} {a b : Option (D α)} (h : r = s) (hd : a = b) :
    scaleValue (some r) a = scaleValue (some s) b := by
  rw [h, hd]

#qsym_check_axioms unfold_two
#qsym_check_axioms interval_mask
#qsym_check_axioms cell_cons
#qsym_check_axioms cell_scale

macro "qsym_multi_cell " n:term:max state:term:max : tactic => `(tactic| (
  unfold tagSuccess
  qsym_indexed_expression
  try simp (disch := positivity) only [addLength, mulLength, powLength, divLength]
  try simp only [initial, Tensor.pairValue, Tensor.nilValue, consSome, Option.map_some, Option.some_bind,
    cell_start, cell_start_le, cell_start_eq, Nat.reduceAdd]
  -- Avoid evaluating closed, potentially enormous, registers at the exit.
  generalize ($n : ℕ) = bound
  as_aux_lemma =>
    refine cell_image_bind bound _ _ ($state bound) ?_ ?_
    · intro g xs h
      simp only [mapSome, cellPrefix_done _ _ _ _ h, h, Tensor.getValue, Tensor.pairValue,
        Option.bind_eq_bind, Option.some_bind, Option.map_some, consSome,
        Functions.ltZ, Functions.castNZ, Function1.apply, Function2.apply,
        Binding.conditionalValue, lt_self_iff_false, decide_false, diracValue, if_true,
        if_false, decide_true, Fin.cases_zero]
      rfl
    · intro g xs h
      have hi := (Nat.cast_lt (α := ℤ)).mpr h
      norm_num [cellPrefix, cellEnv, Binding.guardValue, consSome, Tensor.getValue,
        Tensor.nilValue, Tensor.pairValue, Function1.apply, Function2.apply,
        Functions.floorN, Functions.castNZ, Functions.castZQ, Functions.castQR,
        Functions.addZ, Functions.mulZ, Functions.ltN, Functions.leN, Functions.addN,
        Functions.mulN, Functions.powNN, Functions.invQ, Functions.leQ,
        Binding.conditionalValue, Value.not, Functions.nonzeroZ,
        Functions.ltZ, h, hi, add_neg_eq_zero, Value.add.eq_1, Value.mul.eq_1]
      try simp (disch := positivity) only [if_neg, ne_of_gt, Option.some_bind]
      simp [ordered_pair_bind, two_bind, diracValue, massValue, integrate, BinaryWalk.point_bind,
        bind_addValue, bind_scaleValue, Value.nonzero, Value.add.eq_1, Value.mul.eq_1,
        ← Register.step, sq, ← mul_two, mul_assoc, add_mul, add_assoc]
      try simp (disch := first | qsym_power_bounds | (apply inv_le_one_of_one_le₀; first | apply le_add_of_nonneg_right; positivity | gcongr; norm_num)) only [if_pos]
      try rw [if_pos]
          case hc => qsym_index_bounds
      try simp [bind_addValue, bind_scaleValue, BinaryWalk.point_bind, Value.nonzero, integrate]
      try simp [two_bind, BinaryWalk.point_bind, Value.add.eq_1, Value.mul.eq_1, sub_eq_add_neg, integrate, unfold_two]
      try simp [pow_mul, sq, pow_succ, mul_inv, mul_add, add_assoc, integrate, two_bind, BinaryWalk.point_bind]
      try simp [bindValue_assoc, bind_addValue, bind_scaleValue, bind_guard, bind_choice,
        BinaryWalk.point_bind, bind_zeroValue, Value.nonzero, integrate, Binding.conditionalValue]
      -- Peel the ordered binds and weighted choices one by one. The remaining
      -- continuation has only register updates and writes at the current index.
      repeat' first
      | apply congr (congrArg addValue ?_)
      | apply congrArg (scaleValue _)
      | refine cell_scale (by ring) ?_
      | (apply congrArg (bindValue _); apply congrArg some; funext)
      | (apply congrArg (Option.bind _); funext)
      | apply congrArg (ite _ _)
      | (refine uniform_exit _ _ ?_ ?_
         · intro z
           norm_num [Value.le, Value.inv, Uniform.pdf, Set.indicator, stagedAnd]
           try ring_nf
           try simp (disch := positivity) only [if_neg, ne_of_gt]
           try simp only [if_false, interval_mask]
           try simp only [Bool.cond_eq_ite, Bool.and_eq_true, decide_eq_true_eq]
           try split <;> norm_num
         intro)
      all_goals
         try simp only [point_cons, point_empty]
         repeat' first
         | rfl
         | (refine cell_update _ _ _ (by simpa using h) _ ?_ ?_
            · simp [Binding.conditionalValue, Value.mask, Value.and, cell_or_false, Value.or.eq_2,
                Value.add, point_cons, point_empty]
            · intro j hj hne
              simp [List.length_map] at hne
              simp [hne, Binding.conditionalValue, Value.mask, Value.and, cell_or_false, Value.or.eq_2,
                Value.add_zero_left, Value.add_zero_right])
         | refine cell_cons ?_ ?_
         | apply congrArg
         | apply congrFun
         | apply congr (congrArg Prod.mk ?_)

))

end QSym.Distribution.IndependentProduct
