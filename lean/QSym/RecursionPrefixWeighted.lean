import QSym.RecursionPrefix

/-! Sums below the argument that weigh the values they read, as
`∑_{k<n} (a·f(k) + d(k))` with a weight `a` that does not read the index, also
with the values read in the reverse order, `∑_{k<n} (a·f(k) + c·f(n-1-k) + d(k))`:
where the range is not empty, they are the weights times the sum of the values
below the argument plus the sum of the rest, and zero where it is empty. A
recursion whose rows read its values only through such a sum is read through
the plain sum, as the rows at that sum weighed so. -/

namespace QSym.Summation

private theorem mask_succ (m : ℕ) :
    Functions.nonzeroZ.apply (Functions.castNZ.apply (some (m + 1))) = some true := by
  simp only [Function1.apply, Functions.nonzeroZ, Functions.castNZ]
  simp
  omega

private theorem mask_zero :
    Functions.nonzeroZ.apply (Functions.castNZ.apply (some 0)) = some false := by
  simp [Function1.apply, Functions.nonzeroZ, Functions.castNZ]

private theorem finite_some (s : Finset ℕ) (g : ℕ → Option ℝ) (v : ℕ → ℝ) (h : ∀ i ∈ s, g i = some (v i)) :
    finite s g = some (∑ i ∈ s, v i) := by
  classical
  have hall : ∀ i ∈ s, (g i).isSome := fun i hi => by rw [h i hi]; rfl
  simp only [finite, if_pos hall]
  exact congrArg some (Finset.sum_congr rfl (fun i hi => by rw [h i hi]; rfl))

private theorem finite_none (s : Finset ℕ) (g : ℕ → Option ℝ) (i : ℕ) (hi : i ∈ s) (h : g i = none) :
    finite s g = none := by
  classical
  have hn : ¬ ∀ j ∈ s, (g j).isSome := fun hall => by
    have := hall i hi; rw [h] at this; exact absurd this (by simp)
  simp only [finite, if_neg hn]

private theorem finite_defined (s : Finset ℕ) (g : ℕ → Option ℝ) (h : ∀ i ∈ s, (g i).isSome) :
    finite s g = some (∑ i ∈ s, (g i).getD 0) := by
  classical
  simp only [finite, if_pos h]

private theorem undefined_at (s : Finset ℕ) (g : ℕ → Option ℝ) (h : ¬ ∀ i ∈ s, (g i).isSome) :
    ∃ i ∈ s, g i = none := by
  classical
  push_neg at h
  obtain ⟨i, hi, hg⟩ := h
  exact ⟨i, hi, by cases hgi : g i <;> simp_all⟩

private theorem value_of_isSome {o : Option ℝ} (h : o.isSome) : o = some (o.getD 0) := by
  cases o <;> simp_all

/-- A finite sum of a weighed value and the rest, the weight not reading the
index. -/
theorem finite_weighted (n : ℕ) (a : Option ℝ) (f d : ℕ → Option ℝ) :
    finite (Finset.range n) (fun k => Value.add (Value.mul a (f k)) (d k)) =
      Value.mask (Functions.nonzeroZ.apply (Functions.castNZ.apply (some n)))
        (Value.add (Value.mul a (finite (Finset.range n) f)) (finite (Finset.range n) d)) := by
  classical
  cases n with
  | zero => rw [mask_zero]; simp [finite, Value.mask]
  | succ m =>
    rw [mask_succ]
    show _ = Value.add (Value.mul a (finite (Finset.range (m + 1)) f)) (finite (Finset.range (m + 1)) d)
    have h0 : (0 : ℕ) ∈ Finset.range (m + 1) := by simp
    cases a with
    | none =>
      rw [finite_none _ _ 0 h0 rfl]; rfl
    | some a =>
      by_cases hf : ∀ i ∈ Finset.range (m + 1), (f i).isSome
      · by_cases hd : ∀ i ∈ Finset.range (m + 1), (d i).isSome
        · rw [finite_defined _ f hf, finite_defined _ d hd,
            finite_some _ _ (fun i => a * (f i).getD 0 + (d i).getD 0) (fun i hi => by
              rw [value_of_isSome (hf i hi), value_of_isSome (hd i hi)]; rfl)]
          show some _ = some (a * _ + _)
          rw [Finset.sum_add_distrib, Finset.mul_sum]
        · obtain ⟨i, hi, hdi⟩ := undefined_at _ d hd
          rw [finite_none _ _ i hi (by show Value.add _ (d i) = none; rw [hdi]; cases Value.mul (some a) (f i) <;> rfl),
            finite_none _ d i hi hdi]
          cases Value.mul (some a) (finite (Finset.range (m + 1)) f) <;> rfl
      · obtain ⟨i, hi, hfi⟩ := undefined_at _ f hf
        rw [finite_none _ _ i hi (by show Value.add (Value.mul (some a) (f i)) _ = none; rw [hfi]; rfl),
          finite_none _ f i hi hfi]
        rfl

/-- A finite sum of a weighed value, the value in the reverse order weighed,
and the rest, the weights not reading the index. -/
theorem finite_weighted_reflected (n : ℕ) (a c : Option ℝ) (f d : ℕ → Option ℝ) (r : ℕ → Option ℕ)
    (hr : ∀ k, k < n → r k = some (n - 1 - k)) :
    finite (Finset.range n) (fun k => Value.add (Value.add (Value.mul a (f k)) (Value.mul c ((r k).bind f))) (d k)) =
      Value.mask (Functions.nonzeroZ.apply (Functions.castNZ.apply (some n)))
        (Value.add (Value.mul (Value.add a c) (finite (Finset.range n) f)) (finite (Finset.range n) d)) := by
  classical
  have hrb : ∀ i ∈ Finset.range n, (r i).bind f = f (n - 1 - i) := by
    intro i hi; rw [hr i (Finset.mem_range.mp hi)]; rfl
  cases n with
  | zero => rw [mask_zero]; simp [finite, Value.mask]
  | succ m =>
    rw [mask_succ]
    show _ = Value.add (Value.mul (Value.add a c) (finite (Finset.range (m + 1)) f)) (finite (Finset.range (m + 1)) d)
    have h0 : (0 : ℕ) ∈ Finset.range (m + 1) := by simp
    have hmem : ∀ i ∈ Finset.range (m + 1), m + 1 - 1 - i ∈ Finset.range (m + 1) := by
      intro i hi; have := Finset.mem_range.mp hi; exact Finset.mem_range.mpr (by omega)
    cases a with
    | none => rw [finite_none _ _ 0 h0 rfl]; rfl
    | some a =>
      cases c with
      | none =>
        rw [finite_none _ _ 0 h0 (by show Value.add (Value.add (Value.mul (some a) (f 0)) none) _ = none; cases Value.mul (some a) (f 0) <;> rfl)]
        rfl
      | some c =>
        by_cases hf : ∀ i ∈ Finset.range (m + 1), (f i).isSome
        · by_cases hd : ∀ i ∈ Finset.range (m + 1), (d i).isSome
          · rw [finite_defined _ f hf, finite_defined _ d hd,
              finite_some _ _ (fun i => a * (f i).getD 0 + c * (f (m + 1 - 1 - i)).getD 0 + (d i).getD 0) (fun i hi => by
                rw [hrb i hi, value_of_isSome (hf i hi), value_of_isSome (hf _ (hmem i hi)), value_of_isSome (hd i hi)]; rfl)]
            show some _ = some ((a + c) * _ + _)
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
              Finset.sum_range_reflect (fun i => (f i).getD 0) (m + 1)]
            ring_nf
          · obtain ⟨i, hi, hdi⟩ := undefined_at _ d hd
            rw [finite_none _ _ i hi (by show Value.add _ (d i) = none; rw [hdi]; cases Value.add (Value.mul (some a) (f i)) (Value.mul (some c) ((r i).bind f)) <;> rfl),
              finite_none _ d i hi hdi]
            cases Value.mul (Value.add (some a) (some c)) (finite (Finset.range (m + 1)) f) <;> rfl
        · obtain ⟨i, hi, hfi⟩ := undefined_at _ f hf
          rw [finite_none _ _ i hi (by show Value.add (Value.add (Value.mul (some a) (f i)) _) _ = none; rw [hfi]; rfl),
            finite_none _ f i hi hfi]
          rfl

private theorem add_zero_value (x : Option ℝ) : Value.add x (some 0) = x := by
  cases x <;> simp [Value.add]

private theorem finite_zero (n : ℕ) : finite (Finset.range n) (fun _ => (some 0 : Option ℝ)) = some 0 := by
  rw [finite_some _ _ (fun _ => 0) (fun _ _ => rfl)]; simp

/-- A finite sum of a weighed value, the weight not reading the index. -/
theorem finite_scaled (n : ℕ) (a : Option ℝ) (f : ℕ → Option ℝ) :
    finite (Finset.range n) (fun k => Value.mul a (f k)) =
      Value.mask (Functions.nonzeroZ.apply (Functions.castNZ.apply (some n))) (Value.mul a (finite (Finset.range n) f)) := by
  have h := finite_weighted n a f (fun _ => some 0)
  simp only [add_zero_value, finite_zero] at h
  exact h

/-- The same with the value in the reverse order weighed too. -/
theorem finite_scaled_reflected (n : ℕ) (a c : Option ℝ) (f : ℕ → Option ℝ) (r : ℕ → Option ℕ)
    (hr : ∀ k, k < n → r k = some (n - 1 - k)) :
    finite (Finset.range n) (fun k => Value.add (Value.mul a (f k)) (Value.mul c ((r k).bind f))) =
      Value.mask (Functions.nonzeroZ.apply (Functions.castNZ.apply (some n))) (Value.mul (Value.add a c) (finite (Finset.range n) f)) := by
  have h := finite_weighted_reflected n a c f (fun _ => some 0) r hr
  simp only [add_zero_value, finite_zero] at h
  exact h

/-- A finite sum of the value in the reverse order weighed and the rest, the
weight not reading the index: the values in the reverse order are the values
below the bound as well. -/
theorem finite_reversed (n : ℕ) (c : Option ℝ) (f d : ℕ → Option ℝ) (r : ℕ → Option ℕ)
    (hr : ∀ k, k < n → r k = some (n - 1 - k)) :
    finite (Finset.range n) (fun k => Value.add (Value.mul c ((r k).bind f)) (d k)) =
      Value.mask (Functions.nonzeroZ.apply (Functions.castNZ.apply (some n)))
        (Value.add (Value.mul c (finite (Finset.range n) f)) (finite (Finset.range n) d)) := by
  classical
  have hrb : ∀ i ∈ Finset.range n, (r i).bind f = f (n - 1 - i) := by
    intro i hi; rw [hr i (Finset.mem_range.mp hi)]; rfl
  cases n with
  | zero => rw [mask_zero]; simp [finite, Value.mask]
  | succ m =>
    rw [mask_succ]
    show _ = Value.add (Value.mul c (finite (Finset.range (m + 1)) f)) (finite (Finset.range (m + 1)) d)
    have h0 : (0 : ℕ) ∈ Finset.range (m + 1) := by simp
    have hmem : ∀ i ∈ Finset.range (m + 1), m + 1 - 1 - i ∈ Finset.range (m + 1) := by
      intro i hi; have := Finset.mem_range.mp hi; exact Finset.mem_range.mpr (by omega)
    cases c with
    | none => rw [finite_none _ _ 0 h0 rfl]; rfl
    | some c =>
      by_cases hf : ∀ i ∈ Finset.range (m + 1), (f i).isSome
      · by_cases hd : ∀ i ∈ Finset.range (m + 1), (d i).isSome
        · rw [finite_defined _ f hf, finite_defined _ d hd,
            finite_some _ _ (fun i => c * (f (m + 1 - 1 - i)).getD 0 + (d i).getD 0) (fun i hi => by
              rw [hrb i hi, value_of_isSome (hf _ (hmem i hi)), value_of_isSome (hd i hi)]; rfl)]
          show some _ = some (c * _ + _)
          rw [Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_range_reflect (fun i => (f i).getD 0) (m + 1)]
        · obtain ⟨i, hi, hdi⟩ := undefined_at _ d hd
          rw [finite_none _ _ i hi (by show Value.add _ (d i) = none; rw [hdi]; cases Value.mul (some c) ((r i).bind f) <;> rfl),
            finite_none _ d i hi hdi]
          cases Value.mul (some c) (finite (Finset.range (m + 1)) f) <;> rfl
      · obtain ⟨i, hi, hfi⟩ := undefined_at _ f hf
        have hj : m + 1 - 1 - i ∈ Finset.range (m + 1) := hmem i hi
        have hback : m + 1 - 1 - (m + 1 - 1 - i) = i := by have := Finset.mem_range.mp hi; omega
        rw [finite_none _ _ (m + 1 - 1 - i) hj (by
            show Value.add (Value.mul (some c) ((r (m + 1 - 1 - i)).bind f)) (d (m + 1 - 1 - i)) = none
            rw [hrb _ hj, hback, hfi]; rfl),
          finite_none _ f i hi hfi]
        rfl

/-- The same without a rest. -/
theorem finite_scaled_reversed (n : ℕ) (c : Option ℝ) (f : ℕ → Option ℝ) (r : ℕ → Option ℕ)
    (hr : ∀ k, k < n → r k = some (n - 1 - k)) :
    finite (Finset.range n) (fun k => Value.mul c ((r k).bind f)) =
      Value.mask (Functions.nonzeroZ.apply (Functions.castNZ.apply (some n))) (Value.mul c (finite (Finset.range n) f)) := by
  have h := finite_reversed n c f (fun _ => some 0) r hr
  simp only [add_zero_value, finite_zero] at h
  exact h

end QSym.Summation

namespace QSym.Binding

variable {Γ : List Ty} {b : Ty}

/-- The reverse of an index below a bound, as the parser writes it. -/
theorem reflect_index (n k : ℕ) (hk : k < n) :
    Functions.subN.apply (Functions.subN.apply (some n) (some 1)) (some k) = some (n - 1 - k) := by
  have h1 : Functions.subN.apply (some n) (some 1) = some (n - 1) := by
    simp [Function2.apply, Functions.subN]; omega
  rw [h1]
  simp [Function2.apply, Functions.subN]; omega

/-- The weight, which reads the argument and the context, inside a summand,
whose index is at 0, the argument at 1 and the recursion at 2. -/
def weightAtSummand : Renaming (.scalar .natural :: Γ) (.scalar .natural :: .scalar .natural :: .arrow (.scalar .natural) b :: Γ)
  | _, .here => .there .here
  | _, .there v => .there (.there (.there v))

/-- The rest of a summand, which reads the index, the argument and the
context, inside a summand that reads the recursion too. -/
def forcingAtSummand : Renaming (.scalar .natural :: .scalar .natural :: Γ) (.scalar .natural :: .scalar .natural :: .arrow (.scalar .natural) b :: Γ) :=
  Renaming.lift (Renaming.lift (fun v => Var.there v))

/-- The weight in the rows at the sum, the sum at 0 and the argument at 1. -/
def weightAtSum : Renaming (.scalar .natural :: Γ) (b :: .scalar .natural :: Γ)
  | _, .here => .there .here
  | _, .there v => .there (.there v)

/-- The rest of a summand inside the sum of the rest in the rows at the sum:
the index at 0, the sum at 1 and the argument at 2. -/
def forcingAtSum : Renaming (.scalar .natural :: .scalar .natural :: Γ) (.scalar .natural :: b :: .scalar .natural :: Γ) :=
  Renaming.lift weightAtSum

theorem weight_summand (A : Expr (.scalar .natural :: Γ) (.scalar .real)) (ξ : QSym.Env) (ρ : Env Γ)
    (f : ℕ → Option b.denote) (n k : ℕ) :
    (A.rename (weightAtSummand (b := b))).eval ξ (Env.cons (some k) (Env.cons (some n) (Env.cons (some f) ρ))) =
      A.eval ξ (Env.cons (some n) ρ) := by
  rw [Expr.eval_rename]
  congr 1
  funext a v
  cases v <;> rfl

theorem forcing_summand (d : Expr (.scalar .natural :: .scalar .natural :: Γ) (.scalar .real)) (ξ : QSym.Env) (ρ : Env Γ)
    (f : ℕ → Option b.denote) (n k : ℕ) :
    (d.rename (forcingAtSummand (b := b))).eval ξ (Env.cons (some k) (Env.cons (some n) (Env.cons (some f) ρ))) =
      d.eval ξ (Env.cons (some k) (Env.cons (some n) ρ)) := by
  rw [Expr.eval_rename]
  congr 1
  funext a v
  cases v with
  | here => rfl
  | there v =>
    cases v with
    | here => rfl
    | there w => rfl

theorem weight_sum (A : Expr (.scalar .natural :: Γ) (.scalar .real)) (ξ : QSym.Env) (ρ : Env Γ)
    (s : Option b.denote) (n : ℕ) :
    (A.rename (weightAtSum (b := b))).eval ξ (Env.cons s (Env.cons (some n) ρ)) = A.eval ξ (Env.cons (some n) ρ) := by
  rw [Expr.eval_rename]
  congr 1
  funext a v
  cases v <;> rfl

theorem forcing_sum (d : Expr (.scalar .natural :: .scalar .natural :: Γ) (.scalar .real)) (ξ : QSym.Env) (ρ : Env Γ)
    (s : Option b.denote) (n k : ℕ) :
    (d.rename (forcingAtSum (b := b))).eval ξ (Env.cons (some k) (Env.cons s (Env.cons (some n) ρ))) =
      d.eval ξ (Env.cons (some k) (Env.cons (some n) ρ)) := by
  rw [Expr.eval_rename]
  congr 1
  funext a v
  cases v with
  | here => rfl
  | there v =>
    cases v with
    | here => rfl
    | there w => rfl

theorem not_not_value (p : Option Bool) : Value.not (Value.not p) = p := by
  cases p with
  | none => rfl
  | some b => cases b <;> rfl

/-- The test that the argument, at 1, is zero, as the solvers write it. -/
noncomputable abbrev zeroArgument : Expr (b :: .scalar .natural :: Γ) (.scalar .bool) :=
  .unary (b := .scalar .bool) Value.not (.unary (b := .scalar .bool) Functions.nonzeroZ.apply
    (.unary (b := .scalar .integer) Functions.castNZ.apply (.var (.there .here))))

/-- Rows that are zero where the argument is and `inner` elsewhere, as a
conditional on the argument is written: the masks of its two branches. -/
noncomputable abbrev branchRows (z : QSym.Expr .real) (inner : Expr (b :: .scalar .natural :: Γ) (.scalar .real)) :
    Expr (b :: .scalar .natural :: Γ) (.scalar .real) :=
  .binary Value.add (.binary Value.mask zeroArgument (.scalar z))
    (.binary Value.mask (.unary (b := .scalar .bool) Value.not zeroArgument) inner)

theorem branch_mask (p : Option Bool) (x : Option ℝ) :
    Value.add (Value.mask (Value.not p) (some 0)) (Value.mask (Value.not (Value.not p)) x) = Value.mask p x := by
  cases p with
  | none => rfl
  | some b =>
    cases b with
    | false => simp [Value.not, Value.mask, Value.add]
    | true => cases x <;> simp [Value.not, Value.mask, Value.add]

theorem branch_rows (z : QSym.Expr .real) (inner : Expr (b :: .scalar .natural :: Γ) (.scalar .real))
    (ξ : QSym.Env) (hz : z.eval ξ = some 0) (ρ : Env Γ) (s : Option b.denote) (n : ℕ) :
    (branchRows z inner).eval ξ (Env.cons s (Env.cons (some n) ρ)) =
      Value.mask (Functions.nonzeroZ.apply (Functions.castNZ.apply (some n))) (inner.eval ξ (Env.cons s (Env.cons (some n) ρ))) := by
  show Value.add (Value.mask _ (z.eval ξ)) _ = _
  rw [hz]
  exact branch_mask _ _

/-- The sum of the rest below the argument, in the rows at the sum. -/
noncomputable abbrev restSum (d : Expr (.scalar .natural :: .scalar .natural :: Γ) (.scalar .real)) :
    Expr (.scalar .real :: .scalar .natural :: Γ) (.scalar .real) :=
  .unary (Summation.value norm) (.lam (.binary Value.mask
    (.binary (c := .scalar .bool) Functions.ltN.apply (.var .here) (.var (.there (.there .here)))) (d.rename (forcingAtSum (b := .scalar .real)))))

theorem rest_sum (d : Expr (.scalar .natural :: .scalar .natural :: Γ) (.scalar .real)) (ξ : QSym.Env) (ρ : Env Γ)
    (s : Option ℝ) (n : ℕ) :
    (restSum d).eval ξ (Env.cons s (Env.cons (some n) ρ)) =
      Summation.finite (Finset.range n) (fun k => d.eval ξ (Env.cons (some k) (Env.cons (some n) ρ))) := by
  show Summation.value norm (some fun k => Value.mask (Functions.ltN.apply (some k) (some n))
    ((d.rename (forcingAtSum (b := .scalar .real))).eval ξ (Env.cons (some k) (Env.cons s (Env.cons (some n) ρ))))) = _
  rw [Summation.range_convert norm norm_zero _ (some n)]
  show Summation.finite (Finset.range n) _ = _
  congr 1
  funext k
  exact forcing_sum (b := .scalar .real) d ξ ρ s n k

/-- The sum below the argument as written, a mask of the index below the
argument at each index. -/
noncomputable abbrev belowSum (B : Expr (.scalar .natural :: .scalar .natural :: .arrow (.scalar .natural) (.scalar .real) :: Γ) (.scalar .real)) :
    Expr (.scalar .natural :: .arrow (.scalar .natural) (.scalar .real) :: Γ) (.scalar .real) :=
  .unary (Summation.value norm) (.lam (.binary Value.mask
    (.binary (c := .scalar .bool) Functions.ltN.apply (.var .here) (.var (.there .here))) B))

theorem below_sum (B : Expr (.scalar .natural :: .scalar .natural :: .arrow (.scalar .natural) (.scalar .real) :: Γ) (.scalar .real))
    (ξ : QSym.Env) (ρ : Env Γ) (f : (Ty.arrow (.scalar .natural) (.scalar .real)).denote) (n : ℕ) :
    (belowSum B).eval ξ (Env.cons (some n) (Env.cons (some f) ρ)) =
      Summation.finite (Finset.range n) (fun k => B.eval ξ (Env.cons (some k) (Env.cons (some n) (Env.cons (some f) ρ)))) := by
  show Summation.value norm (some fun k => Value.mask (Functions.ltN.apply (some k) (some n))
    (B.eval ξ (Env.cons (some k) (Env.cons (some n) (Env.cons (some f) ρ))))) = _
  rw [Summation.range_convert norm norm_zero _ (some n)]
  rfl

/-- The call at the index, and at the reverse index, in a summand. -/
noncomputable abbrev callAt : Expr (.scalar .natural :: .scalar .natural :: .arrow (.scalar .natural) (.scalar .real) :: Γ) (.scalar .real) :=
  .app (.var (.there (.there .here))) (.var .here)

noncomputable abbrev callReversed (one : QSym.Expr .natural) :
    Expr (.scalar .natural :: .scalar .natural :: .arrow (.scalar .natural) (.scalar .real) :: Γ) (.scalar .real) :=
  .app (.var (.there (.there .here)))
    (.binary (c := .scalar .natural) Functions.subN.apply (.binary (c := .scalar .natural) Functions.subN.apply (.var (.there .here)) (.scalar one)) (.var .here))

theorem call_reversed (one : QSym.Expr .natural) (ξ : QSym.Env) (hone : one.eval ξ = some 1) (ρ : Env Γ)
    (f : (Ty.arrow (.scalar .natural) (.scalar .real)).denote) (n k : ℕ) :
    (callReversed (Γ := Γ) one).eval ξ (Env.cons (some k) (Env.cons (some n) (Env.cons (some f) ρ))) =
      (Functions.subN.apply (Functions.subN.apply (some n) (some 1)) (some k)).bind f := by
  show (Functions.subN.apply (Functions.subN.apply (some n) (one.eval ξ)) (some k)).bind f = _
  rw [hone]

/-- A sum below the argument of a weighed call plus a rest, the weight `A` not
reading the index, as the rows at the plain sum: where the range is not empty,
the weight times the sum plus the sum of the rest. -/
theorem weighted_sum (B : Expr (.scalar .natural :: .scalar .natural :: .arrow (.scalar .natural) (.scalar .real) :: Γ) (.scalar .real))
    (A : Expr (.scalar .natural :: Γ) (.scalar .real))
    (d : Expr (.scalar .natural :: .scalar .natural :: Γ) (.scalar .real)) (ξ : QSym.Env) (ρ : Env Γ)
    (z : QSym.Expr .real) (hz : z.eval ξ = some 0)
    (hB : ∀ f n k, B.eval ξ (Env.cons (some k) (Env.cons (some n) (Env.cons (some f) ρ))) =
      (Expr.binary Value.add (.binary Value.mul (A.rename (weightAtSummand (b := .scalar .real))) callAt)
        (d.rename (forcingAtSummand (b := .scalar .real)))).eval ξ (Env.cons (some k) (Env.cons (some n) (Env.cons (some f) ρ))))
    (f : (Ty.arrow (.scalar .natural) (.scalar .real)).denote) (n : ℕ) :
    (belowSum B).eval ξ (Env.cons (some n) (Env.cons (some f) ρ)) =
      (branchRows z (.binary Value.add (.binary Value.mul (A.rename (weightAtSum (b := .scalar .real))) (.var .here)) (restSum d))).eval ξ
        (Env.cons (Summation.rangeValue (some f) (some n)) (Env.cons (some n) ρ)) := by
  rw [below_sum]
  have h : (fun k => B.eval ξ (Env.cons (some k) (Env.cons (some n) (Env.cons (some f) ρ)))) =
      fun k => Value.add (Value.mul (A.eval ξ (Env.cons (some n) ρ)) (f k)) (d.eval ξ (Env.cons (some k) (Env.cons (some n) ρ))) := by
    funext k
    refine (hB f n k).trans ?_
    exact congrArg₂ Value.add (congrArg₂ Value.mul (weight_summand (b := .scalar .real) A ξ ρ f n k) rfl)
      (forcing_summand (b := .scalar .real) d ξ ρ f n k)
  rw [h, Summation.finite_weighted, branch_rows z _ ξ hz]
  show _ = Value.mask _ (Value.add (Value.mul ((A.rename (weightAtSum (b := .scalar .real))).eval ξ _) _) ((restSum d).eval ξ _))
  rw [weight_sum, rest_sum]
  rfl

/-- The same without a rest. -/
theorem scaled_sum (B : Expr (.scalar .natural :: .scalar .natural :: .arrow (.scalar .natural) (.scalar .real) :: Γ) (.scalar .real))
    (A : Expr (.scalar .natural :: Γ) (.scalar .real)) (ξ : QSym.Env) (ρ : Env Γ)
    (z : QSym.Expr .real) (hz : z.eval ξ = some 0)
    (hB : ∀ f n k, B.eval ξ (Env.cons (some k) (Env.cons (some n) (Env.cons (some f) ρ))) =
      (Expr.binary Value.mul (A.rename (weightAtSummand (b := .scalar .real))) callAt).eval ξ (Env.cons (some k) (Env.cons (some n) (Env.cons (some f) ρ))))
    (f : (Ty.arrow (.scalar .natural) (.scalar .real)).denote) (n : ℕ) :
    (belowSum B).eval ξ (Env.cons (some n) (Env.cons (some f) ρ)) =
      (branchRows z (.binary Value.mul (A.rename (weightAtSum (b := .scalar .real))) (.var .here))).eval ξ
        (Env.cons (Summation.rangeValue (some f) (some n)) (Env.cons (some n) ρ)) := by
  rw [below_sum]
  have h : (fun k => B.eval ξ (Env.cons (some k) (Env.cons (some n) (Env.cons (some f) ρ)))) =
      fun k => Value.mul (A.eval ξ (Env.cons (some n) ρ)) (f k) := by
    funext k
    refine (hB f n k).trans ?_
    exact congrArg₂ Value.mul (weight_summand (b := .scalar .real) A ξ ρ f n k) rfl
  rw [h, Summation.finite_scaled, branch_rows z _ ξ hz]
  show _ = Value.mask _ (Value.mul ((A.rename (weightAtSum (b := .scalar .real))).eval ξ _) _)
  rw [weight_sum]
  rfl

/-- A sum below the argument that also reads the values in the reverse order,
`f(n-1-k)`, at another weight `C`, plus a rest. -/
theorem reflected_sum (B : Expr (.scalar .natural :: .scalar .natural :: .arrow (.scalar .natural) (.scalar .real) :: Γ) (.scalar .real))
    (A C : Expr (.scalar .natural :: Γ) (.scalar .real))
    (d : Expr (.scalar .natural :: .scalar .natural :: Γ) (.scalar .real))
    (ξ : QSym.Env) (ρ : Env Γ) (one : QSym.Expr .natural) (hone : one.eval ξ = some 1)
    (z : QSym.Expr .real) (hz : z.eval ξ = some 0)
    (hB : ∀ f n k, B.eval ξ (Env.cons (some k) (Env.cons (some n) (Env.cons (some f) ρ))) =
      (Expr.binary Value.add (.binary Value.add
        (.binary Value.mul (A.rename (weightAtSummand (b := .scalar .real))) callAt)
        (.binary Value.mul (C.rename (weightAtSummand (b := .scalar .real))) (callReversed one)))
        (d.rename (forcingAtSummand (b := .scalar .real)))).eval ξ (Env.cons (some k) (Env.cons (some n) (Env.cons (some f) ρ))))
    (f : (Ty.arrow (.scalar .natural) (.scalar .real)).denote) (n : ℕ) :
    (belowSum B).eval ξ (Env.cons (some n) (Env.cons (some f) ρ)) =
      (branchRows z (.binary Value.add (.binary Value.mul
        (.binary Value.add (A.rename (weightAtSum (b := .scalar .real))) (C.rename (weightAtSum (b := .scalar .real)))) (.var .here)) (restSum d))).eval ξ
        (Env.cons (Summation.rangeValue (some f) (some n)) (Env.cons (some n) ρ)) := by
  rw [below_sum]
  have h : (fun k => B.eval ξ (Env.cons (some k) (Env.cons (some n) (Env.cons (some f) ρ)))) =
      fun k => Value.add (Value.add (Value.mul (A.eval ξ (Env.cons (some n) ρ)) (f k))
        (Value.mul (C.eval ξ (Env.cons (some n) ρ)) ((Functions.subN.apply (Functions.subN.apply (some n) (some 1)) (some k)).bind f)))
        (d.eval ξ (Env.cons (some k) (Env.cons (some n) ρ))) := by
    funext k
    refine (hB f n k).trans ?_
    exact congrArg₂ Value.add (congrArg₂ Value.add (congrArg₂ Value.mul (weight_summand (b := .scalar .real) A ξ ρ f n k) rfl)
      (congrArg₂ Value.mul (weight_summand (b := .scalar .real) C ξ ρ f n k) (call_reversed one ξ hone ρ f n k)))
      (forcing_summand (b := .scalar .real) d ξ ρ f n k)
  rw [h, Summation.finite_weighted_reflected n _ _ f _ _ (fun k hk => reflect_index n k hk), branch_rows z _ ξ hz]
  show _ = Value.mask _ (Value.add (Value.mul (Value.add ((A.rename (weightAtSum (b := .scalar .real))).eval ξ _)
    ((C.rename (weightAtSum (b := .scalar .real))).eval ξ _)) _) ((restSum d).eval ξ _))
  rw [weight_sum, weight_sum, rest_sum]
  rfl

/-- The same without a rest. -/
theorem reflected_scaled_sum (B : Expr (.scalar .natural :: .scalar .natural :: .arrow (.scalar .natural) (.scalar .real) :: Γ) (.scalar .real))
    (A C : Expr (.scalar .natural :: Γ) (.scalar .real))
    (ξ : QSym.Env) (ρ : Env Γ) (one : QSym.Expr .natural) (hone : one.eval ξ = some 1)
    (z : QSym.Expr .real) (hz : z.eval ξ = some 0)
    (hB : ∀ f n k, B.eval ξ (Env.cons (some k) (Env.cons (some n) (Env.cons (some f) ρ))) =
      (Expr.binary Value.add
        (.binary Value.mul (A.rename (weightAtSummand (b := .scalar .real))) callAt)
        (.binary Value.mul (C.rename (weightAtSummand (b := .scalar .real))) (callReversed one))).eval ξ (Env.cons (some k) (Env.cons (some n) (Env.cons (some f) ρ))))
    (f : (Ty.arrow (.scalar .natural) (.scalar .real)).denote) (n : ℕ) :
    (belowSum B).eval ξ (Env.cons (some n) (Env.cons (some f) ρ)) =
      (branchRows z (.binary Value.mul
        (.binary Value.add (A.rename (weightAtSum (b := .scalar .real))) (C.rename (weightAtSum (b := .scalar .real)))) (.var .here))).eval ξ
        (Env.cons (Summation.rangeValue (some f) (some n)) (Env.cons (some n) ρ)) := by
  rw [below_sum]
  have h : (fun k => B.eval ξ (Env.cons (some k) (Env.cons (some n) (Env.cons (some f) ρ)))) =
      fun k => Value.add (Value.mul (A.eval ξ (Env.cons (some n) ρ)) (f k))
        (Value.mul (C.eval ξ (Env.cons (some n) ρ)) ((Functions.subN.apply (Functions.subN.apply (some n) (some 1)) (some k)).bind f)) := by
    funext k
    refine (hB f n k).trans ?_
    exact congrArg₂ Value.add (congrArg₂ Value.mul (weight_summand (b := .scalar .real) A ξ ρ f n k) rfl)
      (congrArg₂ Value.mul (weight_summand (b := .scalar .real) C ξ ρ f n k) (call_reversed one ξ hone ρ f n k))
  rw [h, Summation.finite_scaled_reflected n _ _ f _ (fun k hk => reflect_index n k hk), branch_rows z _ ξ hz]
  show _ = Value.mask _ (Value.mul (Value.add ((A.rename (weightAtSum (b := .scalar .real))).eval ξ _)
    ((C.rename (weightAtSum (b := .scalar .real))).eval ξ _)) _)
  rw [weight_sum, weight_sum]
  rfl


/-- A sum below the argument that reads the values in the reverse order alone,
`f(n-1-k)`, at a weight `C`, plus a rest: the rows at the plain sum weighed by
`C`. -/
theorem reversed_sum (B : Expr (.scalar .natural :: .scalar .natural :: .arrow (.scalar .natural) (.scalar .real) :: Γ) (.scalar .real))
    (C : Expr (.scalar .natural :: Γ) (.scalar .real))
    (d : Expr (.scalar .natural :: .scalar .natural :: Γ) (.scalar .real))
    (ξ : QSym.Env) (ρ : Env Γ) (one : QSym.Expr .natural) (hone : one.eval ξ = some 1)
    (z : QSym.Expr .real) (hz : z.eval ξ = some 0)
    (hB : ∀ f n k, B.eval ξ (Env.cons (some k) (Env.cons (some n) (Env.cons (some f) ρ))) =
      (Expr.binary Value.add
        (.binary Value.mul (C.rename (weightAtSummand (b := .scalar .real))) (callReversed one))
        (d.rename (forcingAtSummand (b := .scalar .real)))).eval ξ (Env.cons (some k) (Env.cons (some n) (Env.cons (some f) ρ))))
    (f : (Ty.arrow (.scalar .natural) (.scalar .real)).denote) (n : ℕ) :
    (belowSum B).eval ξ (Env.cons (some n) (Env.cons (some f) ρ)) =
      (branchRows z (.binary Value.add (.binary Value.mul (C.rename (weightAtSum (b := .scalar .real))) (.var .here)) (restSum d))).eval ξ
        (Env.cons (Summation.rangeValue (some f) (some n)) (Env.cons (some n) ρ)) := by
  rw [below_sum]
  have h : (fun k => B.eval ξ (Env.cons (some k) (Env.cons (some n) (Env.cons (some f) ρ)))) =
      fun k => Value.add (Value.mul (C.eval ξ (Env.cons (some n) ρ)) ((Functions.subN.apply (Functions.subN.apply (some n) (some 1)) (some k)).bind f))
        (d.eval ξ (Env.cons (some k) (Env.cons (some n) ρ))) := by
    funext k
    refine (hB f n k).trans ?_
    exact congrArg₂ Value.add (congrArg₂ Value.mul (weight_summand (b := .scalar .real) C ξ ρ f n k) (call_reversed one ξ hone ρ f n k))
      (forcing_summand (b := .scalar .real) d ξ ρ f n k)
  rw [h, Summation.finite_reversed n _ f _ _ (fun k hk => reflect_index n k hk), branch_rows z _ ξ hz]
  show _ = Value.mask _ (Value.add (Value.mul ((C.rename (weightAtSum (b := .scalar .real))).eval ξ _) _) ((restSum d).eval ξ _))
  rw [weight_sum, rest_sum]
  rfl

/-- The same without a rest. -/
theorem reversed_scaled_sum (B : Expr (.scalar .natural :: .scalar .natural :: .arrow (.scalar .natural) (.scalar .real) :: Γ) (.scalar .real))
    (C : Expr (.scalar .natural :: Γ) (.scalar .real))
    (ξ : QSym.Env) (ρ : Env Γ) (one : QSym.Expr .natural) (hone : one.eval ξ = some 1)
    (z : QSym.Expr .real) (hz : z.eval ξ = some 0)
    (hB : ∀ f n k, B.eval ξ (Env.cons (some k) (Env.cons (some n) (Env.cons (some f) ρ))) =
      (Expr.binary Value.mul (C.rename (weightAtSummand (b := .scalar .real))) (callReversed one)).eval ξ
        (Env.cons (some k) (Env.cons (some n) (Env.cons (some f) ρ))))
    (f : (Ty.arrow (.scalar .natural) (.scalar .real)).denote) (n : ℕ) :
    (belowSum B).eval ξ (Env.cons (some n) (Env.cons (some f) ρ)) =
      (branchRows z (.binary Value.mul (C.rename (weightAtSum (b := .scalar .real))) (.var .here))).eval ξ
        (Env.cons (Summation.rangeValue (some f) (some n)) (Env.cons (some n) ρ)) := by
  rw [below_sum]
  have h : (fun k => B.eval ξ (Env.cons (some k) (Env.cons (some n) (Env.cons (some f) ρ)))) =
      fun k => Value.mul (C.eval ξ (Env.cons (some n) ρ)) ((Functions.subN.apply (Functions.subN.apply (some n) (some 1)) (some k)).bind f) := by
    funext k
    refine (hB f n k).trans ?_
    exact congrArg₂ Value.mul (weight_summand (b := .scalar .real) C ξ ρ f n k) (call_reversed one ξ hone ρ f n k)
  rw [h, Summation.finite_scaled_reversed n _ f _ (fun k hk => reflect_index n k hk), branch_rows z _ ξ hz]
  show _ = Value.mask _ (Value.mul ((C.rename (weightAtSum (b := .scalar .real))).eval ξ _) _)
  rw [weight_sum]
  rfl

/-- Where the rows at the plain sum are zero at an empty range by themselves,
as where the weights are literals, the branch on the argument is not needed. -/
theorem branch_total (z : QSym.Expr .real) (inner : Expr (.scalar .real :: .scalar .natural :: Γ) (.scalar .real))
    (ξ : QSym.Env) (hz : z.eval ξ = some 0) (ρ : Env Γ)
    (h0 : inner.eval ξ (Env.cons (some 0) (Env.cons (some 0) ρ)) = some 0)
    (f : (Ty.arrow (.scalar .natural) (.scalar .real)).denote) (n : ℕ) :
    (branchRows z inner).eval ξ (Env.cons (Summation.rangeValue (some f) (some n)) (Env.cons (some n) ρ)) =
      inner.eval ξ (Env.cons (Summation.rangeValue (some f) (some n)) (Env.cons (some n) ρ)) := by
  rw [branch_rows z inner ξ hz]
  cases n with
  | zero =>
    have hr : Summation.rangeValue (some f) (some 0) = some 0 := Summation.range_zero _ rfl
    rw [hr, h0]
    simp [Value.mask, Function1.apply, Functions.nonzeroZ, Functions.castNZ]
  | succ m =>
    have hm : Functions.nonzeroZ.apply (Functions.castNZ.apply (some (m + 1))) = some true := by
      simp only [Function1.apply, Functions.nonzeroZ, Functions.castNZ]; simp; omega
    rw [hm]; rfl

theorem scaled_zero (a : Option ℝ) (ha : a.isSome) : Value.mul a (some 0) = some 0 := by
  cases a with
  | none => simp at ha
  | some a => simp [Value.mul]

theorem total_scaled (A : Expr (.scalar .natural :: Γ) (.scalar .real)) (ξ : QSym.Env) (ρ : Env Γ)
    (hA : (A.eval ξ (Env.cons (some 0) ρ)).isSome) :
    (Expr.binary Value.mul (A.rename (weightAtSum (b := .scalar .real))) (.var .here)).eval ξ
      (Env.cons (some 0) (Env.cons (some 0) ρ)) = some 0 := by
  show Value.mul ((A.rename (weightAtSum (b := .scalar .real))).eval ξ _) (some 0) = some 0
  rw [weight_sum]
  exact scaled_zero _ hA

theorem total_weighted (A : Expr (.scalar .natural :: Γ) (.scalar .real))
    (d : Expr (.scalar .natural :: .scalar .natural :: Γ) (.scalar .real)) (ξ : QSym.Env) (ρ : Env Γ)
    (hA : (A.eval ξ (Env.cons (some 0) ρ)).isSome) :
    (Expr.binary Value.add (.binary Value.mul (A.rename (weightAtSum (b := .scalar .real))) (.var .here)) (restSum d)).eval ξ
      (Env.cons (some 0) (Env.cons (some 0) ρ)) = some 0 := by
  show Value.add (Value.mul ((A.rename (weightAtSum (b := .scalar .real))).eval ξ _) (some 0)) ((restSum d).eval ξ _) = some 0
  rw [weight_sum, rest_sum, scaled_zero _ hA]
  simp [Summation.finite, Value.add]

theorem total_reflected_scaled (A C : Expr (.scalar .natural :: Γ) (.scalar .real)) (ξ : QSym.Env) (ρ : Env Γ)
    (hA : (A.eval ξ (Env.cons (some 0) ρ)).isSome) (hC : (C.eval ξ (Env.cons (some 0) ρ)).isSome) :
    (Expr.binary Value.mul (.binary Value.add (A.rename (weightAtSum (b := .scalar .real))) (C.rename (weightAtSum (b := .scalar .real)))) (.var .here)).eval ξ
      (Env.cons (some 0) (Env.cons (some 0) ρ)) = some 0 := by
  show Value.mul (Value.add ((A.rename (weightAtSum (b := .scalar .real))).eval ξ _) ((C.rename (weightAtSum (b := .scalar .real))).eval ξ _)) (some 0) = some 0
  rw [weight_sum, weight_sum]
  apply scaled_zero
  cases hA' : A.eval ξ (Env.cons (some 0) ρ) with
  | none => rw [hA'] at hA; simp at hA
  | some x =>
    cases hC' : C.eval ξ (Env.cons (some 0) ρ) with
    | none => rw [hC'] at hC; simp at hC
    | some y => rfl

theorem total_reflected (A C : Expr (.scalar .natural :: Γ) (.scalar .real))
    (d : Expr (.scalar .natural :: .scalar .natural :: Γ) (.scalar .real)) (ξ : QSym.Env) (ρ : Env Γ)
    (hA : (A.eval ξ (Env.cons (some 0) ρ)).isSome) (hC : (C.eval ξ (Env.cons (some 0) ρ)).isSome) :
    (Expr.binary Value.add (.binary Value.mul (.binary Value.add (A.rename (weightAtSum (b := .scalar .real))) (C.rename (weightAtSum (b := .scalar .real)))) (.var .here)) (restSum d)).eval ξ
      (Env.cons (some 0) (Env.cons (some 0) ρ)) = some 0 := by
  show Value.add ((Expr.binary Value.mul (.binary Value.add (A.rename (weightAtSum (b := .scalar .real))) (C.rename (weightAtSum (b := .scalar .real)))) (.var .here)).eval ξ _) ((restSum d).eval ξ _) = some 0
  rw [total_reflected_scaled A C ξ ρ hA hC, rest_sum]
  simp [Summation.finite, Value.add]

/-- The rows of a recursion at its sum below the argument, weighed by `W`, a
row of the sum at 0 and the argument at 1. -/
def weightSubstitution (W : Expr (b :: .scalar .natural :: Γ) b) :
    Substitution (b :: .scalar .natural :: Γ) (b :: .scalar .natural :: Γ)
  | _, .here => W
  | _, .there v => .var (.there v)

theorem weight_rows (R W : Expr (b :: .scalar .natural :: Γ) b) (ξ : QSym.Env) (ρ : Env Γ)
    (s : Option b.denote) (n : ℕ) :
    (R.subst (weightSubstitution W)).eval ξ (Env.cons s (Env.cons (some n) ρ)) =
      R.eval ξ (Env.cons (W.eval ξ (Env.cons s (Env.cons (some n) ρ))) (Env.cons (some n) ρ)) := by
  rw [Expr.eval_subst]
  congr 1
  funext a v
  cases v <;> rfl

/-- A recursion whose rows read it through a sum `σ` below the argument that
reads as the rows `W` at the plain sum of its values below the argument. -/
theorem weighted_body [AddCommMonoid b.denote] (R W : Expr (b :: .scalar .natural :: Γ) b)
    (σ : Expr (.scalar .natural :: .arrow (.scalar .natural) b :: Γ) b) (ξ : QSym.Env) (ρ : Env Γ)
    (hσ : ∀ f n, σ.eval ξ (Env.cons (some n) (Env.cons (some f) ρ)) =
      W.eval ξ (Env.cons (Summation.rangeValue (some f) (some n)) (Env.cons (some n) ρ)))
    (f : (Ty.arrow (.scalar .natural) b).denote) (n : ℕ) :
    (R.subst (prefixSubstitution σ)).eval ξ (Env.cons (some n) (Env.cons (some f) ρ)) =
      (R.subst (weightSubstitution W)).eval ξ (Env.cons (Summation.rangeValue (some f) (some n)) (Env.cons (some n) ρ)) := by
  rw [prefix_body, hσ, weight_rows]

theorem fixed_prefix_body_expr [AddCommMonoid b.denote] [TopologicalSpace b.denote] [T2Space b.denote]
    (add : Option b.denote → Option b.denote → Option b.denote)
    (ha : ∀ x y, add x y = x.bind (fun x => y.map (fun y => x + y)))
    (mask : Option Bool → Option b.denote → Option b.denote)
    (hmt : ∀ x, mask (some true) x = x) (hmf : ∀ x, mask (some false) x = some 0)
    (neg : Option Bool → Option Bool) (hnt : neg (some true) = some false) (hnf : neg (some false) = some true)
    (body : Expr (.scalar .natural :: .arrow (.scalar .natural) b :: Γ) b)
    (row : Expr (b :: .scalar .natural :: Γ) b)
    (isZero : Expr (.scalar .natural :: .arrow (.scalar .natural) b :: Γ) (.scalar .bool))
    (zero : Expr (.scalar .natural :: .arrow (.scalar .natural) b :: Γ) b)
    (pred : Expr (.scalar .natural :: .arrow (.scalar .natural) b :: Γ) (.scalar .natural))
    (ξ : QSym.Env) (ρ : Env Γ)
    (hbody : ∀ f n, body.eval ξ (Env.cons (some n) (Env.cons (some f) ρ)) =
      row.eval ξ (Env.cons (Summation.rangeValue (some f) (some n)) (Env.cons (some n) ρ)))
    (hz0 : ∀ S, isZero.eval ξ (Env.cons (some 0) (Env.cons (some S) ρ)) = some true)
    (hzs : ∀ S m, isZero.eval ξ (Env.cons (some (m + 1)) (Env.cons (some S) ρ)) = some false)
    (hzero : ∀ S, zero.eval ξ (Env.cons (some 0) (Env.cons (some S) ρ)) = some 0)
    (hpred : ∀ S m, pred.eval ξ (Env.cons (some (m + 1)) (Env.cons (some S) ρ)) = some m) :
    (Expr.unary Recursion.fixedValue (.lam (.lam body))).eval ξ ρ =
      (Expr.lam (row.subst (resultSubstitution
        (.unary Recursion.fixedValue (.lam (.lam (.binary add (.binary mask isZero zero)
          (.binary mask (.unary (b := .scalar .bool) neg isZero)
            (.binary add (.app (.var (.there .here)) pred) (row.subst (stepSubstitution pred))))))))))).eval ξ ρ := by
  let E : ℕ → Option b.denote → Option b.denote := fun n s => row.eval ξ (Env.cons s (Env.cons (some n) ρ))
  let T : (ℕ → Option b.denote) → ℕ → Option b.denote := fun S m =>
    (Expr.binary add (.binary mask isZero zero) (.binary mask (.unary (b := .scalar .bool) neg isZero)
      (.binary add (.app (.var (.there .here)) pred) (row.subst (stepSubstitution pred))))).eval ξ
      (Env.cons (some m) (Env.cons (some S) ρ))
  have zero_left : ∀ x, add (some 0) x = x := by
    intro x; rw [ha]; cases x <;> simp
  have main := Recursion.fixed_prefix add ha E
    (fun f n => body.eval ξ (Env.cons (some n) (Env.cons (some f) ρ)))
    hbody T
    (fun S => by
      show add (mask (isZero.eval ξ _) (zero.eval ξ _)) (mask (neg (isZero.eval ξ _)) _) = some 0
      rw [hz0, hzero, hnt, hmt, hmf, zero_left])
    (fun S m => by
      show add (mask (isZero.eval ξ _) _) (mask (neg (isZero.eval ξ _))
        (add ((some S).bind (fun g => (pred.eval ξ _).bind g)) _)) = _
      rw [hzs, hnf, hmt, hmf, zero_left, hpred, prefix_step row pred ξ ρ S m (hpred S m)]
      rfl)
  show Recursion.fixedValue (some fun f => some fun n => _) = some fun n => _
  rw [main]
  obtain ⟨h, hh⟩ : ∃ h, Recursion.fixedValue (some fun S => some (T S)) = some h := ⟨_, rfl⟩
  rw [hh, Option.map_some']
  refine congrArg some (funext fun n => ?_)
  rw [prefix_result]
  show E n (h n) = row.eval ξ (Env.cons ((Recursion.fixedValue (some fun S => some (T S))).bind (fun g => g n)) _)
  rw [hh]
  rfl

theorem fixed_prefix_upto_body_expr [AddCommMonoid b.denote] [TopologicalSpace b.denote] [T2Space b.denote]
    (add : Option b.denote → Option b.denote → Option b.denote)
    (ha : ∀ x y, add x y = x.bind (fun x => y.map (fun y => x + y)))
    (mask : Option Bool → Option b.denote → Option b.denote)
    (hmt : ∀ x, mask (some true) x = x) (hmf : ∀ x, mask (some false) x = some 0)
    (neg : Option Bool → Option Bool) (hnt : neg (some true) = some false) (hnf : neg (some false) = some true)
    (body : Expr (.scalar .natural :: .arrow (.scalar .natural) b :: Γ) b)
    (row : Expr (b :: .scalar .natural :: Γ) b)
    (isZero : Expr (.scalar .natural :: .arrow (.scalar .natural) b :: Γ) (.scalar .bool))
    (zero : Expr (.scalar .natural :: .arrow (.scalar .natural) b :: Γ) b)
    (zeroN : Expr (.scalar .natural :: .arrow (.scalar .natural) b :: Γ) (.scalar .natural))
    (pred : Expr (.scalar .natural :: .arrow (.scalar .natural) b :: Γ) (.scalar .natural))
    (isZeroR : Expr (.scalar .natural :: Γ) (.scalar .bool)) (zeroR : Expr (.scalar .natural :: Γ) b)
    (predR : Expr (.scalar .natural :: Γ) (.scalar .natural))
    (ξ : QSym.Env) (ρ : Env Γ)
    (hbody : ∀ f n, body.eval ξ (Env.cons (some n) (Env.cons (some f) ρ)) =
      row.eval ξ (Env.cons (Summation.rangeValue (some f) (some n)) (Env.cons (some n) ρ)))
    (hz0 : ∀ S, isZero.eval ξ (Env.cons (some 0) (Env.cons (some S) ρ)) = some true)
    (hzs : ∀ S m, isZero.eval ξ (Env.cons (some (m + 1)) (Env.cons (some S) ρ)) = some false)
    (hzero : ∀ S, zero.eval ξ (Env.cons (some 0) (Env.cons (some S) ρ)) = some 0)
    (hzeroN : ∀ S, zeroN.eval ξ (Env.cons (some 0) (Env.cons (some S) ρ)) = some 0)
    (hpred : ∀ S m, pred.eval ξ (Env.cons (some (m + 1)) (Env.cons (some S) ρ)) = some m)
    (hz0R : isZeroR.eval ξ (Env.cons (some 0) ρ) = some true)
    (hzsR : ∀ m, isZeroR.eval ξ (Env.cons (some (m + 1)) ρ) = some false)
    (hzeroR : zeroR.eval ξ (Env.cons (some 0) ρ) = some 0)
    (hpredR : ∀ m, predR.eval ξ (Env.cons (some (m + 1)) ρ) = some m) :
    (Expr.unary Recursion.fixedValue (.lam (.lam body))).eval ξ ρ =
      (Expr.lam (row.subst (uptoResultSubstitution add mask neg isZeroR zeroR predR
        (.unary Recursion.fixedValue (.lam (.lam (.binary add (.binary mask isZero (row.subst (zeroSubstitution zero zeroN)))
          (.binary mask (.unary (b := .scalar .bool) neg isZero)
            (.binary add (.app (.var (.there .here)) pred) (row.subst (uptoStepSubstitution pred))))))))))).eval ξ ρ := by
  let E : ℕ → Option b.denote → Option b.denote := fun n s => row.eval ξ (Env.cons s (Env.cons (some n) ρ))
  let T : (ℕ → Option b.denote) → ℕ → Option b.denote := fun S m =>
    (Expr.binary add (.binary mask isZero (row.subst (zeroSubstitution zero zeroN)))
      (.binary mask (.unary (b := .scalar .bool) neg isZero)
        (.binary add (.app (.var (.there .here)) pred) (row.subst (uptoStepSubstitution pred))))).eval ξ
      (Env.cons (some m) (Env.cons (some S) ρ))
  let P : (ℕ → Option b.denote) → ℕ → Option b.denote := fun S n =>
    add (mask (isZeroR.eval ξ (Env.cons (some n) ρ)) (zeroR.eval ξ (Env.cons (some n) ρ)))
      (mask (neg (isZeroR.eval ξ (Env.cons (some n) ρ))) ((predR.eval ξ (Env.cons (some n) ρ)).bind S))
  have zero_left : ∀ x, add (some 0) x = x := by
    intro x; rw [ha]; cases x <;> simp
  have zero_right : ∀ x, add x (some 0) = x := by
    intro x; rw [ha]; cases x <;> simp
  have main := Recursion.fixed_prefix_upto add ha E
    (fun f n => body.eval ξ (Env.cons (some n) (Env.cons (some f) ρ)))
    hbody T
    (fun S => by
      show add (mask (isZero.eval ξ _) ((row.subst (zeroSubstitution zero zeroN)).eval ξ _))
        (mask (neg (isZero.eval ξ _)) _) = _
      rw [hz0, hnt, hmt, hmf, zero_right, upto_zero row zero zeroN ξ ρ S 0 (some 0) (some 0) (hzero S) (hzeroN S)])
    (fun S m => by
      show add (mask (isZero.eval ξ _) _) (mask (neg (isZero.eval ξ _))
        (add ((some S).bind (fun g => (pred.eval ξ _).bind g)) _)) = _
      rw [hzs, hnf, hmt, hmf, zero_left, hpred, upto_step row pred ξ ρ S m (hpred S m)]
      rfl)
    P
    (fun S => by
      show add (mask (isZeroR.eval ξ _) (zeroR.eval ξ _)) (mask (neg (isZeroR.eval ξ _)) _) = some 0
      rw [hz0R, hnt, hmt, hmf, hzeroR, zero_left])
    (fun S m => by
      show add (mask (isZeroR.eval ξ _) _) (mask (neg (isZeroR.eval ξ _)) ((predR.eval ξ _).bind S)) = S m
      rw [hzsR, hnf, hmt, hmf, zero_left, hpredR]
      rfl)
  show Recursion.fixedValue (some fun f => some fun n => _) = some fun n => _
  rw [main]
  obtain ⟨h, hh⟩ : ∃ h, Recursion.fixedValue (some fun S => some (T S)) = some h := ⟨_, rfl⟩
  rw [hh, Option.map_some']
  refine congrArg some (funext fun n => ?_)
  rw [upto_result]
  show E n (P h n) = row.eval ξ (Env.cons (add _ (mask _
    ((Recursion.fixedValue (some fun S => some (T S))).bind (fun g => (predR.eval ξ _).bind g)))) _)
  rw [hh]
  rfl

end QSym.Binding
