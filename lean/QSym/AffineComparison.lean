import QSym.Functions
import QSym.AxiomCheck

/-! Comparisons of sums of operands with literal coefficients that hold, or
fail, for all values of the operands. The operands may be undefined: then so
is the comparison, also where the coefficient of the operand is zero. The
natural operands are nonnegative, and one computation on the coefficients
decides the comparison. -/

namespace QSym.AffineComparison

/-- An operand, of one of the two sorts. -/
inductive Operand where
  | natural (x : Option ℕ)
  | integer (x : Option ℤ)

def Operand.isNatural : Operand → Bool
  | natural _ => true
  | integer _ => false

/-- The value of an operand as an integer. -/
def Operand.value : Operand → Option ℤ
  | natural x => x.map Int.ofNat
  | integer x => x

/-- A sum of natural operands. -/
inductive Natural where
  | operand (k : ℕ)
  | literal (n : ℕ)
  | add (a b : Natural)
  | scale (n : ℕ) (a : Natural)
  | scaled (a : Natural) (n : ℕ)

/-- A sum of integer operands and natural sums. -/
inductive Integer where
  | operand (k : ℕ)
  | literal (q : ℤ)
  | add (a b : Integer)
  | scale (q : ℤ) (a : Integer)
  | scaled (a : Integer) (q : ℤ)
  | cast (a : Natural)

/-- The operand at an index, as a natural number or as an integer. -/
def naturalAt : List Operand → ℕ → Option ℕ
  | [], _ => none
  | .natural x :: _, 0 => x
  | .integer _ :: _, 0 => none
  | _ :: xs, k+1 => naturalAt xs k

def integerAt : List Operand → ℕ → Option ℤ
  | [], _ => none
  | .integer x :: _, 0 => x
  | .natural _ :: _, 0 => none
  | _ :: xs, k+1 => integerAt xs k

noncomputable def Natural.eval (xs : List Operand) : Natural → Option ℕ
  | operand k => naturalAt xs k
  | literal n => some n
  | add a b => Functions.addN.apply (a.eval xs) (b.eval xs)
  | scale n a => Functions.mulN.apply (some n) (a.eval xs)
  | scaled a n => Functions.mulN.apply (a.eval xs) (some n)

noncomputable def Integer.eval (xs : List Operand) : Integer → Option ℤ
  | operand k => integerAt xs k
  | literal q => some q
  | add a b => Functions.addZ.apply (a.eval xs) (b.eval xs)
  | scale q a => Functions.mulZ.apply (some q) (a.eval xs)
  | scaled a q => Functions.mulZ.apply (a.eval xs) (some q)
  | cast a => Functions.castNZ.apply (a.eval xs)

/-- The constant of a sum. -/
def Natural.constant : Natural → ℕ
  | operand _ => 0
  | literal n => n
  | add a b => a.constant + b.constant
  | scale n a => n * a.constant
  | scaled a n => a.constant * n

def Integer.constant : Integer → ℤ
  | operand _ => 0
  | literal q => q
  | add a b => a.constant + b.constant
  | scale q a => q * a.constant
  | scaled a q => a.constant * q
  | cast a => (a.constant : ℤ)

/-- The coefficient of an operand. -/
def Natural.coefficient (k : ℕ) : Natural → ℕ
  | operand j => if j = k then 1 else 0
  | literal _ => 0
  | add a b => a.coefficient k + b.coefficient k
  | scale n a => n * a.coefficient k
  | scaled a n => a.coefficient k * n

def Integer.coefficient (k : ℕ) : Integer → ℤ
  | operand j => if j = k then 1 else 0
  | literal _ => 0
  | add a b => a.coefficient k + b.coefficient k
  | scale q a => q * a.coefficient k
  | scaled a q => a.coefficient k * q
  | cast a => (a.coefficient k : ℤ)

/-- Whether a sum reads an operand. -/
def Natural.reads (k : ℕ) : Natural → Bool
  | operand j => j == k
  | literal _ => false
  | add a b => a.reads k || b.reads k
  | scale _ a => a.reads k
  | scaled a _ => a.reads k

def Integer.reads (k : ℕ) : Integer → Bool
  | operand j => j == k
  | literal _ => false
  | add a b => a.reads k || b.reads k
  | scale _ a => a.reads k
  | scaled a _ => a.reads k
  | cast a => a.reads k

/-- Whether the operands of a sum have the sorts it reads them at. -/
def Natural.sorted (sorts : List Bool) : Natural → Bool
  | operand k => sorts[k]? == some true
  | literal _ => true
  | add a b => a.sorted sorts && b.sorted sorts
  | scale _ a => a.sorted sorts
  | scaled a _ => a.sorted sorts

def Integer.sorted (sorts : List Bool) : Integer → Bool
  | operand k => sorts[k]? == some false
  | literal _ => true
  | add a b => a.sorted sorts && b.sorted sorts
  | scale _ a => a.sorted sorts
  | scaled a _ => a.sorted sorts
  | cast a => a.sorted sorts

inductive Comparison where
  | ltN (a b : Natural)
  | leN (a b : Natural)
  | ltZ (a b : Integer)
  | leZ (a b : Integer)
  | nonzeroN (a : Natural)
  | nonzeroZ (a : Integer)

noncomputable def Comparison.eval (xs : List Operand) : Comparison → Option Bool
  | ltN a b => Functions.ltN.apply (a.eval xs) (b.eval xs)
  | leN a b => Functions.leN.apply (a.eval xs) (b.eval xs)
  | ltZ a b => Functions.ltZ.apply (a.eval xs) (b.eval xs)
  | leZ a b => Functions.leZ.apply (a.eval xs) (b.eval xs)
  | nonzeroN a => Functions.nonzeroN.apply (a.eval xs)
  | nonzeroZ a => Functions.nonzeroZ.apply (a.eval xs)

/-- The result where all operands are defined. -/
def defined : List Operand → Option Bool → Option Bool
  | [], r => r
  | .natural x :: xs, r => x.bind fun _ => defined xs r
  | .integer x :: xs, r => x.bind fun _ => defined xs r

/-- A sign that the terms of a sum keep for all values of the operands: that of
the coefficient for a natural operand, and none but zero for an integer. -/
def signs (up : Bool) (coefficient : ℕ → ℤ) : List Bool → ℕ → Bool
  | [], _ => true
  | natural :: sorts, k =>
    (coefficient k == 0 || (natural && (if up then decide (0 ≤ coefficient k) else decide (coefficient k ≤ 0)))) &&
      signs up coefficient sorts (k+1)

/-- `0 < c + Σ aₖ·xₖ` or `c + Σ aₖ·xₖ ≤ 0` for all values of the operands. -/
def decides (sorts : List Bool) (constant : ℤ) (coefficient : ℕ → ℤ) (truth : Bool) : Bool :=
  if truth then decide (constant ≤ 0) && signs false coefficient sorts 0
  else decide (0 < constant) && signs true coefficient sorts 0

/-- `c + Σ aₖ·xₖ` is not zero, or is zero, for all values of the operands. -/
def differs (sorts : List Bool) (constant : ℤ) (coefficient : ℕ → ℤ) (truth : Bool) : Bool :=
  if truth then (decide (0 < constant) && signs true coefficient sorts 0) ||
      (decide (constant < 0) && signs false coefficient sorts 0)
  else constant == 0 && signs true coefficient sorts 0 && signs false coefficient sorts 0

def covers (n : ℕ) (reads : ℕ → Bool) : Bool := (List.range n).all reads

def Comparison.check (sorts : List Bool) (truth : Bool) : Comparison → Bool
  | ltN a b => a.sorted sorts && b.sorted sorts && covers sorts.length (fun k => a.reads k || b.reads k) &&
      decides sorts ((a.constant : ℤ) - b.constant + 1) (fun k => (a.coefficient k : ℤ) - b.coefficient k) truth
  | leN a b => a.sorted sorts && b.sorted sorts && covers sorts.length (fun k => a.reads k || b.reads k) &&
      decides sorts ((a.constant : ℤ) - b.constant) (fun k => (a.coefficient k : ℤ) - b.coefficient k) truth
  | ltZ a b => a.sorted sorts && b.sorted sorts && covers sorts.length (fun k => a.reads k || b.reads k) &&
      decides sorts (a.constant - b.constant + 1) (fun k => a.coefficient k - b.coefficient k) truth
  | leZ a b => a.sorted sorts && b.sorted sorts && covers sorts.length (fun k => a.reads k || b.reads k) &&
      decides sorts (a.constant - b.constant) (fun k => a.coefficient k - b.coefficient k) truth
  | nonzeroN a => a.sorted sorts && covers sorts.length a.reads &&
      differs sorts a.constant (fun k => (a.coefficient k : ℤ)) truth
  | nonzeroZ a => a.sorted sorts && covers sorts.length a.reads &&
      differs sorts a.constant a.coefficient truth

/-- The sum of the terms of operands with given values. -/
def total (coefficient v : ℕ → ℤ) (n : ℕ) : ℤ := ∑ k ∈ Finset.range n, coefficient k * v k

private theorem total_add (a b v : ℕ → ℤ) (n : ℕ) :
    total (fun k => a k + b k) v n = total a v n + total b v n := by
  simp only [total, add_mul, Finset.sum_add_distrib]

private theorem total_sub (a b v : ℕ → ℤ) (n : ℕ) :
    total (fun k => a k - b k) v n = total a v n - total b v n := by
  simp only [total, sub_mul, Finset.sum_sub_distrib]

private theorem total_scale (q : ℤ) (a v : ℕ → ℤ) (n : ℕ) :
    total (fun k => q * a k) v n = q * total a v n := by
  simp only [total, mul_assoc, Finset.mul_sum]

private theorem total_scaled (q : ℤ) (a v : ℕ → ℤ) (n : ℕ) :
    total (fun k => a k * q) v n = total a v n * q := by
  simp only [total, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

private theorem total_operand (v : ℕ → ℤ) {j n : ℕ} (h : j < n) :
    total (fun k => if j = k then 1 else 0) v n = v j := by
  simp only [total, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_range, h, if_true]

private theorem total_zero (v : ℕ → ℤ) (n : ℕ) : total (fun _ => 0) v n = 0 := by simp [total]

/-- Values of the operands. -/
def Values (xs : List Operand) (v : ℕ → ℤ) : Prop :=
  ∀ k (h : k < xs.length), (xs[k]).value = some (v k)

private theorem naturalAt_eq : ∀ (xs : List Operand) (k : ℕ), (xs.map Operand.isNatural)[k]? = some true →
    ∃ h : k < xs.length, xs[k].value = (naturalAt xs k).map Int.ofNat
  | [], k, h => by simp at h
  | .natural x :: xs, 0, _ => ⟨by simp, rfl⟩
  | .integer x :: xs, 0, h => by simp [Operand.isNatural] at h
  | x :: xs, k+1, h => by
    obtain ⟨h1, h2⟩ := naturalAt_eq xs k (by simpa using h)
    exact ⟨by simpa using h1, by cases x <;> simpa [naturalAt] using h2⟩

private theorem integerAt_eq : ∀ (xs : List Operand) (k : ℕ), (xs.map Operand.isNatural)[k]? = some false →
    ∃ h : k < xs.length, xs[k].value = integerAt xs k
  | [], k, h => by simp at h
  | .integer x :: xs, 0, _ => ⟨by simp, rfl⟩
  | .natural x :: xs, 0, h => by simp [Operand.isNatural] at h
  | x :: xs, k+1, h => by
    obtain ⟨h1, h2⟩ := integerAt_eq xs k (by simpa using h)
    exact ⟨by simpa using h1, by cases x <;> simpa [integerAt] using h2⟩

theorem addN_some (a b : ℕ) : Functions.addN.apply (some a) (some b) = some (a + b) := by
  simp [Function2.apply, Functions.addN]
theorem mulN_some (a b : ℕ) : Functions.mulN.apply (some a) (some b) = some (a * b) := by
  simp [Function2.apply, Functions.mulN]
theorem addZ_some (a b : ℤ) : Functions.addZ.apply (some a) (some b) = some (a + b) := by
  simp [Function2.apply, Functions.addZ]
theorem mulZ_some (a b : ℤ) : Functions.mulZ.apply (some a) (some b) = some (a * b) := by
  simp [Function2.apply, Functions.mulZ]
theorem castNZ_some (a : ℕ) : Functions.castNZ.apply (some a) = some (a : ℤ) := by
  simp [Function1.apply, Functions.castNZ]
theorem apply1_none {α β : Type} (f : Function1 α β) : f.apply none = none := rfl
theorem apply2_none_left {α β γ : Type} (f : Function2 α β γ) (y : Option β) : f.apply none y = none := rfl
theorem apply2_none_right {α β γ : Type} (f : Function2 α β γ) (x : Option α) : f.apply x none = none := by
  cases x <;> rfl

private theorem Natural.eval_some {xs : List Operand} {v : ℕ → ℤ} (hv : Values xs v) (t : Natural)
    (h : t.sorted (xs.map Operand.isNatural) = true) :
    ∃ w, t.eval xs = some w ∧ (w : ℤ) = t.constant + total (fun k => (t.coefficient k : ℤ)) v xs.length := by
  induction t with
  | operand k =>
    obtain ⟨hk, he⟩ := naturalAt_eq xs k (by simpa [Natural.sorted] using h)
    have hw := hv k hk
    rw [he] at hw
    obtain ⟨w, h1, h2⟩ := Option.map_eq_some_iff.1 hw
    refine ⟨w, h1, ?_⟩
    simp only [Natural.constant, Natural.coefficient, Nat.cast_zero, zero_add, Nat.cast_ite, Nat.cast_one]
    rw [total_operand v hk]
    exact h2
  | literal n => exact ⟨n, rfl, by simp [Natural.constant, Natural.coefficient, total_zero]⟩
  | add a b iha ihb =>
    simp only [Natural.sorted, Bool.and_eq_true] at h
    obtain ⟨x, hx, ex⟩ := iha h.1
    obtain ⟨y, hy, ey⟩ := ihb h.2
    refine ⟨x + y, by rw [Natural.eval, hx, hy, addN_some], ?_⟩
    simp only [Natural.constant, Natural.coefficient, Nat.cast_add, total_add, ex, ey]
    ring
  | scale n a iha =>
    obtain ⟨x, hx, ex⟩ := iha (by simpa [Natural.sorted] using h)
    refine ⟨n * x, by rw [Natural.eval, hx, mulN_some], ?_⟩
    simp only [Natural.constant, Natural.coefficient, Nat.cast_mul, total_scale, ex]
    ring
  | scaled a n iha =>
    obtain ⟨x, hx, ex⟩ := iha (by simpa [Natural.sorted] using h)
    refine ⟨x * n, by rw [Natural.eval, hx, mulN_some], ?_⟩
    simp only [Natural.constant, Natural.coefficient, Nat.cast_mul, total_scaled, ex]
    ring

private theorem Integer.eval_some {xs : List Operand} {v : ℕ → ℤ} (hv : Values xs v) (t : Integer)
    (h : t.sorted (xs.map Operand.isNatural) = true) :
    t.eval xs = some (t.constant + total t.coefficient v xs.length) := by
  induction t with
  | operand k =>
    obtain ⟨hk, he⟩ := integerAt_eq xs k (by simpa [Integer.sorted] using h)
    have hw := hv k hk
    rw [he] at hw
    show integerAt xs k = _
    rw [hw]
    simp only [Integer.constant, zero_add]
    exact congrArg some (total_operand v hk).symm
  | literal q =>
    show some q = some (q + total (fun _ => 0) v xs.length)
    rw [total_zero, add_zero]
  | add a b iha ihb =>
    simp only [Integer.sorted, Bool.and_eq_true] at h
    rw [Integer.eval, iha h.1, ihb h.2, addZ_some]
    refine congrArg some ?_
    show _ = a.constant + b.constant + total (fun k => a.coefficient k + b.coefficient k) v xs.length
    rw [total_add]
    ring
  | scale q a iha =>
    rw [Integer.eval, iha (by simpa [Integer.sorted] using h), mulZ_some]
    refine congrArg some ?_
    show _ = q * a.constant + total (fun k => q * a.coefficient k) v xs.length
    rw [total_scale]
    ring
  | scaled a q iha =>
    rw [Integer.eval, iha (by simpa [Integer.sorted] using h), mulZ_some]
    refine congrArg some ?_
    show _ = a.constant * q + total (fun k => a.coefficient k * q) v xs.length
    rw [total_scaled]
    ring
  | cast a =>
    obtain ⟨w, hw, ew⟩ := Natural.eval_some hv a (by simpa [Integer.sorted] using h)
    rw [Integer.eval, hw, castNZ_some, ew]
    rfl

/-! A missing operand. -/

private theorem naturalAt_none : ∀ (xs : List Operand) (k : ℕ) (h : k < xs.length), xs[k].value = none →
    naturalAt xs k = none
  | [], k, h, _ => by simp at h
  | .natural x :: xs, 0, _, hx => by cases x with
    | none => rfl
    | some x => cases hx
  | .integer x :: xs, 0, _, _ => rfl
  | x :: xs, k+1, h, hx => by
    have := naturalAt_none xs k (by simpa using h) (by simpa using hx)
    cases x <;> exact this

private theorem integerAt_none : ∀ (xs : List Operand) (k : ℕ) (h : k < xs.length), xs[k].value = none →
    integerAt xs k = none
  | [], k, h, _ => by simp at h
  | .integer x :: xs, 0, _, hx => hx
  | .natural x :: xs, 0, _, _ => rfl
  | x :: xs, k+1, h, hx => by
    have := integerAt_none xs k (by simpa using h) (by simpa using hx)
    cases x <;> exact this

private theorem Natural.eval_none {xs : List Operand} {k : ℕ} (h : k < xs.length) (hx : xs[k].value = none)
    (t : Natural) (ht : t.reads k = true) : t.eval xs = none := by
  induction t with
  | operand j =>
    obtain rfl : j = k := by simpa [Natural.reads] using ht
    exact naturalAt_none xs j h hx
  | literal n => simp [Natural.reads] at ht
  | add a b iha ihb =>
    simp only [Natural.reads, Bool.or_eq_true] at ht
    rcases ht with ht | ht
    · rw [Natural.eval, iha ht, apply2_none_left]
    · rw [Natural.eval, ihb ht, apply2_none_right]
  | scale n a iha => rw [Natural.eval, iha ht, apply2_none_right]
  | scaled a n iha => rw [Natural.eval, iha ht, apply2_none_left]

private theorem Integer.eval_none {xs : List Operand} {k : ℕ} (h : k < xs.length) (hx : xs[k].value = none)
    (t : Integer) (ht : t.reads k = true) : t.eval xs = none := by
  induction t with
  | operand j =>
    obtain rfl : j = k := by simpa [Integer.reads] using ht
    exact integerAt_none xs j h hx
  | literal n => simp [Integer.reads] at ht
  | add a b iha ihb =>
    simp only [Integer.reads, Bool.or_eq_true] at ht
    rcases ht with ht | ht
    · rw [Integer.eval, iha ht, apply2_none_left]
    · rw [Integer.eval, ihb ht, apply2_none_right]
  | scale n a iha => rw [Integer.eval, iha ht, apply2_none_right]
  | scaled a n iha => rw [Integer.eval, iha ht, apply2_none_left]
  | cast a => rw [Integer.eval, Natural.eval_none h hx a ht, apply1_none]

private theorem defined_none : ∀ (xs : List Operand) (r : Option Bool) (k : ℕ) (h : k < xs.length),
    xs[k].value = none → defined xs r = none
  | [], _, k, h, _ => by simp at h
  | .natural x :: xs, r, 0, _, hx => by cases x with
    | none => rfl
    | some x => cases hx
  | .integer x :: xs, r, 0, _, hx => by
    obtain rfl : x = none := hx
    rfl
  | x :: xs, r, k+1, h, hx => by
    have := defined_none xs r k (by simpa using h) (by simpa using hx)
    cases x with
    | natural x => cases x with
      | none => rfl
      | some x => exact this
    | integer x => cases x with
      | none => rfl
      | some x => exact this

private theorem defined_some : ∀ (xs : List Operand) (r : Option Bool),
    (∀ k (h : k < xs.length), xs[k].value ≠ none) → defined xs r = r
  | [], _, _ => rfl
  | x :: xs, r, h => by
    have := defined_some xs r fun k hk => by simpa using h (k+1) (by simpa using hk)
    cases x with
    | natural x => cases x with
      | none => exact absurd rfl (h 0 (by simp))
      | some x => exact this
    | integer x => cases x with
      | none => exact absurd rfl (h 0 (by simp))
      | some x => exact this

/-! The signs of the terms. -/

private theorem signs_sum (up : Bool) (coefficient v : ℕ → ℤ) : ∀ (sorts : List Bool) (k : ℕ),
    signs up coefficient sorts k = true → (∀ i (h : i < sorts.length), sorts[i] = true → 0 ≤ v (k+i)) →
    if up then 0 ≤ ∑ i ∈ Finset.range sorts.length, coefficient (k+i) * v (k+i)
    else ∑ i ∈ Finset.range sorts.length, coefficient (k+i) * v (k+i) ≤ 0
  | [], k, _, _ => by cases up <;> simp
  | s :: sorts, k, h, hv => by
    simp only [signs, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    have ih := signs_sum up coefficient v sorts (k+1) h.2 fun i hi hs => by
      have := hv (i+1) (by simpa using hi) (by simpa using hs)
      rwa [show k + (i+1) = k+1+i by omega] at this
    have hs : ∑ i ∈ Finset.range (s :: sorts).length, coefficient (k+i) * v (k+i) =
        ∑ i ∈ Finset.range sorts.length, coefficient (k+1+i) * v (k+1+i) + coefficient k * v k := by
      rw [List.length_cons, Finset.sum_range_succ']
      simp only [add_zero]
      exact congrArg (· + _) (Finset.sum_congr rfl fun i _ => by rw [show k + (i+1) = k+1+i by omega])
    rw [hs]
    have hterm : if up then 0 ≤ coefficient k * v k else coefficient k * v k ≤ 0 := by
      rcases h.1 with h0 | ⟨hn, hc⟩
      · rw [h0]; cases up <;> simp
      · have h0 := hv 0 (by simp) (by simpa using hn)
        cases up
        · simp only [Bool.false_eq_true, if_false, decide_eq_true_eq] at hc ⊢
          exact mul_nonpos_of_nonpos_of_nonneg hc h0
        · simp only [if_true, decide_eq_true_eq] at hc ⊢
          exact mul_nonneg hc h0
    cases up
    · simp only [Bool.false_eq_true, if_false] at ih hterm ⊢; omega
    · simp only [if_true] at ih hterm ⊢; omega

private theorem signs_total {up : Bool} {coefficient v : ℕ → ℤ} {xs : List Operand} (hv : Values xs v)
    (h : signs up coefficient (xs.map Operand.isNatural) 0 = true) :
    if up then 0 ≤ total coefficient v xs.length else total coefficient v xs.length ≤ 0 := by
  have := signs_sum up coefficient v (xs.map Operand.isNatural) 0 h fun i hi hs => by
    have hi' : i < xs.length := by simpa using hi
    have h1 := hv i hi'
    simp only [List.getElem_map] at hs
    rw [zero_add]
    cases hx : xs[i] with
    | natural x =>
      rw [hx] at h1
      obtain ⟨w, _, h2⟩ := Option.map_eq_some_iff.1 h1
      rw [← h2]; exact Int.ofNat_nonneg w
    | integer x => rw [hx] at hs; cases hs
  simpa only [zero_add, List.length_map, total] using this

private theorem decides_total {truth : Bool} {constant : ℤ} {coefficient v : ℕ → ℤ} {xs : List Operand}
    (hv : Values xs v) (h : decides (xs.map Operand.isNatural) constant coefficient truth = true) :
    decide (constant + total coefficient v xs.length ≤ 0) = truth := by
  cases truth
  · simp only [decides, Bool.false_eq_true, if_false, Bool.and_eq_true, decide_eq_true_eq] at h
    have := signs_total hv h.2
    simp only [if_true] at this
    exact decide_eq_false (by omega)
  · simp only [decides, if_true, Bool.and_eq_true, decide_eq_true_eq] at h
    have := signs_total hv h.2
    simp only [Bool.false_eq_true, if_false] at this
    exact decide_eq_true (by omega)

private theorem differs_total {truth : Bool} {constant : ℤ} {coefficient v : ℕ → ℤ} {xs : List Operand}
    (hv : Values xs v) (h : differs (xs.map Operand.isNatural) constant coefficient truth = true) :
    decide (constant + total coefficient v xs.length ≠ 0) = truth := by
  cases truth
  · simp only [differs, Bool.false_eq_true, if_false, Bool.and_eq_true, beq_iff_eq] at h
    have h1 := signs_total hv h.1.2
    have h2 := signs_total hv h.2
    simp only [if_true, Bool.false_eq_true, if_false] at h1 h2
    exact decide_eq_false (by omega)
  · simp only [differs, if_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · have := signs_total hv h.2
      simp only [if_true] at this
      exact decide_eq_true (by omega)
    · have := signs_total hv h.2
      simp only [Bool.false_eq_true, if_false] at this
      exact decide_eq_true (by omega)

private theorem ltN_some (a b : ℕ) : Functions.ltN.apply (some a) (some b) = some (decide (a < b)) := by
  simp [Function2.apply, Functions.ltN]
private theorem leN_some (a b : ℕ) : Functions.leN.apply (some a) (some b) = some (decide (a ≤ b)) := by
  simp [Function2.apply, Functions.leN]
private theorem ltZ_some (a b : ℤ) : Functions.ltZ.apply (some a) (some b) = some (decide (a < b)) := by
  simp [Function2.apply, Functions.ltZ]
private theorem leZ_some (a b : ℤ) : Functions.leZ.apply (some a) (some b) = some (decide (a ≤ b)) := by
  simp [Function2.apply, Functions.leZ]
private theorem nonzeroN_some (a : ℕ) : Functions.nonzeroN.apply (some a) = some (decide (a ≠ 0)) := by
  simp [Function1.apply, Functions.nonzeroN]
private theorem nonzeroZ_some (a : ℤ) : Functions.nonzeroZ.apply (some a) = some (decide (a ≠ 0)) := by
  simp [Function1.apply, Functions.nonzeroZ]

private theorem some_of {p q : Prop} [Decidable p] [Decidable q] {truth : Bool} (hq : decide q = truth) (h : p ↔ q) :
    some (decide p) = some truth := by rw [← hq]; exact congrArg some (decide_eq_decide.2 h)

private theorem Comparison.eval_some {xs : List Operand} {v : ℕ → ℤ} (hv : Values xs v) (c : Comparison) (truth : Bool)
    (h : c.check (xs.map Operand.isNatural) truth = true) : c.eval xs = some truth := by
  cases c with
  | ltN a b =>
    simp only [Comparison.check, Bool.and_eq_true] at h
    obtain ⟨x, hx, ex⟩ := Natural.eval_some hv a h.1.1.1
    obtain ⟨y, hy, ey⟩ := Natural.eval_some hv b h.1.1.2
    have hd := decides_total hv h.2
    rw [total_sub] at hd
    rw [Comparison.eval, hx, hy, ltN_some]
    exact some_of hd (by omega)
  | leN a b =>
    simp only [Comparison.check, Bool.and_eq_true] at h
    obtain ⟨x, hx, ex⟩ := Natural.eval_some hv a h.1.1.1
    obtain ⟨y, hy, ey⟩ := Natural.eval_some hv b h.1.1.2
    have hd := decides_total hv h.2
    rw [total_sub] at hd
    rw [Comparison.eval, hx, hy, leN_some]
    exact some_of hd (by omega)
  | ltZ a b =>
    simp only [Comparison.check, Bool.and_eq_true] at h
    have hd := decides_total hv h.2
    rw [total_sub] at hd
    rw [Comparison.eval, Integer.eval_some hv a h.1.1.1, Integer.eval_some hv b h.1.1.2, ltZ_some]
    exact some_of hd (by omega)
  | leZ a b =>
    simp only [Comparison.check, Bool.and_eq_true] at h
    have hd := decides_total hv h.2
    rw [total_sub] at hd
    rw [Comparison.eval, Integer.eval_some hv a h.1.1.1, Integer.eval_some hv b h.1.1.2, leZ_some]
    exact some_of hd (by omega)
  | nonzeroN a =>
    simp only [Comparison.check, Bool.and_eq_true] at h
    obtain ⟨x, hx, ex⟩ := Natural.eval_some hv a h.1.1
    have hd := differs_total hv h.2
    rw [Comparison.eval, hx, nonzeroN_some]
    exact some_of hd (by omega)
  | nonzeroZ a =>
    simp only [Comparison.check, Bool.and_eq_true] at h
    have hd := differs_total hv h.2
    rw [Comparison.eval, Integer.eval_some hv a h.1.1, nonzeroZ_some]
    exact some_of hd Iff.rfl

private theorem covers_at {n : ℕ} {reads : ℕ → Bool} (h : covers n reads = true) {k : ℕ} (hk : k < n) : reads k = true :=
  List.all_eq_true.1 h k (List.mem_range.2 hk)

private theorem Comparison.eval_none {xs : List Operand} {k : ℕ} (hk : k < xs.length) (hx : xs[k].value = none)
    (c : Comparison) (truth : Bool) (h : c.check (xs.map Operand.isNatural) truth = true) : c.eval xs = none := by
  have hk' : k < (xs.map Operand.isNatural).length := by simpa using hk
  cases c with
  | ltN a b =>
    simp only [Comparison.check, Bool.and_eq_true] at h
    rcases Bool.or_eq_true _ _ ▸ covers_at h.1.2 hk' with hr | hr
    · rw [Comparison.eval, Natural.eval_none hk hx a hr, apply2_none_left]
    · rw [Comparison.eval, Natural.eval_none hk hx b hr, apply2_none_right]
  | leN a b =>
    simp only [Comparison.check, Bool.and_eq_true] at h
    rcases Bool.or_eq_true _ _ ▸ covers_at h.1.2 hk' with hr | hr
    · rw [Comparison.eval, Natural.eval_none hk hx a hr, apply2_none_left]
    · rw [Comparison.eval, Natural.eval_none hk hx b hr, apply2_none_right]
  | ltZ a b =>
    simp only [Comparison.check, Bool.and_eq_true] at h
    rcases Bool.or_eq_true _ _ ▸ covers_at h.1.2 hk' with hr | hr
    · rw [Comparison.eval, Integer.eval_none hk hx a hr, apply2_none_left]
    · rw [Comparison.eval, Integer.eval_none hk hx b hr, apply2_none_right]
  | leZ a b =>
    simp only [Comparison.check, Bool.and_eq_true] at h
    rcases Bool.or_eq_true _ _ ▸ covers_at h.1.2 hk' with hr | hr
    · rw [Comparison.eval, Integer.eval_none hk hx a hr, apply2_none_left]
    · rw [Comparison.eval, Integer.eval_none hk hx b hr, apply2_none_right]
  | nonzeroN a =>
    simp only [Comparison.check, Bool.and_eq_true] at h
    rw [Comparison.eval, Natural.eval_none hk hx a (covers_at h.1.2 hk'), apply1_none]
  | nonzeroZ a =>
    simp only [Comparison.check, Bool.and_eq_true] at h
    rw [Comparison.eval, Integer.eval_none hk hx a (covers_at h.1.2 hk'), apply1_none]

/-- The comparison is undefined where an operand is, and has the same truth
value for all others. -/
theorem decided (c : Comparison) (xs : List Operand) (truth : Bool)
    (h : c.check (xs.map Operand.isNatural) truth = true) : c.eval xs = defined xs (some truth) := by
  by_cases hx : ∃ k, ∃ h : k < xs.length, xs[k].value = none
  · obtain ⟨k, hk, hn⟩ := hx
    rw [c.eval_none hk hn truth h, defined_none xs _ k hk hn]
  · push_neg at hx
    rw [defined_some xs _ hx]
    refine c.eval_some (v := fun k => if h : k < xs.length then (xs[k].value).getD 0 else 0) (fun k hk => ?_) truth h
    simp only [hk, dif_pos]
    cases hv : xs[k].value with
    | none => exact absurd hv (hx k hk)
    | some w => rfl

#qsym_check_axioms decided
end QSym.AffineComparison
