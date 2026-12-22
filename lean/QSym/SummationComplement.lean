import QSym.Summation

/-! Finite sums whose terms read what the index leaves of the bound: read from
the other end, and the sum of a^k·b^(n-k), whose terms are the powers of two
values at exponents that add up to n. -/

set_option linter.unusedSectionVars false
namespace QSym.Summation
attribute [local instance] Classical.propDecidable

variable {α : Type}

theorem finite_same [AddCommMonoid α] {s : Finset ℕ} {f g : ℕ → Option α} (h : ∀ i ∈ s, f i = g i) : finite s f = finite s g := by
  unfold finite
  have hd : (∀ i ∈ s, (f i).isSome) ↔ ∀ i ∈ s, (g i).isSome :=
    ⟨fun k i hi => h i hi ▸ k i hi, fun k i hi => (h i hi).symm ▸ k i hi⟩
  by_cases k : ∀ i ∈ s, (f i).isSome
  · rw [if_pos k, if_pos (hd.mp k)]; exact congrArg some (Finset.sum_congr rfl fun i hi => by rw [h i hi])
  · rw [if_neg k, if_neg (fun j => k (hd.mpr j))]

theorem finite_reflected [AddCommMonoid α] (f : ℕ → Option α) (n : ℕ) :
    finite (Finset.range n) f = finite (Finset.range n) (fun j => f (n-1-j)) := by
  unfold finite
  have hd : (∀ i ∈ Finset.range n, (f i).isSome) ↔ ∀ j ∈ Finset.range n, (f (n-1-j)).isSome := by
    constructor
    · intro h j hj; have := Finset.mem_range.mp hj; exact h _ (Finset.mem_range.mpr (by omega))
    · intro h i hi; have hi := Finset.mem_range.mp hi
      have := h (n-1-i) (Finset.mem_range.mpr (by omega)); rwa [show n-1-(n-1-i) = i by omega] at this
  by_cases h : ∀ i ∈ Finset.range n, (f i).isSome
  · rw [if_pos h, if_pos (hd.mp h), Finset.sum_range_reflect (fun i => (f i).getD 0) n]
  · rw [if_neg h, if_neg (fun k => h (hd.mpr k))]

private theorem sub_at {m k : ℕ} (h : k ≤ m) : Functions.subN.apply (some m) (some k) = some (m-k) := by simp [Function2.apply, Functions.subN, h]
private theorem add_at (m k : ℕ) : Functions.addN.apply (some m) (some k) = some (m+k) := by simp [Function2.apply, Functions.addN]

theorem range_swapped [CommSemiring α] {mul : Option α → Option α → Option α} (hm : mul = Value.mul) (f g : ℕ → Option α) (N : Option ℕ) :
    rangeValue (some fun k => mul (g k) (f k)) N = rangeValue (some fun k => mul (f k) (g k)) N := by
  subst hm; exact congrArg (fun h => rangeValue (some h) N) (funext fun k => by cases f k <;> cases g k <;> simp [Value.mul, mul_comm])

/-- The terms read n-k and k. -/
theorem range_reversed [AddCommMonoid α] (S : Option ℕ → Option ℕ → Option α) {one : Option ℕ} (h1 : one = some 1) (N : Option ℕ) :
    rangeValue (some fun k => S (Functions.subN.apply N (some k)) (some k)) N =
      rangeValue (some fun j => S (Functions.addN.apply (some j) one) (Functions.subN.apply (Functions.subN.apply N one) (some j))) N := by
  subst h1
  cases N with
  | none => rfl
  | some n =>
    refine (finite_reflected _ n).trans (finite_same fun j hj => ?_)
    have hj := Finset.mem_range.mp hj
    show S (Functions.subN.apply (some n) (some (n-1-j))) (some (n-1-j)) = _
    rw [sub_at (show n-1-j ≤ n by omega), add_at, sub_at (show 1 ≤ n by omega), sub_at (show j ≤ n-1 by omega), show n-(n-1-j) = j+1 by omega]

/-- The terms read n-1-k and k, the first as n-1 less k. -/
theorem range_reversed_before [AddCommMonoid α] (S : Option ℕ → Option ℕ → Option α) {one : Option ℕ} (h1 : one = some 1) (N : Option ℕ) :
    rangeValue (some fun k => S (Functions.subN.apply (Functions.subN.apply N one) (some k)) (some k)) N =
      rangeValue (some fun j => S (some j) (Functions.subN.apply (Functions.subN.apply N one) (some j))) N := by
  subst h1
  cases N with
  | none => rfl
  | some n =>
    refine (finite_reflected _ n).trans (finite_same fun j hj => ?_)
    have hj := Finset.mem_range.mp hj
    show S (Functions.subN.apply (Functions.subN.apply (some n) (some 1)) (some (n-1-j))) (some (n-1-j)) = _
    rw [sub_at (show 1 ≤ n by omega), sub_at (show n-1-j ≤ n-1 by omega), sub_at (show j ≤ n-1 by omega), show n-1-(n-1-j) = j by omega]

/-- The same as n less k+1. -/
theorem range_reversed_after [AddCommMonoid α] (S : Option ℕ → Option ℕ → Option α) {one one' : Option ℕ} (h1 : one = some 1) (h1' : one' = some 1) (N : Option ℕ) :
    rangeValue (some fun k => S (Functions.subN.apply N (Functions.addN.apply (some k) one')) (some k)) N =
      rangeValue (some fun j => S (some j) (Functions.subN.apply (Functions.subN.apply N one) (some j))) N := by
  subst h1 h1'
  cases N with
  | none => rfl
  | some n =>
    refine (finite_reflected _ n).trans (finite_same fun j hj => ?_)
    have hj := Finset.mem_range.mp hj
    show S (Functions.subN.apply (some n) (Functions.addN.apply (some (n-1-j)) (some 1))) (some (n-1-j)) = _
    rw [add_at, sub_at (show n-1-j+1 ≤ n by omega), sub_at (show 1 ≤ n by omega), sub_at (show j ≤ n-1 by omega), show n-(n-1-j+1) = j by omega]

/-- The terms read n-k and k, below n+1. -/
theorem range_reversed_upto [AddCommMonoid α] (S : Option ℕ → Option ℕ → Option α) {one : Option ℕ} (h1 : one = some 1) (N : Option ℕ) :
    rangeValue (some fun k => S (Functions.subN.apply N (some k)) (some k)) (Functions.addN.apply N one) =
      rangeValue (some fun j => S (some j) (Functions.subN.apply N (some j))) (Functions.addN.apply N one) := by
  subst h1
  cases N with
  | none => rfl
  | some n =>
    rw [add_at]
    refine (finite_reflected _ (n+1)).trans (finite_same fun j hj => ?_)
    have hj := Finset.mem_range.mp hj
    show S (Functions.subN.apply (some n) (some (n+1-1-j))) (some (n+1-1-j)) = _
    rw [sub_at (show n+1-1-j ≤ n by omega), sub_at (show j ≤ n by omega), show n+1-1-j = n-j by omega, show n-(n-j) = j by omega]

section Convolution
variable {K : Type} [Field K]

private theorem finite_there [AddCommMonoid α] (s : Finset ℕ) (f : ℕ → Option α) (g : ℕ → α) (h : ∀ i ∈ s, f i = some (g i)) :
    finite s f = some (∑ i ∈ s, g i) := by
  rw [finite_same h]; unfold finite; exact if_pos (fun _ _ => rfl)

private theorem powers_sum (a b : K) (n : ℕ) (h : a ≠ b) :
    ∑ k ∈ Finset.range n, a^k * b^(n-1-k) = (a^n + -1 * b^n) * (a + -1 * b)⁻¹ := by
  have hd : a + -1 * b ≠ 0 := by simpa [sub_eq_add_neg] using sub_ne_zero.mpr h
  rw [eq_mul_inv_iff_mul_eq₀ hd]
  have := (Commute.all a b).geom_sum₂_mul n
  rw [show a + -1 * b = a - b by ring, show a^n + -1 * b^n = a^n - b^n by ring]; exact this

private theorem same_sum (a : K) (n : ℕ) : ∑ k ∈ Finset.range n, a^k * a^(n-1-k) = n * a^(n-1) := by
  rw [Finset.sum_congr rfl (fun k hk => by
    rw [← pow_add, show k + (n-1-k) = n-1 by have := Finset.mem_range.mp hk; omega]), Finset.sum_const, Finset.card_range, nsmul_eq_mul]

variable {add mul : Option K → Option K → Option K} {inv : Option K → Option K} {pow : Option K → Option ℕ → Option K}
  {cast : Option ℕ → Option K} {nz : Option K → Option Bool} {minus : Option K} {one : Option ℕ}

/-- What the sum of the powers reads where the values differ, and where they agree. -/
private noncomputable def powers (a b : K) (n : ℕ) : K := if a = b then n * a^(n-1) else (a^n + -1 * b^n) * (a + -1 * b)⁻¹

private theorem powers_eq (a b : K) (n : ℕ) : ∑ k ∈ Finset.range n, a^k * b^(n-1-k) = powers a b n := by
  unfold powers
  by_cases h : a = b
  · subst h; rw [if_pos rfl, same_sum]
  · rw [if_neg h, powers_sum a b n h]

private theorem nonzero_difference (a b : K) (hm : minus = some (-1)) (ha : add = Value.add) (hu : mul = Value.mul) (hz : nz = Value.nonzero) :
    nz (add (some a) (mul minus (some b))) = some (decide (a ≠ b)) := by
  subst hm ha hu hz
  by_cases h : a = b
  · subst h; simp [Value.nonzero, Value.add, Value.mul]
  · have hd : a + -b ≠ 0 := by simpa [sub_eq_add_neg] using sub_ne_zero.mpr h
    simp [Value.nonzero, Value.add, Value.mul, h, hd]

/-- The sum of a^k·b^(n-k) below n. -/
theorem range_powers (ha : add = Value.add) (hu : mul = Value.mul) (hi : inv = Value.inv) (hp : pow = Spectral.power)
    (hc : cast = RepeatedSpectra.natCast) (hz : nz = Value.nonzero) (hm : minus = some (-1)) (A B : Option K) (N : Option ℕ) :
    rangeValue (some fun k => mul (pow A (some k)) (pow B (Functions.subN.apply N (some k)))) N =
      Value.mask (Functions.nonzeroN.apply N)
        (add (Value.mask (nz (add A (mul minus B))) (mul (mul B (add (pow A N) (mul minus (pow B N)))) (inv (add A (mul minus B)))))
          (Value.mask (Value.not (nz (add A (mul minus B)))) (mul (cast N) (pow A N)))) := by
  cases N with
  | none => simp [rangeValue, Value.mask, Function1.apply, Functions.nonzeroN]
  | some n =>
    cases n with
    | zero => simp [rangeValue, finite, Value.mask, Function1.apply, Functions.nonzeroN]
    | succ n =>
      have hn : Functions.nonzeroN.apply (some (n+1)) = some true := by simp [Function1.apply, Functions.nonzeroN]
      rw [hn]
      cases A with
      | none =>
        subst hz ha hu hp
        have : ¬ ∀ i ∈ Finset.range (n+1), (Value.mul (Spectral.power (none : Option K) (some i)) (Spectral.power B (Functions.subN.apply (some (n+1)) (some i)))).isSome := by
          intro h; have := h 0 (by simp); simp [Spectral.power, Value.mul] at this
        show finite _ _ = _
        rw [finite, if_neg this]; simp [Value.nonzero, Value.add, Value.mask, Value.mul]
      | some a =>
        cases B with
        | none =>
          subst hz ha hu hp
          have : ¬ ∀ i ∈ Finset.range (n+1), (Value.mul (Spectral.power (some a) (some i)) (Spectral.power (none : Option K) (Functions.subN.apply (some (n+1)) (some i)))).isSome := by
            intro h; have := h 0 (by simp); simp [Spectral.power, Value.mul] at this
          show finite _ _ = _
          rw [finite, if_neg this]; subst hm; simp [Value.nonzero, Value.add, Value.mask, Value.mul]
        | some b =>
          rw [nonzero_difference a b hm ha hu hz]
          have hl : rangeValue (some fun k => mul (pow (some a) (some k)) (pow (some b) (Functions.subN.apply (some (n+1)) (some k)))) (some (n+1)) =
              some (b * powers a b (n+1)) := by
            rw [← powers_eq, Finset.mul_sum]
            refine finite_there _ _ _ fun k hk => ?_
            have hk := Finset.mem_range.mp hk
            rw [sub_at (show k ≤ n+1 by omega)]; subst hu hp
            refine congrArg some ?_
            show a^k * b^(n+1-k) = b * (a^k * b^(n+1-1-k))
            rw [show n+1-k = (n+1-1-k)+1 by omega, pow_succ]; ring
          rw [hl]; subst ha hu hi hp hc hm
          by_cases h : a = b
          · subst h
            simp [powers, Value.mask, Value.not, Value.add, Value.mul, Spectral.power, RepeatedSpectra.natCast, pow_succ]; ring
          · simp [powers, h, Value.mask, Value.not, Value.add, Value.mul, Value.inv, Spectral.power,
              show a + -b ≠ 0 by simpa [sub_eq_add_neg] using sub_ne_zero.mpr h]; ring

/-- A sum whose first term is missing is. -/
private theorem range_missing (f : ℕ → Option K) (n : ℕ) (h : f 0 = none) : finite (Finset.range (n+1)) f = none := by
  unfold finite; exact if_neg (fun k => by have := k 0 (by simp); rw [h] at this; simp at this)

/-- The sum of a^k·b^(n-1-k) below n. -/
theorem range_powers_before (ha : add = Value.add) (hu : mul = Value.mul) (hi : inv = Value.inv) (hp : pow = Spectral.power)
    (hc : cast = RepeatedSpectra.natCast) (hz : nz = Value.nonzero) (hm : minus = some (-1)) (h1 : one = some 1) (A B : Option K) (N : Option ℕ) :
    rangeValue (some fun k => mul (pow A (some k)) (pow B (Functions.subN.apply (Functions.subN.apply N one) (some k)))) N =
      Value.mask (Functions.nonzeroN.apply N)
        (add (Value.mask (nz (add A (mul minus B))) (mul (add (pow A N) (mul minus (pow B N))) (inv (add A (mul minus B)))))
          (Value.mask (Value.not (nz (add A (mul minus B)))) (mul (cast N) (pow A (Functions.subN.apply N one))))) := by
  subst h1
  cases N with
  | none => simp [rangeValue, Value.mask, Function1.apply, Functions.nonzeroN]
  | some n =>
    cases n with
    | zero => simp [rangeValue, finite, Value.mask, Function1.apply, Functions.nonzeroN]
    | succ n =>
      have hn : Functions.nonzeroN.apply (some (n+1)) = some true := by simp [Function1.apply, Functions.nonzeroN]
      rw [hn, sub_at (show 1 ≤ n+1 by omega)]
      cases A with
      | none =>
        subst hz ha hu hp
        refine (range_missing _ n (by simp [Spectral.power, Value.mul])).trans ?_
        simp [Value.nonzero, Value.add, Value.mask, Value.mul]
      | some a =>
        cases B with
        | none =>
          subst hz ha hu hp hm
          refine (range_missing _ n (by simp [Spectral.power, Value.mul])).trans ?_
          simp [Value.nonzero, Value.add, Value.mask, Value.mul]
        | some b =>
          rw [nonzero_difference a b hm ha hu hz]
          have hl : rangeValue (some fun k => mul (pow (some a) (some k)) (pow (some b) (Functions.subN.apply (some (n+1-1)) (some k)))) (some (n+1)) =
              some (powers a b (n+1)) := by
            rw [← powers_eq]
            refine finite_there _ _ _ fun k hk => ?_
            have hk := Finset.mem_range.mp hk
            rw [sub_at (show k ≤ n+1-1 by omega)]; subst hu hp; rfl
          rw [hl]; subst ha hu hi hp hc hm
          by_cases h : a = b
          · subst h
            simp [powers, Value.mask, Value.not, Value.add, Value.mul, Spectral.power, RepeatedSpectra.natCast]
          · simp [powers, h, Value.mask, Value.not, Value.add, Value.mul, Value.inv, Spectral.power,
              show a + -b ≠ 0 by simpa [sub_eq_add_neg] using sub_ne_zero.mpr h]

/-- The sum of a^k·b^(n-k) below n+1. -/
theorem range_powers_upto (ha : add = Value.add) (hu : mul = Value.mul) (hi : inv = Value.inv) (hp : pow = Spectral.power)
    (hc : cast = RepeatedSpectra.natCast) (hz : nz = Value.nonzero) (hm : minus = some (-1)) (h1 : one = some 1) (A B : Option K) (N : Option ℕ) :
    rangeValue (some fun k => mul (pow A (some k)) (pow B (Functions.subN.apply N (some k)))) (Functions.addN.apply N one) =
      add (Value.mask (nz (add A (mul minus B))) (mul (add (pow A (Functions.addN.apply N one)) (mul minus (pow B (Functions.addN.apply N one)))) (inv (add A (mul minus B)))))
        (Value.mask (Value.not (nz (add A (mul minus B)))) (mul (cast (Functions.addN.apply N one)) (pow A N))) := by
  subst h1
  cases N with
  | none =>
    subst hz ha hu hp hc
    have : Functions.addN.apply none (some 1) = none := by simp [Function2.apply]
    rw [this]
    show none = _
    cases h : Value.nonzero (Value.add A (Value.mul minus B)) with
    | none => simp [Value.add, Value.mask]
    | some t => cases t <;> simp [Value.add, Value.mask, Value.mul, Value.not, Spectral.power, RepeatedSpectra.natCast]
  | some n =>
    rw [add_at]
    cases A with
    | none =>
      subst hz ha hu hp
      refine (range_missing _ n (by simp [Spectral.power, Value.mul])).trans ?_
      simp [Value.nonzero, Value.add, Value.mask, Value.mul]
    | some a =>
      cases B with
      | none =>
        subst hz ha hu hp hm
        refine (range_missing _ n (by simp [Spectral.power, Value.mul])).trans ?_
        simp [Value.nonzero, Value.add, Value.mask, Value.mul]
      | some b =>
        rw [nonzero_difference a b hm ha hu hz]
        have hl : rangeValue (some fun k => mul (pow (some a) (some k)) (pow (some b) (Functions.subN.apply (some n) (some k)))) (some (n+1)) =
            some (powers a b (n+1)) := by
          rw [← powers_eq]
          refine finite_there _ _ _ fun k hk => ?_
          have hk := Finset.mem_range.mp hk
          rw [sub_at (show k ≤ n by omega)]; subst hu hp; rfl
        rw [hl]; subst ha hu hi hp hc hm
        by_cases h : a = b
        · subst h
          simp [powers, Value.mask, Value.not, Value.add, Value.mul, Spectral.power, RepeatedSpectra.natCast]
        · simp [powers, h, Value.mask, Value.not, Value.add, Value.mul, Value.inv, Spectral.power,
            show a + -b ≠ 0 by simpa [sub_eq_add_neg] using sub_ne_zero.mpr h]

end Convolution

end QSym.Summation
