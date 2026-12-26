import QSym.RecursionPascal
import QSym.RecursionHistory
import Mathlib.RingTheory.PowerSeries.Basic

/-! Recursions on two naturals n and k with any values i(k) at n = 0 whose value at (n+1,k)
is the sum over j≤k of the value at (n,j) times g(k-j): the values are the sums over j≤k
of i(j) times the n-th power of g for the convolution at k-j. Those of c·q^d and of
c·l^d/d!, from some d = s on, are known, as the laws of sums of n geometric or Poisson
numbers. -/

namespace QSym.Recursion.Steps
open Finset

variable {α σ : Type}

/-- The powers of a sequence for the convolution. -/
def power [CommSemiring α] (g : ℕ → α) : ℕ → ℕ → α
  | 0, k => if k = 0 then 1 else 0
  | n+1, k => ∑ j ∈ range (k+1), power g n j * g (k-j)

private theorem coeff_product [CommSemiring α] (a b : ℕ → α) (k : ℕ) :
    ∑ j ∈ range (k+1), a j * b (k-j) = PowerSeries.coeff α k (PowerSeries.mk a * PowerSeries.mk b) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact sum_congr rfl fun j _ => by rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]

private theorem power_coeff [CommSemiring α] (g : ℕ → α) (n : ℕ) : PowerSeries.mk (power g n) = PowerSeries.mk g ^ n := by
  induction n with
  | zero => ext k; rw [PowerSeries.coeff_mk, pow_zero, PowerSeries.coeff_one]; rfl
  | succ n ih =>
    ext k
    rw [PowerSeries.coeff_mk, power, coeff_product, ih, pow_succ]

/-- The values after n steps from any start. -/
theorem steps_value [CommSemiring α] (Q : ℕ → ℕ → Option α) (i g : ℕ → α) (w : ℕ → ℕ → α) (h0 : ∀ k, Q 0 k = some (i k))
    (hs : ∀ (v : ℕ → α) n k, (∀ j, Q n j = some (v j)) → Q (n+1) k = some (∑ j ∈ range (k+1), v j * w k j))
    (hw : ∀ k j, j ≤ k → w k j = g (k-j)) (n : ℕ) : ∀ k, Q n k = some (∑ j ∈ range (k+1), i j * power g n (k-j)) := by
  induction n with
  | zero =>
    intro k
    rw [h0, sum_eq_single_of_mem k (by simp) (fun j hj h => by rw [power, if_neg (by have := mem_range.mp hj; omega), mul_zero])]
    simp [power]
  | succ n ih =>
    intro k
    rw [hs _ n k ih, sum_congr rfl fun j hj => by rw [hw k j (by have := mem_range.mp hj; omega)]]
    refine congrArg some ?_
    rw [coeff_product (fun j => ∑ l ∈ range (j+1), i l * power g n (j-l)) g, coeff_product i (power g (n+1)), power_coeff, pow_succ, ← mul_assoc, ← power_coeff]
    refine congrArg _ (congrArg (· * _) ?_)
    ext j
    rw [PowerSeries.coeff_mk, coeff_product]

/-- The powers of a sequence that begins at s. -/
theorem power_shift [CommSemiring α] (g : ℕ → α) (s n : ℕ) :
    ∀ k, power (fun d => if s ≤ d then g (d-s) else 0) n k = if n*s ≤ k then power g n (k-n*s) else 0 := by
  induction n with
  | zero => intro k; simp [power]
  | succ n ih =>
    intro k
    rw [power]
    by_cases h : (n+1)*s ≤ k
    · obtain ⟨m, rfl⟩ : ∃ m, k = n*s + ((m+1) + s) - 1 := ⟨k - (n+1)*s, by rw [Nat.add_mul, one_mul] at h ⊢; omega⟩
      rw [if_pos h, show n*s + ((m+1) + s) - 1 + 1 = n*s + ((m+1) + s) by omega, sum_range_add, sum_range_add,
        show n*s + ((m+1) + s) - 1 - (n+1)*s = m by rw [Nat.add_mul, one_mul]; omega]
      rw [sum_eq_zero (s := range (n*s)) fun j hj => by rw [ih, if_neg (by have := mem_range.mp hj; omega), zero_mul]]
      rw [sum_eq_zero (s := range s) fun j hj => by rw [if_neg (by have := mem_range.mp hj; omega), mul_zero]]
      rw [zero_add, add_zero, power]
      refine sum_congr rfl fun j hj => ?_
      have hj := mem_range.mp hj
      rw [ih, if_pos (by omega), if_pos (by omega), show n*s + j - n*s = j by omega, show n*s + ((m+1) + s) - 1 - (n*s + j) - s = m - j by omega]
    · rw [if_neg h]
      refine sum_eq_zero fun j hj => ?_
      have hj := mem_range.mp hj
      rw [Nat.add_mul, one_mul] at h
      rw [ih]
      by_cases h1 : n*s ≤ j
      · rw [if_neg (show ¬ s ≤ k - j by omega), mul_zero]
      · rw [if_neg h1, zero_mul]

theorem power_geometric [Field α] (c q : α) (n : ℕ) : ∀ k, power (fun d => c * q^d) (n+1) k = c^(n+1) * (q^k * ((k+n).choose k : α)) := by
  induction n with
  | zero =>
    intro k
    rw [power, sum_eq_single_of_mem 0 (by simp) (fun j _ h => by simp [power, h])]
    simp [power]
  | succ n ih =>
    intro k
    rw [power]
    have e : ∀ j ∈ range (k+1), power (fun d => c * q^d) (n+1) j * (c * q^(k-j)) = c^(n+2) * (q^k * ((j+n).choose j : α)) := by
      intro j hj
      have hj := mem_range.mp hj
      rw [ih, show q^k = q^j * q^(k-j) by rw [← pow_add]; congr 1; omega]; ring
    rw [sum_congr rfl e, ← mul_sum, ← mul_sum, ← Nat.cast_sum]
    refine congrArg (fun z : ℕ => c^(n+2) * (q^k * (z : α))) ?_
    clear e ih
    induction k with
    | zero => simp
    | succ k ihk => rw [sum_range_succ, ihk, show k + 1 + (n+1) = (k + (n+1)) + 1 by omega, Nat.choose_succ_succ, show k + 1 + n = k + (n+1) by omega]

theorem power_poisson (c l : ℝ) (n : ℕ) : ∀ k, power (fun d => c * (l^d * ((d.factorial : ℝ))⁻¹)) n k = c^n * (((n : ℝ) * l)^k * ((k.factorial : ℝ))⁻¹) := by
  induction n with
  | zero =>
    intro k
    cases k <;> simp [power]
  | succ n ih =>
    intro k
    rw [power, show ((n+1 : ℕ) : ℝ) * l = (n : ℝ) * l + l by push_cast; ring, add_pow, sum_mul, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj : j ≤ k := by have := mem_range.mp hj; omega
    rw [ih, Nat.cast_choose ℝ hj]
    have h1 : ((k.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have h2 : ((j.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have h3 : (((k-j).factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k-j))
    field_simp
    ring

/-! ## As the rows of a recursion have them -/

private theorem add_some (x y : ℕ) : Functions.addN.apply (some x) (some y) = some (x+y) := by simp [Function2.apply, Functions.addN]
private theorem mul_some (x y : ℕ) : Functions.mulN.apply (some x) (some y) = some (x*y) := by simp [Function2.apply, Functions.mulN]
private theorem sub_some {x y : ℕ} (h : y ≤ x) : Functions.subN.apply (some x) (some y) = some (x-y) := by simp [Function2.apply, Functions.subN, h]
private theorem le_some (x y : ℕ) : Functions.leN.apply (some x) (some y) = some (decide (x ≤ y)) := by simp [Function2.apply, Functions.leN]
private theorem power_some (x : ℝ) (n : ℕ) : Functions.powRN.apply (some x) (some n) = some (x^n) := by simp [Function2.apply, Functions.powRN]
private theorem there {β : Type} {x : Option β} (h : Binding.definedValue x = some true) : ∃ v, x = some v := by
  cases x with
  | none => exact Bool.noConfusion (Option.some.inj h)
  | some v => exact ⟨v, rfl⟩

private theorem ranged {f : ℕ → Option ℝ} (v : ℕ → ℝ) (k : ℕ) (h : ∀ j, j ≤ k → f j = some (v j)) :
    Summation.rangeValue (some f) (Functions.addN.apply (some k) (some 1)) = some (∑ j ∈ range (k+1), v j) := by
  rw [add_some]
  show Summation.finite (range (k+1)) f = _
  rw [Summation.finite_congr (g := fun j => some (v j)) _ fun j hj => h j (by have := mem_range.mp hj; omega)]
  simp [Summation.finite]

/-- A function that solves the equation of such rows, which weigh the value at j by a
function of k-j that begins at s. -/
private theorem solved {S : Option (σ → Option ℝ)} {R : (σ → Option ℝ) → σ → Option ℝ} (hS : ∃ Q, S = some Q ∧ ∀ s, Q s = R Q s) {put : ℕ → ℕ → σ}
    {I : ℕ → Option ℝ} {W : ℕ → ℕ → Option ℝ} (start : ∀ Q k, R Q (put 0 k) = I k) (tI : ∀ k, Binding.definedValue (I k) = some true)
    (step : ∀ Q n k, (∀ j, Binding.definedValue (Q (put n j)) = some true) → R Q (put (n+1) k) = Summation.rangeValue (some fun j => Value.mul (Q (put n j)) (W k j)) (Functions.addN.apply (some k) (some 1)))
    (g : ℕ → ℝ) (s : ℕ) (hW : ∀ k j, j ≤ k → W k j = some (if s ≤ k-j then g (k-j-s) else 0)) :
    ∃ i : ℕ → ℝ, (∀ k, I k = some (i k)) ∧ ∃ Q, S = some Q ∧
      ∀ n k, Q (put n k) = some (∑ j ∈ range (k+1), if n*s+j ≤ k then i j * power g n (k-(n*s+j)) else 0) := by
  choose i hi using fun k => there (tI k)
  obtain ⟨Q, hQ, h⟩ := hS
  refine ⟨i, hi, Q, hQ, fun n k => ?_⟩
  have := steps_value (fun n k => Q (put n k)) i (fun d => if s ≤ d then g (d-s) else 0) (fun k j => if s ≤ k-j then g (k-j-s) else 0)
    (fun k => by show Q (put 0 k) = _; rw [h, start, hi]) (fun v n k hv => by
      show Q (put (n+1) k) = _
      have hv : ∀ j, Q (put n j) = some (v j) := hv
      rw [h, step _ _ _ fun j => by rw [hv]; rfl]
      exact ranged _ k fun j hj => by rw [hv j, hW k j hj]; rfl) (fun k j _ => rfl) n k
  rw [this]
  refine congrArg some (sum_congr rfl fun j hj => ?_)
  have hj := mem_range.mp hj
  rw [power_shift]
  by_cases h1 : n*s ≤ k-j
  · rw [if_pos h1, if_pos (by omega), show k - j - n*s = k - (n*s+j) by omega]
  · rw [if_neg h1, if_neg (by omega), mul_zero]

/-- And one that starts with v at r and is zero else there. -/
private theorem solved_point {S : Option (σ → Option ℝ)} {R : (σ → Option ℝ) → σ → Option ℝ} (hS : ∃ Q, S = some Q ∧ ∀ s, Q s = R Q s) {put : ℕ → ℕ → σ}
    {v : ℝ} {r : ℕ} {W : ℕ → ℕ → Option ℝ} (start : ∀ Q k, R Q (put 0 k) = some (if k = r then v else 0))
    (step : ∀ Q n k, (∀ j, Binding.definedValue (Q (put n j)) = some true) → R Q (put (n+1) k) = Summation.rangeValue (some fun j => Value.mul (Q (put n j)) (W k j)) (Functions.addN.apply (some k) (some 1)))
    (g : ℕ → ℝ) (s : ℕ) (hW : ∀ k j, j ≤ k → W k j = some (if s ≤ k-j then g (k-j-s) else 0)) :
    ∃ Q, S = some Q ∧ ∀ n k, Q (put n k) = some (if n*s+r ≤ k then v * power g n (k-(n*s+r)) else 0) := by
  obtain ⟨i, hi, Q, hQ, h⟩ := solved hS start (fun _ => rfl) step g s hW
  have hi : ∀ k, i k = if k = r then v else 0 := fun k => (Option.some.inj (hi k)).symm
  refine ⟨Q, hQ, fun n k => (h n k).trans (congrArg some ?_)⟩
  by_cases h1 : n*s+r ≤ k
  · rw [if_pos h1, sum_eq_single_of_mem r (mem_range.mpr (by omega)) (fun j _ hj => by rw [hi, if_neg hj, zero_mul, ite_self]), hi, if_pos rfl, if_pos h1]
  · rw [if_neg h1]
    refine sum_eq_zero fun j _ => ?_
    by_cases hj : j = r
    · rw [hj, if_neg h1]
    · rw [hi, if_neg hj, zero_mul, ite_self]

/-- Naturals as they are written, s more than others, where s = 0 is left out. -/
theorem plain (x : ℕ) : some x = some (x+0) := rfl
theorem moved (s x : ℕ) : Functions.addN.apply (some x) (some s) = some (x+s) := add_some x s
theorem ends_plain {K : Option ℕ} (n r : ℕ) (h : K = some r) : K = some (n*0+r) := by rw [h, Nat.mul_zero, Nat.zero_add]
theorem ends_moved (s : ℕ) {K : Option ℕ} (n r : ℕ) (h : K = some r) : Functions.addN.apply (Functions.mulN.apply (some n) (some s)) K = some (n*s+r) := by
  rw [h, mul_some, add_some]

theorem steps_of (s n : ℕ) : Functions.mulN.apply (some n) (some s) = some (n*s) := mul_some n s

/-- The weights of a geometric step: c·q^d. -/
noncomputable def geometricStep (c q : Option ℝ) (d : Option ℕ) : Option ℝ := Value.mul c (Functions.powRN.apply q d)

/-- Of a Poisson one: c·l^d/d!. -/
noncomputable def poissonStep (c l : Option ℝ) (d : Option ℕ) : Option ℝ :=
  Value.mul c (Value.mul (Functions.powRN.apply l d) (Value.inv (Functions.gammaR.apply (Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply (Functions.addN.apply d (some 1))))))))

private theorem inverse_factorial (d : ℕ) :
    Value.inv (Functions.gammaR.apply (Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply (Functions.addN.apply (some d) (some 1)))))) = some ((d.factorial : ℝ))⁻¹ := by
  rw [add_some, choose_real]
  have hd : ∀ n : ℕ, ((d+1 : ℕ) : ℝ) ≠ -(n : ℝ) := fun n hn => by
    have h1 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h2 : (0 : ℝ) < ((d+1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos d)
    linarith
  rw [show Functions.gammaR.apply (some ((d+1 : ℕ) : ℝ)) = some (Real.Gamma ((d+1 : ℕ) : ℝ)) by simp only [Function1.apply, Functions.gammaR]; exact if_pos hd,
    show ((d+1 : ℕ) : ℝ) = (d : ℝ) + 1 by push_cast; rfl, Real.Gamma_nat_eq_factorial]
  have : ((d.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  simp [Value.inv, this]

private theorem weights {W : ℕ → ℕ → Option ℝ} {G : ℕ → Option ℕ} {s : ℕ} (hG : ∀ j, G j = some (j+s)) {step : Option ℕ → Option ℝ} {g : ℕ → ℝ} (hg : ∀ d, step (some d) = some (g d))
    (hW : ∀ k j : ℕ, Value.mask (Functions.leN.apply (some j) (some k)) (W k j) = Value.mask (Functions.leN.apply (G j) (some k)) (step (Functions.subN.apply (some k) (G j))))
    (k j : ℕ) (hj : j ≤ k) : W k j = some (if s ≤ k-j then g (k-j-s) else 0) := by
  have e := hW k j
  rw [le_some, decide_eq_true hj, hG, le_some] at e
  rw [show W k j = _ from e]
  by_cases h : j + s ≤ k
  · rw [decide_eq_true h, sub_some h, hg, if_pos (by omega), show k - j - s = k - (j+s) by omega]; rfl
  · rw [decide_eq_false h, if_neg (by omega)]; rfl

/-- What the sum of n such steps weighs d with: the coefficient of the powers. -/
noncomputable def geometricSum (c q : Option ℝ) (n : ℕ) (d : Option ℕ) : Option ℝ :=
  Value.mul (Functions.powRN.apply c (some n)) (Value.mul (Functions.powRN.apply q d)
    (Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply (Binding.chooseValue (Functions.addN.apply d (Functions.subN.apply (some n) (some 1))) d)))))

noncomputable def poissonSum (c l : Option ℝ) (n : ℕ) (d : Option ℕ) : Option ℝ :=
  Value.mul (Functions.powRN.apply c (some n)) (Value.mul (Functions.powRN.apply (Value.mul (Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply (some n)))) l) d)
    (Value.inv (Functions.gammaR.apply (Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply (Functions.addN.apply d (some 1))))))))

private theorem geometric_sum (c q : ℝ) (n d : ℕ) : geometricSum (some c) (some q) (n+1) (some d) = some (power (fun d => c * q^d) (n+1) d) := by
  rw [geometricSum, power_some, power_some, sub_some (by omega : 1 ≤ n+1), add_some, show n + 1 - 1 = n by omega, power_geometric]
  show Value.mul _ (Value.mul _ (Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply (some _))))) = _
  rw [choose_real]; rfl

private theorem poisson_sum (c l : ℝ) (n d : ℕ) : poissonSum (some c) (some l) n (some d) = some (power (fun d => c * (l^d * ((d.factorial : ℝ))⁻¹)) n d) := by
  rw [poissonSum, power_some, inverse_factorial, choose_real, power_poisson]
  show Value.mul _ (Value.mul (Functions.powRN.apply (some ((n : ℝ) * l)) _) _) = _
  rw [power_some]; rfl

/-- The values where the recursion starts with v at r, from the sum of the steps before. -/
private theorem from_point {S : Option (σ → Option ℝ)} {R : (σ → Option ℝ) → σ → Option ℝ} (hS : ∃ Q, S = some Q ∧ ∀ s, Q s = R Q s) {put : ℕ → ℕ → σ}
    {T : ℕ → Option Bool} {v : Option ℝ} {K : Option ℕ} (tv : Binding.definedValue v = some true) (tK : Binding.definedValue K = some true)
    (hT : ∀ k r, K = some r → T k = some (decide (k = r))) (start : ∀ Q k, R Q (put 0 k) = Value.mask (T k) v)
    {W : ℕ → ℕ → Option ℝ} (step : ∀ Q n k, (∀ j, Binding.definedValue (Q (put n j)) = some true) → R Q (put (n+1) k) = Summation.rangeValue (some fun j => Value.mul (Q (put n j)) (W k j)) (Functions.addN.apply (some k) (some 1)))
    {s : ℕ} {E : ℕ → Option ℕ} (hE : ∀ n r, K = some r → E n = some (n*s+r)) {g : ℕ → ℝ} (hW : ∀ k j, j ≤ k → W k j = some (if s ≤ k-j then g (k-j-s) else 0)) :
    ∃ v' : ℝ, v = some v' ∧ ∃ r, K = some r ∧ ∃ Q, S = some Q ∧ (∀ k, Q (put 0 k) = Value.mask (T k) v) ∧
      ∀ n k (total : ℕ → Option ℕ → Option ℝ), (∀ d, total n (some d) = some (power g n d)) →
        Q (put n k) = Value.mask (Functions.leN.apply (E n) (some k)) (Value.mul v (total n (Functions.subN.apply (some k) (E n)))) := by
  obtain ⟨v, rfl⟩ := there tv
  obtain ⟨r, rfl⟩ := there tK
  obtain ⟨Q, hQ, h⟩ := solved_point (v := v) (r := r) hS (fun Q k => by rw [start, hT k r rfl]; by_cases h : k = r <;> simp [h, Value.mask]) step g s hW
  refine ⟨v, rfl, r, rfl, Q, hQ, fun k => ?_, fun n k total ht => ?_⟩
  · obtain ⟨Q', hQ', h'⟩ := hS
    obtain rfl : Q' = Q := Option.some.inj (hQ'.symm.trans hQ)
    rw [h', start]
  · rw [h, hE n r rfl, le_some]
    by_cases h1 : n*s+r ≤ k
    · rw [decide_eq_true h1, sub_some h1, ht, if_pos h1]; rfl
    · rw [decide_eq_false h1, if_neg h1]; rfl

variable {S : Option (σ → Option ℝ)} {R : (σ → Option ℝ) → σ → Option ℝ} {put : ℕ → ℕ → σ} {T : ℕ → Option Bool} {v c q l : Option ℝ} {K : Option ℕ}
  {W : ℕ → ℕ → Option ℝ} {s : ℕ} {G E : ℕ → Option ℕ}

theorem geometric_point (hS : ∃ Q, S = some Q ∧ ∀ s, Q s = R Q s) (tv : Binding.definedValue v = some true) (tK : Binding.definedValue K = some true)
    (hT : ∀ k r, K = some r → T k = some (decide (k = r))) (start : ∀ Q k, R Q (put 0 k) = Value.mask (T k) v)
    (step : ∀ Q n k, (∀ j, Binding.definedValue (Q (put n j)) = some true) → R Q (put (n+1) k) = Summation.rangeValue (some fun j => Value.mul (Q (put n j)) (W k j)) (Functions.addN.apply (some k) (some 1)))
    (tc : Binding.definedValue c = some true) (tq : Binding.definedValue q = some true) (hG : ∀ j, G j = some (j+s)) (hE : ∀ n r, K = some r → E n = some (n*s+r))
    (hW : ∀ k j : ℕ, Value.mask (Functions.leN.apply (some j) (some k)) (W k j) = Value.mask (Functions.leN.apply (G j) (some k)) (geometricStep c q (Functions.subN.apply (some k) (G j)))) :
    ∃ Q, S = some Q ∧ ∀ n k, Q (put n k) = Binding.conditionalValue (Value.not (Functions.nonzeroN.apply (some n))) (Value.mask (T k) v)
      (Value.mask (Functions.leN.apply (E n) (some k)) (Value.mul v (geometricSum c q n (Functions.subN.apply (some k) (E n))))) := by
  obtain ⟨c, rfl⟩ := there tc
  obtain ⟨q, rfl⟩ := there tq
  obtain ⟨_, _, _, _, Q, hQ, h0, h⟩ := from_point (g := fun d => c * q^d) hS tv tK hT start step hE (weights (g := fun d => c * q^d) hG (fun d => by rw [geometricStep, power_some]; rfl) hW)
  refine ⟨Q, hQ, fun n k => ?_⟩
  cases n with
  | zero =>
    rw [show Value.not (Functions.nonzeroN.apply (some 0)) = some true by simp [Function1.apply, Functions.nonzeroN, Value.not]]
    exact h0 k
  | succ n =>
    rw [show Value.not (Functions.nonzeroN.apply (some (n+1))) = some false by simp [Function1.apply, Functions.nonzeroN, Value.not]]
    exact h (n+1) k (geometricSum (some c) (some q)) (geometric_sum c q n)

theorem poisson_point (hS : ∃ Q, S = some Q ∧ ∀ s, Q s = R Q s) (tv : Binding.definedValue v = some true) (tK : Binding.definedValue K = some true)
    (hT : ∀ k r, K = some r → T k = some (decide (k = r))) (start : ∀ Q k, R Q (put 0 k) = Value.mask (T k) v)
    (step : ∀ Q n k, (∀ j, Binding.definedValue (Q (put n j)) = some true) → R Q (put (n+1) k) = Summation.rangeValue (some fun j => Value.mul (Q (put n j)) (W k j)) (Functions.addN.apply (some k) (some 1)))
    (tc : Binding.definedValue c = some true) (tl : Binding.definedValue l = some true) (hG : ∀ j, G j = some (j+s)) (hE : ∀ n r, K = some r → E n = some (n*s+r))
    (hW : ∀ k j : ℕ, Value.mask (Functions.leN.apply (some j) (some k)) (W k j) = Value.mask (Functions.leN.apply (G j) (some k)) (poissonStep c l (Functions.subN.apply (some k) (G j)))) :
    ∃ Q, S = some Q ∧ ∀ n k, Q (put n k) = Value.mask (Functions.leN.apply (E n) (some k)) (Value.mul v (poissonSum c l n (Functions.subN.apply (some k) (E n)))) := by
  obtain ⟨c, rfl⟩ := there tc
  obtain ⟨l, rfl⟩ := there tl
  obtain ⟨_, _, _, _, Q, hQ, _, h⟩ := from_point (g := fun d => c * (l^d * ((d.factorial : ℝ))⁻¹)) hS tv tK hT start step hE (weights (g := fun d => c * (l^d * ((d.factorial : ℝ))⁻¹)) hG (fun d => by
    rw [poissonStep, power_some, inverse_factorial]; rfl) hW)
  exact ⟨Q, hQ, fun n k => h n k (poissonSum (some c) (some l)) (poisson_sum c l n)⟩

/-- The values from any start: the sum over where it starts. -/
theorem geometric_start {I : ℕ → Option ℝ} (hS : ∃ Q, S = some Q ∧ ∀ s, Q s = R Q s) (start : ∀ Q k, R Q (put 0 k) = I k) (tI : ∀ k, Binding.definedValue (I k) = some true)
    (step : ∀ Q n k, (∀ j, Binding.definedValue (Q (put n j)) = some true) → R Q (put (n+1) k) = Summation.rangeValue (some fun j => Value.mul (Q (put n j)) (W k j)) (Functions.addN.apply (some k) (some 1)))
    (tc : Binding.definedValue c = some true) (tq : Binding.definedValue q = some true) (hG : ∀ j, G j = some (j+s)) {E : ℕ → ℕ → Option ℕ} (hE : ∀ n r, some r = some r → E n r = some (n*s+r))
    (hW : ∀ k j : ℕ, Value.mask (Functions.leN.apply (some j) (some k)) (W k j) = Value.mask (Functions.leN.apply (G j) (some k)) (geometricStep c q (Functions.subN.apply (some k) (G j)))) :
    ∃ Q, S = some Q ∧ ∀ n k, Q (put n k) = Binding.conditionalValue (Value.not (Functions.nonzeroN.apply (some n))) (I k)
      (Summation.rangeValue (some fun j => Value.mask (Functions.leN.apply (E n j) (some k)) (Value.mul (I j) (geometricSum c q n (Functions.subN.apply (some k) (E n j))))) (Functions.addN.apply (some k) (some 1))) := by
  obtain ⟨c, rfl⟩ := there tc
  obtain ⟨q, rfl⟩ := there tq
  obtain ⟨i, hi, Q, hQ, h⟩ := solved hS start tI step (fun d => c * q^d) s (weights hG (fun d => by rw [geometricStep, power_some]; rfl) hW)
  refine ⟨Q, hQ, fun n k => ?_⟩
  cases n with
  | zero =>
    rw [show Value.not (Functions.nonzeroN.apply (some 0)) = some true by simp [Function1.apply, Functions.nonzeroN, Value.not]]
    obtain ⟨Q', hQ', h'⟩ := hS
    obtain rfl : Q' = Q := Option.some.inj (hQ'.symm.trans hQ)
    exact (h' _).trans (start _ k)
  | succ n =>
    rw [show Value.not (Functions.nonzeroN.apply (some (n+1))) = some false by simp [Function1.apply, Functions.nonzeroN, Value.not]]
    refine (h (n+1) k).trans (ranged _ k fun j _ => ?_).symm
    rw [hE (n+1) j rfl, le_some]
    by_cases h1 : (n+1)*s+j ≤ k
    · rw [decide_eq_true h1, sub_some h1, geometric_sum, hi, if_pos h1]; rfl
    · rw [decide_eq_false h1, if_neg h1]; rfl

theorem poisson_start {I : ℕ → Option ℝ} (hS : ∃ Q, S = some Q ∧ ∀ s, Q s = R Q s) (start : ∀ Q k, R Q (put 0 k) = I k) (tI : ∀ k, Binding.definedValue (I k) = some true)
    (step : ∀ Q n k, (∀ j, Binding.definedValue (Q (put n j)) = some true) → R Q (put (n+1) k) = Summation.rangeValue (some fun j => Value.mul (Q (put n j)) (W k j)) (Functions.addN.apply (some k) (some 1)))
    (tc : Binding.definedValue c = some true) (tl : Binding.definedValue l = some true) (hG : ∀ j, G j = some (j+s)) {E : ℕ → ℕ → Option ℕ} (hE : ∀ n r, some r = some r → E n r = some (n*s+r))
    (hW : ∀ k j : ℕ, Value.mask (Functions.leN.apply (some j) (some k)) (W k j) = Value.mask (Functions.leN.apply (G j) (some k)) (poissonStep c l (Functions.subN.apply (some k) (G j)))) :
    ∃ Q, S = some Q ∧ ∀ n k, Q (put n k) = Summation.rangeValue (some fun j =>
      Value.mask (Functions.leN.apply (E n j) (some k)) (Value.mul (I j) (poissonSum c l n (Functions.subN.apply (some k) (E n j))))) (Functions.addN.apply (some k) (some 1)) := by
  obtain ⟨c, rfl⟩ := there tc
  obtain ⟨l, rfl⟩ := there tl
  obtain ⟨i, hi, Q, hQ, h⟩ := solved hS start tI step (fun d => c * (l^d * ((d.factorial : ℝ))⁻¹)) s (weights hG (fun d => by rw [poissonStep, power_some, inverse_factorial]; rfl) hW)
  refine ⟨Q, hQ, fun n k => (h n k).trans (ranged _ k fun j _ => ?_).symm⟩
  rw [hE n j rfl, le_some]
  by_cases h1 : n*s+j ≤ k
  · rw [decide_eq_true h1, sub_some h1, poisson_sum, hi, if_pos h1]; rfl
  · rw [decide_eq_false h1, if_neg h1]; rfl

/-- Rows that test in front of a call that its weight is there: with values at all of
the calls these are the rows without that test. -/
theorem masked {f : ℕ → Option ℝ} (h : ∀ j, Binding.definedValue (f j) = some true) (hG : ∀ j, G j = some (j+s)) {step : Option ℕ → Option ℝ}
    (hW : ∀ k j : ℕ, Value.mask (Functions.leN.apply (some j) (some k)) (W k j) = Value.mask (Functions.leN.apply (G j) (some k)) (step (Functions.subN.apply (some k) (G j)))) (k : ℕ) :
    Summation.rangeValue (some fun j => Value.mask (Functions.leN.apply (G j) (some k)) (Value.mul (f j) (W k j))) (Functions.addN.apply (some k) (some 1)) =
      Summation.rangeValue (some fun j => Value.mul (f j) (W k j)) (Functions.addN.apply (some k) (some 1)) := by
  rw [add_some]
  refine Summation.finite_congr _ fun j hj => ?_
  have hj := mem_range.mp hj
  have e := hW k j
  rw [le_some, decide_eq_true (show j ≤ k by omega), hG, le_some] at e
  show Value.mask (Functions.leN.apply (G j) (some k)) _ = _
  rw [hG, le_some]
  by_cases h1 : j + s ≤ k
  · rw [decide_eq_true h1]; rfl
  · rw [decide_eq_false h1] at e ⊢
    obtain ⟨v, hv⟩ := there (h j)
    rw [show W k j = some 0 from e, hv]
    exact (congrArg some (mul_zero v)).symm

/-- Rows whose weights are all there, as with that test. -/
theorem untested {f : ℕ → Option ℝ} (hG : ∀ j, G j = some (j+0)) (k : ℕ) :
    Summation.rangeValue (some f) (Functions.addN.apply (some k) (some 1)) =
      Summation.rangeValue (some fun j => Value.mask (Functions.leN.apply (G j) (some k)) (f j)) (Functions.addN.apply (some k) (some 1)) := by
  rw [add_some]
  refine Summation.finite_congr _ fun j hj => ?_
  have hj := mem_range.mp hj
  rw [hG, le_some, decide_eq_true (show j + 0 ≤ k by omega)]; rfl

/-! ## Any start

A value may be missing where the recursion starts: it is then missing wherever a sum
reads it. -/

/-- What such rows make of values, some of which may be missing. -/
private def follows (I : ℕ → Option ℝ) (g : ℕ → ℝ) (s : ℕ) : ℕ → ℕ → Prop × ℝ
  | 0, k => ((I k).isSome, (I k).getD 0)
  | n+1, k => (∀ j, j + s ≤ k → (follows I g s n j).1, ∑ j ∈ range (k+1), (follows I g s n j).2 * if s ≤ k-j then g (k-j-s) else 0)

private theorem follows_there (I : ℕ → Option ℝ) (g : ℕ → ℝ) (s n : ℕ) : ∀ k, (follows I g s (n+1) k).1 ↔ ∀ j, (n+1)*s+j ≤ k → (I j).isSome := by
  induction n with
  | zero => intro k; simp only [follows, Nat.zero_add, Nat.one_mul]; exact forall_congr' fun j => by rw [Nat.add_comm]
  | succ n ih =>
    intro k
    show (∀ j, j + s ≤ k → (follows I g s (n+1) j).1) ↔ _
    constructor
    · intro h j hj
      exact (ih _).mp (h ((n+1)*s+j) (by rw [Nat.succ_mul (n+1) s] at hj; omega)) j le_rfl
    · intro h j hj
      exact (ih _).mpr fun i hi => h i (by rw [Nat.succ_mul (n+1) s]; omega)

private theorem follows_value (I : ℕ → Option ℝ) (g : ℕ → ℝ) (s n k : ℕ) : (follows I g s n k).2 = ∑ j ∈ range (k+1), if n*s+j ≤ k then (I j).getD 0 * power g n (k-(n*s+j)) else 0 := by
  have := steps_value (fun n k => some (follows I g s n k).2) (fun k => (I k).getD 0) (fun d => if s ≤ d then g (d-s) else 0) (fun k j => if s ≤ k-j then g (k-j-s) else 0)
    (fun k => rfl) (fun v n k hv => by
      show some (∑ j ∈ range (k+1), (follows I g s n j).2 * _) = _
      exact congrArg some (sum_congr rfl fun j _ => by rw [Option.some.inj (hv j)])) (fun k j _ => rfl) n k
  rw [Option.some.inj this]
  refine sum_congr rfl fun j hj => ?_
  have hj := mem_range.mp hj
  rw [power_shift]
  by_cases h1 : n*s ≤ k-j
  · rw [if_pos h1, if_pos (by omega), show k - j - n*s = k - (n*s+j) by omega]
  · rw [if_neg h1, if_neg (by omega), mul_zero]

/-- A finite sum with a missing term. -/
private theorem missing {f : ℕ → Option ℝ} {k j : ℕ} (hj : j ≤ k) (h : f j = none) : Summation.rangeValue (some f) (Functions.addN.apply (some k) (some 1)) = none := by
  rw [add_some]
  refine if_neg fun a => ?_
  have := a j (mem_range.mpr (by omega))
  rw [h] at this
  exact absurd this (by simp)

open Classical in
private theorem any_start {S : Option (σ → Option ℝ)} {R : (σ → Option ℝ) → σ → Option ℝ} (hS : ∃ Q, S = some Q ∧ ∀ s, Q s = R Q s) {put : ℕ → ℕ → σ}
    {I : ℕ → Option ℝ} {W : ℕ → ℕ → Option ℝ} {G : ℕ → Option ℕ} (start : ∀ Q k, R Q (put 0 k) = I k)
    (step : ∀ Q n k, R Q (put (n+1) k) = Summation.rangeValue (some fun j => Value.mask (Functions.leN.apply (G j) (some k)) (Value.mul (Q (put n j)) (W k j))) (Functions.addN.apply (some k) (some 1)))
    (g : ℕ → ℝ) (s : ℕ) (hG : ∀ j, G j = some (j+s)) (hW : ∀ k j, j ≤ k → W k j = some (if s ≤ k-j then g (k-j-s) else 0)) :
    ∃ Q, S = some Q ∧ (∀ k, Q (put 0 k) = I k) ∧ ∀ total : ℕ → Option ℕ → Option ℝ, (∀ n d, total (n+1) (some d) = some (power g (n+1) d)) → ∀ (E : ℕ → ℕ → Option ℕ), (∀ n j, E n j = some (n*s+j)) → ∀ n k,
      Q (put (n+1) k) = Summation.rangeValue (some fun j => Value.mask (Functions.leN.apply (E (n+1) j) (some k)) (Value.mul (I j) (total (n+1) (Functions.subN.apply (some k) (E (n+1) j))))) (Functions.addN.apply (some k) (some 1)) := by
  obtain ⟨Q, hQ, h⟩ := hS
  have all : ∀ n k, Q (put n k) = if (follows I g s n k).1 then some (follows I g s n k).2 else none := by
    intro n
    induction n with
    | zero => intro k; rw [h, start]; show I k = _; cases e : I k <;> simp [follows, e]
    | succ n ih =>
      intro k
      rw [h, step]
      by_cases a : (follows I g s (n+1) k).1
      · rw [if_pos a]
        refine ranged _ k fun j hj => ?_
        rw [hG, le_some, hW k j hj]
        by_cases h1 : j + s ≤ k
        · rw [decide_eq_true h1, ih j, if_pos (a j h1), if_pos (by omega)]; rfl
        · rw [decide_eq_false h1, if_neg (by omega), mul_zero]; rfl
      · rw [if_neg a]
        have ⟨j, h1, h2⟩ : ∃ j, j + s ≤ k ∧ ¬(follows I g s n j).1 := by
          by_contra c
          exact a fun j h1 => by_contra fun h2 => c ⟨j, h1, h2⟩
        refine missing (j := j) (by omega) ?_
        show Value.mask (Functions.leN.apply (G j) (some k)) (Value.mul (Q (put n j)) (W k j)) = none
        rw [hG, le_some, decide_eq_true h1, ih j, if_neg h2]; rfl
  refine ⟨Q, hQ, fun k => (h _).trans (start _ k), fun total ht E hE n k => ?_⟩
  rw [all]
  by_cases a : (follows I g s (n+1) k).1
  · rw [if_pos a, follows_value]
    refine (ranged _ k fun j _ => ?_).symm
    rw [hE, le_some]
    by_cases h1 : (n+1)*s+j ≤ k
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ((follows_there I g s n k).mp a j h1)
      rw [decide_eq_true h1, sub_some h1, ht, if_pos h1, hv]; rfl
    · rw [decide_eq_false h1, if_neg h1]; rfl
  · rw [if_neg a]
    have ⟨j, h1, h2⟩ : ∃ j, (n+1)*s+j ≤ k ∧ I j = none := by
      by_contra c
      exact a ((follows_there I g s n k).mpr fun j h1 => Option.isSome_iff_ne_none.mpr fun h2 => c ⟨j, h1, h2⟩)
    refine (missing (j := j) (by omega) ?_).symm
    show Value.mask (Functions.leN.apply (E (n+1) j) (some k)) (Value.mul (I j) _) = none
    rw [hE, le_some, decide_eq_true h1, h2]; rfl

theorem geometric_any {I : ℕ → Option ℝ} (hS : ∃ Q, S = some Q ∧ ∀ s, Q s = R Q s) (start : ∀ Q k, R Q (put 0 k) = I k)
    (step : ∀ Q n k, R Q (put (n+1) k) = Summation.rangeValue (some fun j => Value.mask (Functions.leN.apply (G j) (some k)) (Value.mul (Q (put n j)) (W k j))) (Functions.addN.apply (some k) (some 1)))
    (tc : Binding.definedValue c = some true) (tq : Binding.definedValue q = some true) (hG : ∀ j, G j = some (j+s)) {E : ℕ → ℕ → Option ℕ} (hE : ∀ n r, some r = some r → E n r = some (n*s+r))
    (hW : ∀ k j : ℕ, Value.mask (Functions.leN.apply (some j) (some k)) (W k j) = Value.mask (Functions.leN.apply (G j) (some k)) (geometricStep c q (Functions.subN.apply (some k) (G j)))) :
    ∃ Q, S = some Q ∧ ∀ n k, Q (put n k) = Binding.conditionalValue (Value.not (Functions.nonzeroN.apply (some n))) (I k)
      (Summation.rangeValue (some fun j => Value.mask (Functions.leN.apply (E n j) (some k)) (Value.mul (I j) (geometricSum c q n (Functions.subN.apply (some k) (E n j))))) (Functions.addN.apply (some k) (some 1))) := by
  obtain ⟨c, rfl⟩ := there tc
  obtain ⟨q, rfl⟩ := there tq
  obtain ⟨Q, hQ, h0, h⟩ := any_start hS start step (fun d => c * q^d) s hG (weights hG (fun d => by rw [geometricStep, power_some]; rfl) hW)
  refine ⟨Q, hQ, fun n k => ?_⟩
  cases n with
  | zero =>
    rw [show Value.not (Functions.nonzeroN.apply (some 0)) = some true by simp [Function1.apply, Functions.nonzeroN, Value.not]]
    exact h0 k
  | succ n =>
    rw [show Value.not (Functions.nonzeroN.apply (some (n+1))) = some false by simp [Function1.apply, Functions.nonzeroN, Value.not]]
    exact h (geometricSum (some c) (some q)) (geometric_sum c q) E (fun n j => hE n j rfl) n k

theorem poisson_any {I : ℕ → Option ℝ} (hS : ∃ Q, S = some Q ∧ ∀ s, Q s = R Q s) (start : ∀ Q k, R Q (put 0 k) = I k)
    (step : ∀ Q n k, R Q (put (n+1) k) = Summation.rangeValue (some fun j => Value.mask (Functions.leN.apply (G j) (some k)) (Value.mul (Q (put n j)) (W k j))) (Functions.addN.apply (some k) (some 1)))
    (tc : Binding.definedValue c = some true) (tl : Binding.definedValue l = some true) (hG : ∀ j, G j = some (j+s)) {E : ℕ → ℕ → Option ℕ} (hE : ∀ n r, some r = some r → E n r = some (n*s+r))
    (hW : ∀ k j : ℕ, Value.mask (Functions.leN.apply (some j) (some k)) (W k j) = Value.mask (Functions.leN.apply (G j) (some k)) (poissonStep c l (Functions.subN.apply (some k) (G j)))) :
    ∃ Q, S = some Q ∧ ∀ n k, Q (put n k) = Binding.conditionalValue (Value.not (Functions.nonzeroN.apply (some n))) (I k)
      (Summation.rangeValue (some fun j => Value.mask (Functions.leN.apply (E n j) (some k)) (Value.mul (I j) (poissonSum c l n (Functions.subN.apply (some k) (E n j))))) (Functions.addN.apply (some k) (some 1))) := by
  obtain ⟨c, rfl⟩ := there tc
  obtain ⟨l, rfl⟩ := there tl
  obtain ⟨Q, hQ, h0, h⟩ := any_start hS start step (fun d => c * (l^d * ((d.factorial : ℝ))⁻¹)) s hG (weights hG (fun d => by rw [poissonStep, power_some, inverse_factorial]; rfl) hW)
  refine ⟨Q, hQ, fun n k => ?_⟩
  cases n with
  | zero =>
    rw [show Value.not (Functions.nonzeroN.apply (some 0)) = some true by simp [Function1.apply, Functions.nonzeroN, Value.not]]
    exact h0 k
  | succ n =>
    rw [show Value.not (Functions.nonzeroN.apply (some (n+1))) = some false by simp [Function1.apply, Functions.nonzeroN, Value.not]]
    exact h (poissonSum (some c) (some l)) (fun n d => poisson_sum c l (n+1) d) E (fun n j => hE n j rfl) n k

/-! ## By the steps

The sum over where the recursion starts as one over what the steps add. -/

private theorem finite_some {f : ℕ → Option ℝ} (t : Finset ℕ) (h : ∀ i ∈ t, (f i).isSome) : Summation.finite t f = some (∑ i ∈ t, (f i).getD 0) := if_pos h

/-- A sum over the start j, up to where r+j is k, is one over the rest d of k. -/
theorem turned {J T : Option ℕ → Option ℝ} {E : ℕ → Option ℕ} {F : Option ℕ} {r : ℕ} (hE : ∀ j, E j = some (r+j)) (hF : F = some r) (k : ℕ) :
    Summation.rangeValue (some fun j => Value.mask (Functions.leN.apply (E j) (some k)) (Value.mul (J (some j)) (T (Functions.subN.apply (some k) (E j))))) (Functions.addN.apply (some k) (some 1)) =
      Value.mask (Functions.leN.apply F (some k)) (Summation.rangeValue (some fun d => Value.mul (J (Functions.subN.apply (Functions.subN.apply (some k) F) (some d))) (T (some d)))
        (Functions.addN.apply (Functions.subN.apply (some k) F) (some 1))) := by
  subst hF
  rw [add_some, le_some]
  by_cases h : r ≤ k
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [decide_eq_true h, sub_some h, Nat.add_sub_cancel_left, add_some]
    show Summation.finite (range (r+m+1)) _ = Summation.finite (range (m+1)) _
    have at_ (j : ℕ) (hj : j ≤ m) : Value.mask (Functions.leN.apply (E j) (some (r+m))) (Value.mul (J (some j)) (T (Functions.subN.apply (some (r+m)) (E j)))) = Value.mul (J (some j)) (T (some (m-j))) := by
      rw [hE, le_some, decide_eq_true (show r+j ≤ r+m by omega), sub_some (show r+j ≤ r+m by omega), show r + m - (r+j) = m - j by omega]; rfl
    have past (j : ℕ) (hj : m < j) : Value.mask (Functions.leN.apply (E j) (some (r+m))) (Value.mul (J (some j)) (T (Functions.subN.apply (some (r+m)) (E j)))) = some 0 := by
      rw [hE, le_some, decide_eq_false (show ¬(r+j ≤ r+m) by omega)]; rfl
    have turn (d : ℕ) (hd : d ≤ m) : Functions.subN.apply (some m) (some d) = some (m-d) := sub_some hd
    by_cases a : ∀ j, j ≤ m → (Value.mul (J (some j)) (T (some (m-j)))).isSome
    · rw [finite_some, finite_some]
      · refine congrArg some ?_
        rw [← Finset.sum_subset (Finset.range_mono (show m+1 ≤ r+m+1 by omega)) fun j _ hj => by rw [past j (by simpa using hj)]; rfl,
          ← Finset.sum_range_reflect _ (m+1)]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd := Finset.mem_range.mp hd
        rw [at_ _ (by omega), turn d (by omega), show m + 1 - 1 - d = m - d by omega, show m - (m-d) = d by omega]
      · intro d hd
        have hd := Finset.mem_range.mp hd
        have := a (m-d) (by omega)
        rwa [show m - (m-d) = d by omega, ← turn d (by omega)] at this
      · intro j _
        by_cases hj : j ≤ m
        · rw [at_ j hj]; exact a j hj
        · rw [past j (by omega)]; rfl
    · have ⟨j, hj, h2⟩ : ∃ j, j ≤ m ∧ Value.mul (J (some j)) (T (some (m-j))) = none := by
        by_contra c
        exact a fun j hj => Option.isSome_iff_ne_none.mpr fun h2 => c ⟨j, hj, h2⟩
      rw [show Summation.finite (range (r+m+1)) _ = none from if_neg fun b => by
          have := b j (Finset.mem_range.mpr (by omega))
          rw [at_ j hj, h2] at this
          exact absurd this (by simp)]
      refine (if_neg fun b => ?_).symm
      have : (Value.mul (J (Functions.subN.apply (some m) (some (m-j)))) (T (some (m-j)))).isSome = true := b (m-j) (Finset.mem_range.mpr (by omega))
      rw [turn (m-j) (by omega), show m - (m-j) = j by omega, h2] at this
      exact absurd this (by simp)
  · rw [decide_eq_false h]
    show Summation.finite (range (k+1)) _ = some 0
    have gone (j : ℕ) : Value.mask (Functions.leN.apply (E j) (some k)) (Value.mul (J (some j)) (T (Functions.subN.apply (some k) (E j)))) = some 0 := by
      rw [hE, le_some, decide_eq_false (show ¬(r+j ≤ k) by omega)]; rfl
    rw [finite_some _ fun j _ => by rw [gone]; rfl]
    exact congrArg some (Finset.sum_eq_zero fun j _ => by rw [gone]; rfl)

/-- The test whether two naturals are equal, as rows write it. -/
theorem equal_test {K : Option ℕ} (k r : ℕ) (h : K = some r) :
    Value.not (Functions.nonzeroZ.apply (Functions.addZ.apply (Functions.castNZ.apply (some k)) (Functions.mulZ.apply (some (-1)) (Functions.castNZ.apply K)))) = some (decide (k = r)) := by
  subst h
  by_cases h : k = r
  · subst h; simp [Function1.apply, Function2.apply, Functions.nonzeroZ, Functions.addZ, Functions.mulZ, Functions.castNZ, Value.not]
  · have : (k : ℤ) + -(r : ℤ) ≠ 0 := fun e => h (by omega)
    simp [Function1.apply, Function2.apply, Functions.nonzeroZ, Functions.addZ, Functions.mulZ, Functions.castNZ, Value.not, h, this]

theorem equal_test_turned {K : Option ℕ} (k r : ℕ) (h : K = some r) :
    Value.not (Functions.nonzeroZ.apply (Functions.addZ.apply (Functions.castNZ.apply K) (Functions.mulZ.apply (some (-1)) (Functions.castNZ.apply (some k))))) = some (decide (k = r)) := by
  subst h
  by_cases h : k = r
  · subst h; simp [Function1.apply, Function2.apply, Functions.nonzeroZ, Functions.addZ, Functions.mulZ, Functions.castNZ, Value.not]
  · have : (r : ℤ) + -(k : ℤ) ≠ 0 := fun e => h (by omega)
    simp [Function1.apply, Function2.apply, Functions.nonzeroZ, Functions.addZ, Functions.mulZ, Functions.castNZ, Value.not, h, this]

/-- The recursion as a function that has these values. -/
theorem by_values (cover : ∀ s, ∃ n k, s = put n k) {F : ℕ → ℕ → Option ℝ} (h : ∃ Q, S = some Q ∧ ∀ n k, Q (put n k) = F n k)
    {V : σ → Option ℝ} (hV : ∀ n k, V (put n k) = F n k) : S = some V := by
  obtain ⟨Q, rfl, h⟩ := h
  exact congrArg some (funext fun s => by obtain ⟨n, k, rfl⟩ := cover s; rw [h, hV])

theorem cover (s : Fin 2 → ℕ) : ∃ n k, s = Accumulate.vectorState n k := ⟨_, _, (Accumulate.vector_state s).symm⟩
theorem cover_swapped (s : Fin 2 → ℕ) : ∃ n k, s = Accumulate.vectorState k n := ⟨_, _, (Accumulate.vector_state s).symm⟩
end QSym.Recursion.Steps
