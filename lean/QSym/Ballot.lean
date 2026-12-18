import QSym.IndependentProduct
import Mathlib.Data.Nat.Choose.Basic

/-! Killed walks on the nonnegative integers. The endpoint distribution
is a difference of two binomial counts, with direction weights determined
by the initial and final heights. -/
noncomputable section
namespace QSym.Distribution.Ballot
open IndependentProduct

/-- Crossing below zero kills the path, even if a later suffix could
have taken the counter back up. -/
def step : Option ℕ → Bool → Option ℕ
  | none, _ => none
  | some i, true => some (i+1)
  | some 0, false => none
  | some (i+1), false => some i

def accept (k : ℕ) (s : Option ℕ) : Bool := decide (s = some k)

/-- Mass of nonnegative paths of length n from height i to height k.
The second binomial counts paths reflected up to the first visit to -1. -/
def probability (n i k : ℕ) (q p : ℝ) : ℝ :=
  if (n+i+k)%2 = 0 ∧ i ≤ n+k ∧ k ≤ n+i then
    ((n.choose ((n+k-i)/2) : ℝ) - n.choose ((n+k+i)/2+1)) *
      q^((n+i-k)/2) * p^((n+k-i)/2)
  else 0

def balanced (n : ℕ) (q p : ℝ) : ℝ :=
  if n%2 = 0 then
    (n.choose (n/2) : ℝ) / (↑(n/2 : ℕ)+1) * (q*p)^(n/2)
  else 0

theorem probability_balanced (n : ℕ) (q p : ℝ) :
    probability n 0 0 q p = balanced n q p := by
  simp only [probability, balanced, Nat.add_zero, Nat.sub_zero,
    Nat.zero_le, and_true, mul_pow]
  split
  · next h =>
    have hc := Nat.choose_succ_right_eq n (n/2)
    rw [show n - n/2 = n/2 by omega] at hc
    have hc' : (n.choose (n/2 + 1) : ℝ) * (↑(n/2 : ℕ) + 1) =
        (n.choose (n/2) : ℝ) * ↑(n/2 : ℕ) := by exact_mod_cast hc
    have eq : (n.choose (n/2) : ℝ) - n.choose (n/2+1) =
        (n.choose (n/2) : ℝ) / (↑(n/2 : ℕ) + 1) := by
      apply (eq_div_iff (by positivity)).2
      rw [sub_mul, hc']
      ring
    rw [eq, mul_assoc]
  · rfl

-- Extend Pascal's triangle by zero at both sides. A signed coordinate
-- lets the reflected and the unreflected walks share the same boundary
-- argument, without a division by either branch weight.
private def column (n : ℕ) (u : ℤ) : ℝ :=
  if 0 ≤ u then (n.choose u.toNat : ℝ) else 0

private theorem above {n : ℕ} {u : ℤ} (h : (n:ℤ) < u) :
    column n u = 0 := by
  simp [column, Nat.choose_eq_zero_of_lt (show n < u.toNat by omega)]

private theorem pascal (n : ℕ) (u : ℤ) :
    column (n+1) u = column n u + column n (u-1) := by
  rcases lt_trichotomy u 0 with h|h|h
  · simp [column, not_le.mpr h, show ¬(1:ℤ) ≤ u by omega]
  · subst u
    simp [column]
  · simp only [column, if_pos (by omega : 0 ≤ u), if_pos (by omega : 0 ≤ u-1)]
    rw [Nat.choose_succ_left _ _ (by omega), show (u-1).toNat = u.toNat - 1 by omega]
    push_cast
    ring

private def paths (n : ℕ) (i u : ℤ) : ℝ :=
  column n u - column n (u+i+1)

private theorem paths_succ (n : ℕ) (i u : ℤ) :
    paths (n+1) i u = paths n (i-1) u + paths n (i+1) (u-1) := by
  unfold paths
  rw [pascal, pascal, show u+(i-1)+1 = u+i+1-1 by omega,
      show u-1+(i+1)+1 = u+i+1 by omega]
  ring

private def weighted (n : ℕ) (i u : ℤ) (q p : ℝ) : ℝ :=
  paths n i u * q^((n:ℤ)-u).toNat * p^u.toNat

private theorem weighted_succ (n k : ℕ) (i u : ℤ) (q p : ℝ)
    (hi : 0 ≤ i) (h : 2*u+i = (n:ℤ)+1+k) :
    weighted (n+1) i u q p =
      q * weighted n (i-1) u q p + p * weighted n (i+1) (u-1) q p := by
  unfold weighted
  rw [paths_succ, add_mul, add_mul]
  push_cast
  congr 1
  · by_cases hu : u ≤ n
    · rw [show ((n:ℤ)+1-u).toNat = ((n:ℤ)-u).toNat + 1 by omega, pow_succ]
      ring
    · have dead : paths n (i-1) u = 0 := by
        unfold paths
        rw [above (by omega), above (by omega), sub_zero]
      simp [dead]
  · by_cases hu : 0 < u
    · rw [show (n:ℤ)+1-u = n-(u-1) by omega,
          show u.toNat = (u-1).toNat + 1 by omega, pow_succ]
      ring
    · have dead : paths n (i+1) (u-1) = 0 := by
        unfold paths
        rw [above (show (n:ℤ) < u-1+(i+1)+1 by omega)]
        simp [column, show ¬(1:ℤ) ≤ u by omega]
      simp [dead]

private def value (n : ℕ) (i : ℤ) (k : ℕ) (q p : ℝ) : ℝ :=
  if ((n:ℤ)+i+k)%2 = 0 then
    weighted n i (((n:ℤ)+k-i)/2) q p
  else 0

private theorem value_succ (n k : ℕ) (i : ℤ) (q p : ℝ) (hi : 0 ≤ i) :
    value (n+1) i k q p = q * value n (i-1) k q p + p * value n (i+1) k q p := by
  unfold value
  push_cast
  by_cases h : ((n:ℤ)+1+i+k)%2 = 0
  · rw [if_pos h, if_pos (by omega), if_pos (by omega)]
    rw [show ((n:ℤ)+k-(i-1))/2 = (n+1+k-i)/2 by omega,
      show ((n:ℤ)+k-(i+1))/2 = (n+1+k-i)/2-1 by omega]
    exact weighted_succ n k _ _ q p hi (by omega)
  · rw [if_neg h, if_neg (by omega), if_neg (by omega)]
    ring

private theorem value_killed (n k : ℕ) (q p : ℝ) :
    value n (-1) k q p = 0 := by
  simp [value, weighted, paths]

private theorem value_eq (n i k : ℕ) (q p : ℝ) :
    value n i k q p = probability n i k q p := by
  unfold probability value
  by_cases h : ((n:ℤ)+i+k)%2 = 0
  · rw [if_pos h]
    by_cases hi : i ≤ n+k
    · by_cases hk : k ≤ n+i
      · rw [if_pos (by omega)]
        unfold weighted paths column
        rw [if_pos (by omega), if_pos (by omega)]
        congr 1
        · congr 1
          · congr 2 <;> congr 1 <;> omega
          · congr 1
            omega
        · congr 1
          omega
      · rw [if_neg (by omega)]
        unfold weighted paths
        rw [above (by omega), above (by omega)]
        ring
    · rw [if_neg (by omega)]
      unfold weighted paths
      rw [above (show (n:ℤ) < ((n:ℤ)+k-i)/2+i+1 by omega)]
      unfold column
      rw [if_neg (by omega)]
      ring
  · rw [if_neg h, if_neg (by omega)]

private theorem value_zero (i k : ℕ) (q p : ℝ) :
    value 0 i k q p = if i = k then 1 else 0 := by
  rw [value_eq, probability]
  by_cases h : i = k
  · subst k
    rw [if_pos (by omega), if_pos rfl]
    simp [Nat.choose_eq_zero_of_lt]
  · rw [if_neg (by omega), if_neg h]

private def height : Option ℕ → ℤ
  | none => -1
  | some i => i

private theorem finish_zero (s : Option ℕ) (k : ℕ) (q p : ℝ) :
    value 0 (height s) k q p = if accept k s then 1 else 0 := by
  cases s <;> simp [height, value_killed, value_zero, accept]

private theorem advance (s : Option ℕ) (n k : ℕ) (q p : ℝ) :
    value (n+1) (height s) k q p =
      q * value n (height (step s false)) k q p +
      p * value n (height (step s true)) k q p := by
  cases s with
  | none => simp [step, height, value_killed]
  | some i =>
    rw [height, value_succ _ _ _ _ _ (by omega)]
    cases i <;> simp [step, height]

/-- A backward recurrence for an observer gives the whole binary law.
No bound on the size of the state space is required. -/
theorem binary_law {S : Type} (n : ℕ) (q p : ℝ) (step : S → Bool → S)
    (test : S → Bool) (s : S) (f : ℕ → S → ℝ)
    (sum : q+p=1) (base : ∀ s, f 0 s = if test s then 1 else 0)
    (rec : ∀ n s, f (n+1) s = q * f n (step s false) + p * f n (step s true)) :
    TotalEq (product n q p false true (fun xs => test (xs.foldl step s)))
      (some (two (1 - f n s) (f n s) false true)) := by
  intro t
  have go (m : ℕ) (xs : List Bool) :
      integrate (tree q p false true (fun ys => test (ys.foldl step s)) m xs)
        (fun y => some (t y)) =
        some ((1 - f m (xs.foldl step s)) * t false +
          f m (xs.foldl step s) * t true) := by
    induction m generalizing xs with
    | zero =>
      rw [base]
      cases h : test (xs.foldl step s) <;> simp [tree, integrate, h]
    | succ m ih =>
      simp only [tree, integrate, ih, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Value.add, Value.mul, Option.some_bind, rec]
      congr 1
      linear_combination (t false) * sum
  rw [product_eq]
  exact go n []

theorem law (n i k : ℕ) (q p : ℝ) (sum : q+p=1) :
    TotalEq (product n q p false true (fun xs => accept k (xs.foldl step (some i))))
      (some (two (1 - probability n i k q p) (probability n i k q p) false true)) := by
  rw [← value_eq]
  exact binary_law n q p step (accept k) (some i) (fun m s => value m (height s) k q p)
    sum (fun s => finish_zero s k q p) (fun m s => advance s m k q p)

theorem law_flip (n i k : ℕ) (q p : ℝ) (sum : q+p=1) :
    TotalEq (product n q p false true (fun xs => accept k (xs.foldl (fun s b => step s (!b)) (some i))))
      (some (two (1 - probability n i k p q) (probability n i k p q) false true)) := by
  rw [← value_eq]
  exact binary_law n q p (fun s b => step s (!b)) (accept k) (some i)
    (fun m s => value m (height s) k p q) sum (fun s => finish_zero s k p q)
    (fun m s => (advance s m k p q).trans (add_comm _ _))

#qsym_check_axioms probability_balanced
#qsym_check_axioms binary_law
#qsym_check_axioms law
#qsym_check_axioms law_flip

/-- Survival above the lower barrier with unbiased steps. -/
def survive (n : ℕ) : ℝ := (n.choose (n/2) : ℝ) / 2^n

-- At initial height i the surviving walks are counted by the i+1
-- central columns of Pascal's triangle. Expanding Pascal's rule and
-- moving one end column to the other sum yields the two child counts.
private def band (n : ℕ) (u : ℤ) (width : ℕ) : ℝ :=
  ∑ j ∈ Finset.range width, column n (u + j)

private theorem band_succ (n i : ℕ) (u : ℤ) :
    band (n+1) u (i+1) = band n u i + band n (u-1) (i+2) := by
  have h (j : ℕ) : u + j - 1 = u - 1 + j := by omega
  unfold band
  simp only [pascal, h, Finset.sum_add_distrib]
  rw [Finset.sum_range_succ _ i, Finset.sum_range_succ _ (i+1)]
  rw [show u - 1 + ((i+1 : ℕ):ℤ) = u+i by omega]
  ring

private def survival (n : ℕ) (i : ℤ) : ℝ :=
  band n (((n:ℤ)-i)/2) (i+1).toNat / 2^n

private theorem survival_base (s : Option ℕ) :
    survival 0 (height s) = if s.isSome then 1 else 0 := by
  cases s with
  | none => simp [height, survival, band]
  | some i =>
    simp only [height, survival, band, Nat.cast_zero, zero_sub, pow_zero, div_one,
      Option.isSome_some, if_true]
    let u := (-(i : ℤ))/2
    have hu : 0 ≤ -u ∧ -u ≤ i := by unfold u; omega
    rw [Finset.sum_eq_single (-u).toNat]
    · rw [show (-(i : ℤ))/2 + ((-u).toNat:ℤ) = 0 by change u + _ = 0; omega]
      simp [column]
    · intro b _ hb
      change column 0 (u + b) = 0
      by_cases hh : u + b < 0
      · exact if_neg (by omega)
      · exact above (by omega)
    · simp [Finset.mem_range]
      omega

private theorem survival_step (n : ℕ) (s : Option ℕ) :
    survival (n+1) (height s) =
      1/2 * survival n (height (step s false)) +
      1/2 * survival n (height (step s true)) := by
  cases s with
  | none => simp [height, survival, band, step]
  | some i =>
    have down : height (step (some i) false) = (i:ℤ)-1 := by cases i <;> simp [step, height]
    rw [down, height, step, height]
    unfold survival
    push_cast
    have shift : ((n:ℤ)-(i-1))/2 = (n+1-i)/2 := by omega
    have shift' : ((n:ℤ)-(i+1))/2 = (n+1-i)/2-1 := by omega
    rw [show ((i:ℤ)+1).toNat = i+1 by omega, band_succ,
      shift, shift', show ((i:ℤ)-1+1).toNat = i by omega,
      show ((i:ℤ)+1+1).toNat = i+2 by omega, pow_succ]
    ring

private theorem survival_eq (n : ℕ) : survival n 0 = survive n := by
  simp [survival, survive, band, column, show (0:ℤ) ≤ n / 2 by omega,
    show ((n:ℤ) / 2).toNat = n/2 by omega]

theorem law_survive (n : ℕ) :
    TotalEq (product n (1/2) (1/2) false true (fun xs => (xs.foldl step (some 0)).isSome))
      (some (two (1 - survive n) (survive n) false true)) := by
  rw [← survival_eq]
  exact binary_law n (1/2) (1/2) step Option.isSome (some 0)
    (fun m s => survival m (height s)) (by norm_num) survival_base survival_step

theorem law_survive_flip (n : ℕ) :
    TotalEq (product n (1/2) (1/2) false true
        (fun xs => (xs.foldl (fun s b => step s (!b)) (some 0)).isSome))
      (some (two (1 - survive n) (survive n) false true)) := by
  rw [← survival_eq]
  exact binary_law n (1/2) (1/2) (fun s b => step s (!b)) Option.isSome (some 0)
    (fun m s => survival m (height s)) (by norm_num) survival_base
    (fun m s => (survival_step m s).trans (add_comm _ _))

#qsym_check_axioms law_survive
#qsym_check_axioms law_survive_flip
end QSym.Distribution.Ballot
