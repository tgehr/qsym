import QSym.AxiomCheck
import QSym.SummationFactorial
import Mathlib.Analysis.SpecialFunctions.Integrals

/-! First passage with uniform increments, in units of the step width.
The state is the gap to the stopping boundary. Only a finite number of
positive parts can contribute on a given half-line, at *every* depth. -/
noncomputable section
namespace QSym.Distribution.UniformExit
open Set MeasureTheory Nat

/-- The strict cut matters at degree zero, including the initial state. -/
def cell (n k : ℕ) : ℝ → ℝ :=
  (Ioi (k : ℝ)).indicator (fun x => (x-k)^n / n !)

theorem cell_zero {n k : ℕ} {x : ℝ} (h : x ≤ k) : cell n k x = 0 :=
  indicator_of_not_mem (not_lt.mpr h) _

theorem cell_above {n k : ℕ} {x : ℝ} (h : (k : ℝ) < x) : cell n k x = (x-k)^n / n ! :=
  indicator_of_mem h _

theorem cell_integrable (n k : ℕ) {a b : ℝ} (h : a ≤ b) :
    IntervalIntegrable (cell n k) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h]
  exact ((show Continuous (fun x : ℝ => (x-k)^n / n !) by fun_prop).continuousOn.integrableOn_Icc.mono_set
    Ioc_subset_Icc_self).indicator measurableSet_Ioi

theorem integral_cell (n k : ℕ) {a b : ℝ} (h : a ≤ b) :
    (∫ x in a..b, cell n k x) = cell (n+1) k b - cell (n+1) k a := by
  rw [intervalIntegral.integral_of_le h]
  unfold cell
  rw [setIntegral_indicator measurableSet_Ioi, Ioc_inter_Ioi]
  by_cases hb : b ≤ (k : ℝ)
  · rw [Ioc_eq_empty_of_le (hb.trans (le_max_right _ _)), setIntegral_empty,
      indicator_of_not_mem (s := Ioi (k : ℝ)) (not_lt.mpr hb), indicator_of_not_mem (s := Ioi (k : ℝ)) (not_lt.mpr (h.trans hb)), sub_zero]
  rw [← intervalIntegral.integral_of_le (max_le h (le_of_not_ge hb)),
      intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_right (fun u : ℝ => u^n),
      integral_pow, indicator_of_mem (s := Ioi (k : ℝ)) (lt_of_not_ge hb)]
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  by_cases ha : a ≤ (k : ℝ)
  · rw [max_eq_right ha, indicator_of_not_mem (s := Ioi (k : ℝ)) (not_lt.mpr ha), sub_self, zero_pow (Nat.succ_ne_zero _)]
    rw [sub_zero, sub_zero, div_div]
  · rw [max_eq_left (le_of_not_ge ha), indicator_of_mem (s := Ioi (k : ℝ)) (lt_of_not_ge ha)]
    rw [div_div]
    ring

private def coeff (n k : ℕ) : ℝ := (-1)^k * (n.choose k : ℝ)

/-- Probability of still having a positive gap after n steps, for x ≤ K+1. -/
def tail (K n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (K+1), coeff n k * cell n k x

theorem tail_initial (K : ℕ) (x : ℝ) : tail K 0 x = if 0 < x then 1 else 0 := by
  rw [tail, Finset.sum_range_succ']
  have h (k : ℕ) : coeff 0 (k+1) = 0 := by simp [coeff, choose_eq_zero_of_lt]
  by_cases hx : 0 < x <;> simp [h, coeff, cell, indicator, hx, choose_eq_zero_of_lt]

theorem tail_integrable (K n : ℕ) {a b : ℝ} (h : a ≤ b) :
    IntervalIntegrable (tail K n) volume a b := by
  have e := IntervalIntegrable.sum (Finset.range (K+1)) (fun k _ =>
    (cell_integrable n k h).const_mul (coeff n k))
  convert e using 1
  funext x
  simp [tail]

private theorem cell_translate (n k : ℕ) (x : ℝ) : cell n k (x-1) = cell n (k+1) x := by
  by_cases h : x - 1 ≤ (k : ℝ)
  · rw [cell_zero h, cell_zero (by push_cast; linarith : x ≤ ((k+1 : ℕ) : ℝ))]
  · rw [cell_above (lt_of_not_ge h), cell_above (by push_cast; linarith : ((k+1 : ℕ) : ℝ) < x)]
    push_cast
    rw [show x - 1 - k = x - (k + 1) by ring]

private theorem coeff_step (n k : ℕ) :
    coeff (n+1) (k+1) = coeff n (k+1) - coeff n k := by
  simp only [coeff, choose_succ_succ, Nat.cast_add, pow_succ]
  ring

/-- Convolution by one more draw. The truncation in k is uniform in n. -/
theorem integral_tail (K n : ℕ) {x : ℝ} (hx : x ≤ K+1) :
    (∫ y in (x-1)..x, tail K n y) = tail K (n+1) x := by
  have h : x-1 ≤ x := by linarith
  unfold tail
  rw [intervalIntegral.integral_finset_sum (fun k _ => (cell_integrable n k h).const_mul (coeff n k))]
  simp_rw [intervalIntegral.integral_const_mul, integral_cell n _ h, cell_translate, mul_sub]
  rw [Finset.sum_sub_distrib, Finset.sum_range_succ' (fun k => coeff n k * cell (n+1) k x),
      Finset.sum_range_succ (fun k => coeff n k * cell (n+1) (k+1) x),
      Finset.sum_range_succ' (fun k => coeff (n+1) k * cell (n+1) k x)]
  have e : x ≤ ((K+1 : ℕ) : ℝ) := by simpa using hx
  simp_rw [cell_zero e, coeff_step, sub_mul, Finset.sum_sub_distrib]
  rw [show coeff (n+1) 0 = coeff n 0 by simp [coeff]]
  ring

/-- The coefficient of the exit at exactly n draws. -/
def exitAt (K : ℕ) : ℕ → ℝ → ℝ
  | 0 => fun x => 1 - tail K 0 x
  | n+1 => fun x => tail K n x - tail K (n+1) x

theorem tail_nonpos (K n : ℕ) {x : ℝ} (hx : x ≤ 0) : tail K n x = 0 := by
  apply Finset.sum_eq_zero
  intro k _
  rw [cell_zero (hx.trans (Nat.cast_nonneg k)), mul_zero]

theorem exit_nonpos (K n : ℕ) {x : ℝ} (hx : x ≤ 0) :
    exitAt K n x = if n = 0 then 1 else 0 := by
  cases n <;> simp [exitAt, tail_nonpos _ _ hx]

theorem exit_integrable (K n : ℕ) {a b : ℝ} (h : a ≤ b) :
    IntervalIntegrable (exitAt K n) volume a b := by
  cases n with
  | zero => exact intervalIntegrable_const.sub (tail_integrable K 0 h)
  | succ n => exact (tail_integrable K n h).sub (tail_integrable K (n+1) h)

theorem integral_exit (K n : ℕ) {x : ℝ} (hx : x ≤ K+1) (pos : 0 < x) :
    (∫ y in (x-1)..x, exitAt K n y) = exitAt K (n+1) x := by
  have h : x-1 ≤ x := by linarith
  cases n with
  | zero =>
    simp only [exitAt, intervalIntegral.integral_sub intervalIntegrable_const (tail_integrable K 0 h),
      intervalIntegral.integral_const, integral_tail K _ hx, tail_initial K x, if_pos pos, smul_eq_mul]
    ring
  | succ n =>
    simp only [exitAt, intervalIntegral.integral_sub (tail_integrable K n h)
      (tail_integrable K (n+1) h), integral_tail K _ hx]

/-- A finite expression even when the stopping time is unbounded. -/
def mean (K : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (K+1), (-1 : ℝ)^k * (cell k k x * Real.exp (x-k))

private theorem series (x : ℝ) (k : ℕ) :
    HasSum (fun n => coeff n k * cell n k x) ((-1 : ℝ)^k * (cell k k x * Real.exp (x-k))) := by
  by_cases hx : x ≤ (k : ℝ)
  · simpa [cell_zero hx] using (hasSum_zero (α := ℝ) (β := ℕ))
  · simp_rw [cell_above (lt_of_not_ge hx), coeff, mul_assoc]
    simpa only [div_eq_mul_inv, mul_assoc] using
      (GeometricMoments.Newton.choose_series (x-k) k).mul_left ((-1 : ℝ)^k)

theorem tail_sum (K : ℕ) (x : ℝ) : HasSum (fun n => tail K n x) (mean K x) :=
  hasSum_sum (fun k _ => series x k)

theorem exit_nonneg (K n : ℕ) {x : ℝ} (hx : x ≤ K+1) : 0 ≤ exitAt K n x := by
  induction n generalizing x with
  | zero =>
    simp only [exitAt, tail_initial]
    split <;> norm_num
  | succ n ih =>
    by_cases pos : 0 < x
    · rw [← integral_exit K n hx pos]
      exact intervalIntegral.integral_nonneg (by linarith) (fun _ hy => ih (hy.2.trans hx))
    · simp [exit_nonpos K _ (le_of_not_gt pos)]

theorem exit_mass (K : ℕ) (x : ℝ) : HasSum (fun n => exitAt K n x) 1 := by
  have h := tail_sum K x
  apply (hasSum_nat_add_iff' 1).mp
  simpa [exitAt] using h.sub ((hasSum_nat_add_iff' 1).mpr h)

private theorem mul_choose (n k : ℕ) :
    (n : ℝ) * n.choose k = k * (n.choose k : ℝ) + (k+1) * (n.choose (k+1) : ℝ) := by
  by_cases h : k ≤ n
  · have e : (n.choose (k+1) : ℝ) * (k+1) = n.choose k * ((n : ℝ)-k) := by
      exact_mod_cast Nat.choose_succ_right_eq n k
    linarith
  · simp [choose_eq_zero_of_lt (show n < k by omega), choose_eq_zero_of_lt (show n < k+1 by omega)]

private theorem weighted (x : ℝ) (k : ℕ) :
    Summable (fun n : ℕ => (n : ℝ) * (coeff n k * cell n k x)) := by
  by_cases hx : x ≤ (k : ℝ)
  · simp only [cell_zero hx, mul_zero]; exact summable_zero
  · have hs := fun j => (GeometricMoments.Newton.choose_series (x-k) j).summable
    apply (((hs k).mul_left (k : ℝ)).add ((hs (k+1)).mul_left ((k : ℝ)+1))).mul_left ((-1 : ℝ)^k) |>.congr
    intro n
    rw [cell_above (lt_of_not_ge hx), coeff, div_eq_mul_inv]
    linear_combination -((-1 : ℝ)^k * (x-k)^n * (n ! : ℝ)⁻¹) * mul_choose n k

theorem exit_mean (K : ℕ) (x : ℝ) : HasSum (fun n : ℕ => (n : ℝ) * exitAt K n x) (mean K x) := by
  have w : Summable (fun n : ℕ => (n : ℝ) * tail K n x) := by
    simp_rw [tail, Finset.mul_sum]
    exact summable_sum fun k _ => weighted x k
  have h := ((tail_sum K x).add w.hasSum).sub ((hasSum_nat_add_iff' 1).mpr w.hasSum)
  apply (hasSum_nat_add_iff' 1).mp
  convert h using 1
  · funext n
    rw [exitAt]
    push_cast
    ring
  · simp

theorem exit_affine (K : ℕ) (x a b : ℝ) :
    HasSum (fun n => exitAt K n x * (a+b*n)) (a+b*mean K x) := by
  simpa only [mul_one, add_mul, mul_add, mul_comm, mul_left_comm, mul_assoc] using
    ((exit_mass K x).mul_left a).add ((exit_mean K x).mul_left b)

#qsym_check_axioms integral_exit
#qsym_check_axioms exit_nonneg
#qsym_check_axioms exit_mass
#qsym_check_axioms exit_affine
end QSym.Distribution.UniformExit
