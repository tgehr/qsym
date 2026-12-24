import QSym.RawObservation

/-! Cumulative probabilities on arithmetic progressions, by the sums of the
first weights. Only the value of these sums at zero and their first difference
are checked, however they were found. -/
noncomputable section
namespace QSym.Distribution.Counting

def lowerRay (a k : ℝ) (partialSum : ℕ → ℝ) (t : ℝ) : ℝ :=
  if t < a then 0 else partialSum (⌊(t-a)/k⌋₊ + 1)

/-- `S n` is the sum of the first `n` weights. -/
def Accumulates (S w : ℕ → ℝ) : Prop := S 0 = 0 ∧ ∀ n, S (n+1) = S n + w n

theorem Accumulates.eq {S w : ℕ → ℝ} (h : Accumulates S w) (n : ℕ) : ∑ i ∈ Finset.range n, w i = S n := by
  induction n with
  | zero => rw [Finset.sum_range_zero, h.1]
  | succ n ih => rw [Finset.sum_range_succ, ih, h.2]

theorem ray {S w : ℕ → ℝ} (h : Accumulates S w) (a k t : ℝ) (hk : 0 < k) :
    HasSum (fun i : ℕ => w i * if a + k*i ≤ t then 1 else 0) (lowerRay a k S t) := by
  unfold lowerRay
  split
  next ht =>
    have miss (i : ℕ) : ¬ a+k*i ≤ t := not_le.mpr (ht.trans_le (le_add_of_nonneg_right (by positivity)))
    simpa only [miss, if_false, mul_zero] using hasSum_zero
  next ht =>
    have nonneg : 0 ≤ (t-a)/k := div_nonneg (sub_nonneg.mpr (le_of_not_gt ht)) hk.le
    have inside (i : ℕ) : a+k*i ≤ t ↔ i ∈ Finset.range (⌊(t-a)/k⌋₊ + 1) := by
      rw [Finset.mem_range, Nat.lt_succ_iff, Nat.le_floor_iff nonneg, le_div_iff₀ hk, mul_comm (i:ℝ)]
      constructor <;> intro h <;> linarith
    rw [← h.eq, Finset.sum_congr rfl fun i hi => show w i = w i * if a + k*i ≤ t then 1 else 0 by rw [if_pos ((inside i).2 hi), mul_one]]
    exact hasSum_sum_of_ne_finset_zero fun i hi => by rw [if_neg (mt (inside i).1 hi), mul_zero]

end QSym.Distribution.Counting
