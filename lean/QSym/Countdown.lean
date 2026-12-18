import QSym.AxiomCheck
import Mathlib.Data.Nat.Basic

/-! The number of recursive calls before an index first falls below a
cutoff. The size of the step may be smaller than the cutoff. -/
namespace QSym.Countdown

def height (d k n : ℕ) := if k ≤ n then (n-k)/d + 1 else 0

theorem stop (d k n : ℕ) (hn : n < k) : height d k n = 0 := by
  simp [height, Nat.not_le_of_lt hn]

theorem step (d k n : ℕ) (hd : 0 < d) (hk : d ≤ k) (hn : k ≤ n) :
    height d k n = height d k (n-d) + 1 := by
  rw [height, if_pos hn]
  by_cases h : k ≤ n-d
  · rw [height, if_pos h]
    have he : (n-k)/d = (n-d-k)/d + 1 := by
      conv => lhs; rw [show n-k = n-d-k+d by omega, Nat.add_div_right _ hd]
    rw [he]
  · rw [stop _ _ _ (by omega), Nat.div_eq_of_lt (by omega : n-k < d)]

theorem exactCut (d n : ℕ) (hd : 0 < d) : height d d n = n/d := by
  by_cases h : d ≤ n
  · rw [height, if_pos h, ← Nat.add_div_right _ hd, Nat.sub_add_cancel h]
  · rw [stop _ _ _ (by omega), Nat.div_eq_of_lt (by omega : n < d)]

theorem bound (d k n : ℕ) (_hd : 0 < d) (hk : d ≤ k) : d * height d k n ≤ n := by
  by_cases h : k ≤ n
  · rw [height, if_pos h, Nat.mul_add, Nat.mul_one]
    have hq := Nat.mul_div_le (n-k) d
    omega
  · simp [height, h]

#qsym_check_axioms step
#qsym_check_axioms bound
end QSym.Countdown
