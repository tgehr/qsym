import QSym.Collected

/-!
A binary affine walk takes either the step x ↦ m*x or the step x ↦ m*x+b.
The formulas below are equalities on arbitrary tests of the terminal state.
There is no division by either branch weight, so degenerate walks are included.
-/

namespace QSym.Distribution.BinaryWalk

noncomputable def moments (s m b : ℕ) (p : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, t => t s
  | i+1, t => moments s m b p i (fun x => (1-p)*t (m*x) + p*t (m*x+b))

-- Shift the second contribution by one position. Its last term becomes the
-- new endpoint. The first contribution vanishes at that position.
private theorem shift (n : ℕ) (u v w : ℕ → ℝ)
    (first : u 0 = w 0) (last : u (n+1) = 0)
    (step : ∀ k, u (k+1) + v k = w (k+1)) :
    (∑ k ∈ Finset.range (n+1), (u k + v k)) = ∑ k ∈ Finset.range (n+1+1), w k := by
  have h := Finset.sum_range_succ' u (n+1)
  rw [Finset.sum_range_succ, last, add_zero] at h
  rw [Finset.sum_add_distrib, h, add_right_comm, ← Finset.sum_add_distrib,
    Finset.sum_range_succ' w (n+1), first]
  simp only [step]

/-- For unit multiplier the terminal state depends only on the number of
second branches. Pascal's identity combines the two incoming weights. -/
theorem count (s b : ℕ) (p : ℝ) (n : ℕ) (t : ℕ → ℝ) :
    moments s 1 b p n t =
      ∑ k ∈ Finset.range (n+1), (n.choose k : ℝ)*p^k*(1-p)^(n-k)*t (s+b*k) := by
  induction n generalizing t with
  | zero => simp [moments]
  | succ n ih =>
    rw [moments, ih]
    simp only [one_mul, mul_add]
    apply shift
    · simp [pow_succ]
      ring
    · simp
    · intro k
      rw [Nat.choose_succ_succ', Nat.cast_add, Nat.succ_sub_succ,
        pow_succ p, Nat.mul_succ]
      by_cases h : k < n
      · rw [show n-k = n-(k+1)+1 by omega, pow_succ (1-p)]
        ring
      · rw [Nat.choose_eq_zero_of_lt (show n < k+1 by omega), Nat.cast_zero]
        ring

/-- Number of set bits. Leading zeroes contribute no weight to this count. -/
def ones (k : ℕ) : ℕ := if k = 0 then 0 else ones (k/2) + k%2
termination_by k
decreasing_by omega

theorem ones_zero : ones 0 = 0 := by rw [ones]; rfl

theorem ones_even (k : ℕ) : ones (2*k) = ones k := by
  rw [ones]
  split
  · rw [show k = 0 by omega, ones_zero]
  · rw [show 2*k/2 = k by omega, show 2*k%2 = 0 by omega, Nat.add_zero]

theorem ones_odd (k : ℕ) : ones (2*k+1) = ones k + 1 := by
  rw [ones, if_neg (by omega), show (2*k+1)/2 = k by omega,
    show (2*k+1)%2 = 1 by omega]

theorem ones_le {n k : ℕ} (h : k < 2^n) : ones k ≤ n := by
  induction n generalizing k with
  | zero =>
    rw [pow_zero] at h
    rw [show k=0 by omega, ones_zero]
  | succ n ih =>
    rw [pow_succ] at h
    have hh := ih (k := k/2) (by omega)
    rw [ones]
    split <;> omega

private theorem pairs (f : ℕ → ℝ) (m : ℕ) :
    (∑ k ∈ Finset.range (2*m), f k) =
      ∑ k ∈ Finset.range m, (f (2*k) + f (2*k+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1)=2*m+1+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, add_assoc]

/-- Doubling appends a bit to the path index. Pair consecutive indices to
recover the two children of each previous path. -/
theorem bits (s b : ℕ) (p : ℝ) (n : ℕ) (t : ℕ → ℝ) :
    moments s 2 b p n t =
      ∑ k ∈ Finset.range (2^n), p^(ones k)*(1-p)^(n-ones k)*t (s*2^n+b*k) := by
  induction n generalizing t with
  | zero => simp [moments, ones_zero]
  | succ n ih =>
    rw [moments, ih, pow_succ', pairs]
    apply Finset.sum_congr rfl
    intro k hk
    have h := ones_le (Finset.mem_range.mp hk)
    rw [ones_even, ones_odd, Nat.succ_sub_succ, show n+1-ones k=n-ones k+1 by omega,
      pow_succ p, pow_succ (1-p),
      show s*(2*2^n)+b*(2*k) = 2*(s*2^n+b*k) by ring,
      show s*(2*2^n)+b*(2*k+1) = 2*(s*2^n+b*k)+b by ring]
    ring

private theorem fair (n k : ℕ) (hk : k ≤ n) :
    (1/2 : ℝ)^k*(1-1/2)^(n-k) = (1/2)^n := by
  rw [show (1-1/2 : ℝ) = 1/2 by ring, ← pow_add, Nat.add_sub_of_le hk]

theorem count_half (s b n : ℕ) (t : ℕ → ℝ) :
    moments s 1 b (1/2) n t =
      ∑ k ∈ Finset.range (n+1), (n.choose k : ℝ)*(1/2)^n*t (s+b*k) := by
  rw [count]
  apply Finset.sum_congr rfl
  intro k hk
  rw [mul_assoc (n.choose k : ℝ), fair n k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]

theorem bits_half (s b n : ℕ) (t : ℕ → ℝ) :
    moments s 2 b (1/2) n t =
      ∑ k ∈ Finset.range (2^n), (1/2 : ℝ)^n*t (s*2^n+b*k) := by
  rw [bits]
  apply Finset.sum_congr rfl
  intro k hk
  rw [fair n _ (ones_le (Finset.mem_range.mp hk))]

end QSym.Distribution.BinaryWalk
