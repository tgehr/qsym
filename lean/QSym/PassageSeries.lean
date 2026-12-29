import QSym.UniformExit
import QSym.SummationPrefix

/-! Display the shifted first passage law. The initial terms
can be removed even for an unbounded observable with a divergent moment. -/
noncomputable section
namespace QSym.Distribution.UniformExit

/-- An expansion omitting `off` initial zero terms. -/
structure Display (x : ℝ) (K off : ℕ) (weight : ℕ → ℝ) (avg : ℝ) : Prop where
  bound : x ≤ K+1
  pos : 0 < x
  zero : ∀ i, i < off → exitAt K i x = 0
  term : ∀ i, exitAt K (off+i) x = weight i
  mean_eq : mean K x = avg

/-- Reindex both the ordinary series and its absolute convergence test. -/
theorem Display.shift {x avg : ℝ} {K off : ℕ} {weight : ℕ → ℝ}
    (d : Display x K off weight avg) (f : ℕ → ℝ) :
    Summation.value norm (some fun i => some (exitAt K i x * f i)) =
      Summation.value norm (some fun i => some (weight i * f (off+i))) := by
  have before : Summation.finite (Finset.range off) (fun i => some (exitAt K i x * f i)) =
      some 0 := by
    simp [Summation.finite]
    exact Finset.sum_eq_zero fun i hi => by rw [d.zero i (Finset.mem_range.mp hi), zero_mul]
  rw [SummationPrefix.split_prefix _ _ off, before]
  simp_rw [Nat.add_comm _ off, d.term]
  cases Summation.value norm (some fun i => some (weight i * f (off+i))) <;> simp [Value.add]

/-- Fewer than `x` draws cannot cover the gap. -/
theorem before_gap {x : ℝ} {K i : ℕ} (h : x ≤ K+1) (hi : (i : ℝ) < x) :
    exitAt K i x = 0 := by
  induction i generalizing x with
  | zero =>
    simp only [Nat.cast_zero] at hi
    simp [exitAt, tail_initial, hi]
  | succ i ih =>
    push_cast at hi
    rw [← integral_exit K i h (by linarith [Nat.cast_nonneg (α := ℝ) i])]
    have eq : Set.EqOn (exitAt K i) (fun _ => 0) (Set.uIcc (x-1) x) := by
      intro y hy
      rw [Set.uIcc_of_le (by linarith : x-1 ≤ x)] at hy
      exact ih (hy.2.trans h) (lt_of_lt_of_le (by linarith) hy.1)
    rw [intervalIntegral.integral_congr eq]
    simp

private theorem choose_factor (n k : ℕ) :
    ((n+1).choose k : ℝ) * ((n : ℝ) + 1 - k) = ((n : ℝ) + 1) * n.choose k := by
  cases k with
  | zero => simp
  | succ k =>
    have eq : ((n+1).choose (k+1) : ℝ) * ((k : ℝ)+1) =
        ((n : ℝ)+1) * n.choose k := by
      exact_mod_cast (Nat.succ_mul_choose_eq n k).symm
    rw [Nat.cast_succ, mul_sub, eq, Nat.choose_succ_succ', Nat.cast_add]
    ring

/-- Factor the difference of consecutive tails before summing the cells. -/
theorem exit_factored {x : ℝ} {K : ℕ} (hx : (K : ℝ) < x) (n : ℕ) :
    exitAt K (n+1) x = ((n : ℝ)+1-x) / (n+1).factorial *
      ∑ k ∈ Finset.range (K+1), (-1 : ℝ)^k * ((n+1).choose k : ℝ) * (x-k)^n := by
  rw [exitAt]
  change (∑ k ∈ Finset.range (K+1), (-1 : ℝ)^k * (n.choose k : ℝ) * cell n k x) -
    (∑ k ∈ Finset.range (K+1), (-1 : ℝ)^k * ((n+1).choose k : ℝ) * cell (n+1) k x) = _
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have h : (k : ℝ) < x := lt_of_le_of_lt
    (Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hk))) hx
  rw [cell_above h, cell_above h, pow_succ (x-k) n, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_succ]
  have scale : (n.choose k : ℝ) / n.factorial =
      ((n+1).choose k : ℝ) * ((n : ℝ)+1-k) / (((n : ℝ)+1) * n.factorial) := by
    rw [choose_factor, mul_div_mul_left _ _ (by positivity : (n : ℝ)+1 ≠ 0)]
  rw [show (-1 : ℝ)^k * n.choose k * ((x-k)^n / n.factorial) =
      (-1 : ℝ)^k * (x-k)^n * ((n.choose k : ℝ) / n.factorial) by ring, scale]
  ring

/-- A factored inclusion-exclusion formula at any gap. -/
theorem display_many {x : ℝ} (K : ℕ) (hx : (K : ℝ) < x) (h : x ≤ K+1) :
    Display x K (K+1) (fun i =>
      let m := K+1+i
      ((m : ℝ)-x) / m.factorial *
        ∑ k ∈ Finset.range (K+1), (-1 : ℝ)^k * (m.choose k : ℝ) * (x-k)^(m-1))
      (mean K x) := by
  refine ⟨h, lt_of_le_of_lt (Nat.cast_nonneg _) hx, ?_, ?_, rfl⟩
  · intro i hi
    exact before_gap h (lt_of_le_of_lt (Nat.cast_le.mpr (Nat.le_of_lt_succ hi)) hx)
  · intro i
    rw [show K + 1 + i = K + i + 1 by omega, exit_factored hx (K+i)]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]

/-- A gap of at most one draw width. -/
theorem display_one {x : ℝ} (hx : 0 < x) (h : x ≤ 1) :
    Display x 0 1 (fun i => x^i * (i + (1-x)) / (i+1).factorial) (Real.exp x) := by
  have hp : ((0:ℕ) : ℝ) < x := by simpa
  have d := display_many 0 hp (by simpa)
  refine ⟨d.bound, d.pos, d.zero, ?_, ?_⟩
  · intro i
    rw [d.term]
    simp [Nat.add_comm 1 i]
    ring
  · simp [mean, cell_above hp]

/-- The first two pieces of the uniform convolution yield a factored
difference of powers after the first two zero terms are dropped. -/
theorem display_two {x : ℝ} (hx : 1 < x) (h : x ≤ 2) :
    Display x 1 2 (fun i => (i + (2-x)) * (x^(i+1) - (i + 2) * (x-1)^(i+1)) /
      (i+2).factorial) (Real.exp x - (x-1) * Real.exp (x-1)) := by
  have hp : ((0:ℕ) : ℝ) < x := by push_cast; linarith
  have ht : ((1:ℕ) : ℝ) < x := by simpa
  have d := display_many 1 ht (by push_cast; linarith)
  refine ⟨d.bound, d.pos, d.zero, ?_, ?_⟩
  · intro i
    rw [d.term]
    simp [Finset.sum_range_succ, Nat.add_comm 2 i, show i+2-1 = i+1 by omega]
    ring
  · simp [mean, Finset.sum_range_succ, cell_above ht, cell_above hp]
    ring

#qsym_check_axioms before_gap
#qsym_check_axioms exit_factored
#qsym_check_axioms display_many
#qsym_check_axioms Display.shift
#qsym_check_axioms display_one
#qsym_check_axioms display_two

end QSym.Distribution.UniformExit
