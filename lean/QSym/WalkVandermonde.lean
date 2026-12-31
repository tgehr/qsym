import QSym.WalkArithmetic

/-! Vandermonde's convolution as a linear sequence of proof steps.
The displayed law can keep a binomial of an arbitrary sum. Only moment
contraction needs the separate factors, one for each summand. -/
namespace QSym.WalkVandermonde

def row (n m : ℕ) : ℕ → ℕ → ℕ
  | 0, j => m.choose j
  | i+1, j => row n m i (j+1) + n.choose (i+1) * m.choose j

private theorem zero (m i j : ℕ) : row 0 m i j = m.choose (i+j) := by
  induction i generalizing j with
  | zero => simp [row]
  | succ i ih => simp [row, ih, Nat.succ_add, Nat.add_assoc]

private theorem succ (n m i j : ℕ) :
    row (n+1) m (i+1) j = row n m i j + row n m (i+1) j := by
  induction i generalizing j with
  | zero =>
    simp [row, Nat.choose_succ_succ]
    ring
  | succ i ih =>
    rw [row, ih, Nat.choose_succ_succ]
    simp only [row]
    ring

theorem expand (n m k : ℕ) : (n+m).choose k = row n m k 0 := by
  induction n generalizing k with
  | zero => rw [zero, zero_add, add_zero]
  | succ n ih =>
    cases k with
    | zero => simp [row]
    | succ k => rw [Nat.succ_add, Nat.choose_succ_succ, ih, ih, succ]

theorem step (n m i j : ℕ) {x y z : ℕ}
    (a : row n m i (j+1) = x) (b : n.choose (i+1) = y) (c : m.choose j = z) :
    row n m (i+1) j = x + y*z :=
  congrArg₂ Nat.add a (congrArg₂ Nat.mul b c)

theorem bit (b : Bool) (k : ℕ) : b.toNat.choose (k+2) = 0 := by
  apply Nat.choose_eq_zero_of_lt
  cases b <;> simp

theorem replace {m n : ℕ} {x y : ℝ}
    (a : (m:ℝ) = x) (e : m = n) (b : (n:ℝ) = y) : x = y :=
  a.symm.trans ((congrArg Nat.cast e).trans b)

open Finset

private theorem row_eq (x y i j : ℕ) :
    row x y i j = ∑ t ∈ range (i+1), x.choose t * y.choose (i+j-t) := by
  induction i generalizing j with
  | zero => simp [row]
  | succ i ih =>
    rw [row, sum_range_succ, ih]
    simp [Nat.succ_add, Nat.add_assoc, show i + (j+1) - (i+1) = j by omega]

private theorem cut (x y k : ℕ) :
    (x+y).choose k = x.choose k + ∑ i ∈ range k, x.choose i * y.choose (k-i) := by
  rw [expand, row_eq, sum_range_succ]
  simp [add_comm]

private theorem pascal (x k : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ range (k+1), (x+1).choose i * f i =
      (∑ i ∈ range (k+1), x.choose i * f i) + ∑ i ∈ range k, x.choose i * f (i+1) := by
  rw [sum_range_succ', sum_range_succ' (fun i => x.choose i * f i)]
  simp only [Nat.choose_zero_right, Nat.choose_succ_succ, add_mul, sum_add_distrib]
  ac_rfl

def chain (f g : ℕ → ℕ) (n : ℕ) := ∑ i ∈ range n, f i * g i

theorem start (f g : ℕ → ℕ) : chain f g 0 = 0 := by simp [chain]

theorem snoc (f g : ℕ → ℕ) (n : ℕ) {x y z : ℕ} (a : chain f g n = x)
    (b : f n = y) (c : g n = z) : chain f g (n+1) = x + y*z := by
  rw [← a, ← b, ← c]
  exact sum_range_succ _ _

/-- Choose k elements in r nonempty rows of width y. -/
def cells (y : ℕ) : ℕ → ℕ → ℕ
  | 0, k => (0:ℕ).choose k
  | r+1, k => chain (cells y r) (fun i => y.choose (k-i)) k

theorem empty (y r k : ℕ) (h : k < r) : cells y r k = 0 := by
  induction r generalizing k with
  | zero => omega
  | succ r ih =>
    rw [cells, chain]
    apply sum_eq_zero
    intro i hi
    rw [ih i (lt_of_lt_of_le (mem_range.mp hi) (Nat.le_of_lt_succ h)), zero_mul]

theorem grid (x y k : ℕ) : (x*y).choose k =
    chain (fun r => x.choose r) (fun r => cells y r k) (k+1) := by
  unfold chain
  induction x generalizing k with
  | zero =>
    rw [zero_mul, sum_range_succ']
    simp [cells]
  | succ x ih =>
    rw [Nat.succ_mul, cut, ih, pascal]
    apply congrArg (_ + ·)
    have extra (i : ℕ) (hi : i ∈ range k) :
        (x*y).choose i = ∑ r ∈ range k, x.choose r * cells y r i := by
      rw [ih]
      apply sum_subset (range_mono (mem_range.mp hi))
      intro j _ h
      dsimp only
      rw [empty y j i (Nat.lt_of_succ_le (le_of_not_gt (mt mem_range.mpr h))), mul_zero]
    calc
      _ = ∑ i ∈ range k, ∑ r ∈ range k, x.choose r * cells y r i * y.choose (k-i) := by
        apply sum_congr rfl
        intro i hi
        rw [extra i hi, sum_mul]
      _ = _ := by
        rw [sum_comm]
        simp only [cells, chain, mul_sum, mul_assoc]


theorem initial (y r k : ℕ) :
    chain (cells y r) (fun i => y.choose (k-i)) r = 0 := by
  apply sum_eq_zero
  intro j hj
  rw [empty y r j (mem_range.mp hj), zero_mul]

theorem one (y k : ℕ) : cells y 1 (k+1) = y.choose (k+1) := by
  rw [cells, chain, sum_range_succ']
  simp [cells]

#qsym_check_axioms expand
#qsym_check_axioms step
#qsym_check_axioms bit
#qsym_check_axioms replace
#qsym_check_axioms start
#qsym_check_axioms snoc
#qsym_check_axioms empty
#qsym_check_axioms grid
#qsym_check_axioms initial
#qsym_check_axioms one
end QSym.WalkVandermonde
