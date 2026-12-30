import QSym.WalkPolynomial
import QSym.SummationBinomial

/-! Mixed moments of a geometric time and its conditional success count.
The trial count is shared by the geometric and binomial weights. Multiplying
by another success count shifts the binomial basis inside the finite sum. -/
noncomputable section
namespace QSym.TrialMoments
open GeometricScope

def bin (p : ℝ) (i : ℕ) (f : ℕ → ℝ) :=
  ∑ j ∈ Finset.range (i+1), ((i.choose j:ℝ) * p^j * (1-p)^(i-j)) * f j

/-- Numerator with the auxiliary factor choose(j,h), over the denominator
`b^(n+2*t+s+h)*(c+d)^(s+h)`. Only two adjacent coefficients are needed
for each increase in the exponent of j. -/
def num (a b c d n t : ℕ) : ℕ → ℕ → ℕ
  | 0, h => c^h * PowerTable.tri a b n t h
  | s+1, h => b*(c+d)*h*num a b c d n t s h + (h+1)*num a b c d n t s (h+1)

/-- A miss counts one visit minus one success. Multiplying by this
difference raises the total degree by one. The extra factor `c+d`
aligns the denominators before subtraction. -/
def num4 (a b c d n t s : ℕ) : ℕ → ℕ
  | 0 => num a b c d n t s 0
  | u+1 => (c+d)*num4 a b c d (n+1) t s u - num4 a b c d n t (s+1) u

def moment (a b c d n t s u : ℕ) :=
  ratio (num4 a b c d n t s u) (b^(n+2*t+s+u)*(c+d)^(s+u))

theorem exact (a b c d : ℕ) (hb : 0 < b) (hd : 0 < d) (n t s u : ℕ) :
    Fraction (moment a b c d n t s u) (num4 a b c d n t s u)
      (b^(n+2*t+s+u)*(c+d)^(s+u)) :=
  Fraction.rat _ _ (Nat.mul_pos (pow_pos hb _) (pow_pos (Nat.add_pos_right c hd) _))

theorem bin_choose (p : ℝ) (i h : ℕ) :
    bin p i (fun j => (j.choose h:ℝ)) = (i.choose h:ℝ) * p^h := by
  have e := GeometricMoments.Newton.choose_weights p (1-p) i h
  rw [show p+(1-p)=1 by ring, one_pow, mul_one] at e
  simpa only [bin, mul_assoc, mul_comm, mul_left_comm] using e

private theorem bin_shift (p : ℝ) (i s h : ℕ) :
    bin p i (fun j => (j:ℝ)^(s+1) * j.choose h) =
      h * bin p i (fun j => (j:ℝ)^s * j.choose h) +
      (h+1:ℝ) * bin p i (fun j => (j:ℝ)^s * j.choose (h+1)) := by
  unfold bin
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  rw [pow_succ (j:ℝ), mul_assoc ((j:ℝ)^s), PowerTable.shift]
  ring

private theorem aux (a b c d : ℕ) (hb : 0 < b) (hd : 0 < d) (n t s h : ℕ) :
    let q : ℝ := rate a b
    let p : ℝ := rate c d
    HasSum (fun i : ℕ => (1-q)*q^i*((i:ℝ)^n * (i.choose 2:ℝ)^t *
        bin p i (fun j => (j:ℝ)^s * j.choose h)))
      (ratio (num a b c d n t s h) (b^(n+2*t+(s+h))*(c+d)^(s+h))) := by
  induction s generalizing h with
  | zero =>
    convert (PowerTable.triangular a b hb n t h).mul_right ((rate c d:ℝ)^h) using 1
    · funext i
      simp only [pow_zero, one_mul, bin_choose, mul_assoc]
    · have hp : (rate c d:ℝ) = (c:ℝ)/(↑(c+d:ℕ):ℝ) := by simp [rate]
      simp only [num, zero_add, ratio, hp, Nat.cast_pow,
        Nat.cast_mul, div_pow, div_eq_mul_inv, mul_inv]
      ring
  | succ s ih =>
    convert ((ih h).mul_left (h:ℝ)).add ((ih (h+1)).mul_left (h+1:ℝ)) using 1
    · funext i
      rw [bin_shift]
      ring
    · have pb : (0:ℝ) < b := by exact_mod_cast hb
      have pd : (0:ℝ) < c+d := by exact_mod_cast Nat.add_pos_right c hd
      simp only [ratio, num, Nat.succ_add, Nat.add_succ, Nat.cast_pow, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one, pow_succ]
      field_simp
      ring

/-- The order on the two real sums ensures the subtraction of natural
numerators in `num4` is exact. -/
private theorem sub_ratio {m n k w : ℕ} (hk : 0 < k) (hw : 0 < w)
    (h : 0 ≤ ratio m k - ratio n (k*w)) :
    ratio m k - ratio n (k*w) = ratio (w*m-n) (k*w) := by
  have scale : ratio m k = ratio (w*m) (k*w) := by
    have hw' : (0:ℝ) < w := by exact_mod_cast hw
    simp only [ratio, Nat.cast_mul, mul_comm (k:ℝ), mul_div_mul_left _ _ hw'.ne']
  have hkw : (0:ℝ) < ↑(k*w:ℕ) := by exact_mod_cast Nat.mul_pos hk hw
  rw [scale] at h ⊢
  have le : n ≤ w*m := Nat.cast_le (α := ℝ) |>.mp
    ((div_le_div_iff_of_pos_right hkw).mp (le_of_sub_nonneg h))
  rw [ratio, ratio, ratio, Nat.cast_sub le, sub_div]

private theorem miss_step (a b c d : ℕ) (hb : 0 < b) (hd : 0 < d) (n t s u : ℕ)
    (h : 0 ≤ moment a b c d (n+1) t s u - moment a b c d n t (s+1) u) :
    moment a b c d (n+1) t s u - moment a b c d n t (s+1) u =
      moment a b c d n t s (u+1) := by
  have hp := Nat.add_pos_right c hd
  simp only [moment, num4, Nat.succ_add, Nat.add_succ, pow_succ, ← mul_assoc] at h ⊢
  exact sub_ratio (Nat.mul_pos (Nat.mul_pos (pow_pos hb _) hb) (pow_pos hp _)) hp h

theorem moments (a b c d : ℕ) (hb : 0 < b) (hd : 0 < d) (n t s u : ℕ) :
    let q : ℝ := rate a b
    let p : ℝ := rate c d
    HasSum (fun i : ℕ => (1-q)*q^i*((i:ℝ)^n * (i.choose 2:ℝ)^t *
        bin p i (fun j => (j:ℝ)^s * (↑(i-j:ℕ):ℝ)^u))) (moment a b c d n t s u) := by
  induction u generalizing n s with
  | zero =>
    simpa only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.add_zero, moment, num4]
      using aux a b c d hb hd n t s 0
  | succ u ih =>
    have step :
        let q : ℝ := rate a b
        let p : ℝ := rate c d
        HasSum (fun i : ℕ => (1-q)*q^i*((i:ℝ)^n * (i.choose 2:ℝ)^t *
          bin p i (fun j => (j:ℝ)^s * (↑(i-j:ℕ):ℝ)^(u+1))))
          (moment a b c d (n+1) t s u - moment a b c d n t (s+1) u) := by
      convert (ih (n+1) s).sub (ih n (s+1)) using 1
      funext i
      simp only [bin, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hji : j ≤ i := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rw [Nat.cast_sub hji, pow_succ, pow_succ, pow_succ]
      ring
    have h : 0 ≤ moment a b c d (n+1) t s u - moment a b c d n t (s+1) u := by
      refine hasSum_le (fun i => ?_) hasSum_zero step
      have q : (0:ℝ) ≤ rate a b ∧ (rate a b:ℝ) ≤ 1 := by exact_mod_cast admissible a b hb
      have p : (0:ℝ) ≤ rate c d ∧ (rate c d:ℝ) ≤ 1 := by exact_mod_cast admissible c d hd
      refine mul_nonneg (mul_nonneg (sub_nonneg.mpr q.2) (pow_nonneg q.1 _)) ?_
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => ?_)
      apply mul_nonneg _ (by positivity)
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg p.1 _))
        (pow_nonneg (sub_nonneg.mpr p.2) _)
    rw [miss_step a b c d hb hd n t s u h] at step
    exact step

#qsym_check_axioms exact
#qsym_check_axioms moments

end QSym.TrialMoments
