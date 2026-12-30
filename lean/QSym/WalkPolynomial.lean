import QSym.WalkArithmetic
import Mathlib.Data.Nat.Choose.Cast

/-! Polynomial observations of one geometric time. A factor acts on the
whole sequence of moments of its continuation. In particular, multiplying
by the time shifts that sequence by one, even inside an arbitrary product.
All other state variables may occur as real coefficients. -/
noncomputable section
namespace QSym.GeometricScope
open Distribution Distribution.Atomic GeometricBind

namespace PowerTable

/-- Numerator of E[X^n choose(X,k)] over the common denominator b^(n+k).
Multiplication by X only touches two adjacent terms in the binomial basis. -/
def num (a b : ℕ) : ℕ → ℕ → ℕ
  | 0, k => a^k
  | n+1, k => b*k*num a b n k + (k+1)*num a b n (k+1)

/-- Insert triangular factors without subtracting signed terms. -/
def tri (a b n : ℕ) : ℕ → ℕ → ℕ
  | 0, k => num a b n k
  | t+1, k => b*b*k.choose 2*tri a b n t k +
      b*k*(k+1)*tri a b n t (k+1) + (k+2).choose 2*tri a b n t (k+2)

def moment (a b n t : ℕ) := ratio (tri a b n t 0) (b^(n+2*t))

theorem exact (a b : ℕ) (hb : 0 < b) (n t : ℕ) :
    Fraction (moment a b n t) (tri a b n t 0) (b^(n+2*t)) :=
  Fraction.rat _ _ (pow_pos hb _)

private theorem choose_sum {q : ℝ} (small : ‖q‖ < 1) (k : ℕ) :
    HasSum (fun i : ℕ => (i.choose k : ℝ) * q^i) (q^k / (1-q)^(k+1)) := by
  have tail := (hasSum_choose_mul_geometric_of_norm_lt_one k small).mul_right (q^k)
  have initial : ∑ i ∈ Finset.range k, (i.choose k : ℝ) * q^i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi)]
  apply (hasSum_nat_add_iff' k).mp
  rw [initial, sub_zero]
  simpa only [pow_add, one_mul, mul_assoc, div_eq_mul_inv, mul_comm, mul_left_comm] using tail

theorem shift (i k : ℕ) :
    (i:ℝ) * i.choose k = k * (i.choose k:ℝ) + (k+1:ℝ)*i.choose (k+1) := by
  have h := Nat.succ_mul_choose_eq i k
  rw [Nat.choose_succ_succ] at h
  have e := congrArg Nat.cast (α := ℕ) (β := ℝ) h
  push_cast at e
  linear_combination e

private theorem moments (a b : ℕ) (hb : 0 < b) (n k : ℕ) :
    let q : ℝ := rate a b
    HasSum (fun i : ℕ => (1-q)*q^i*((i:ℝ)^n * i.choose k)) (ratio (num a b n k) (b^(n+k))) := by
  let q : ℝ := rate a b
  have pos : 0 < (b:ℝ) := by exact_mod_cast hb
  induction n generalizing k with
  | zero =>
    have ok : 0 ≤ q ∧ q < 1 := by unfold q; exact_mod_cast valid a b hb
    have small : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg ok.1]; exact ok.2
    have ne := (sub_pos.mpr ok.2).ne'
    have mean : q/(1-q) = (a:ℝ)/b := by
      simp only [q, rate, Rat.cast_div, Rat.cast_natCast, Nat.cast_add]
      field_simp
    convert (choose_sum small k).mul_left (1-q) using 1
    · funext i
      simp [q,mul_comm,mul_assoc,mul_left_comm]
    · simp only [ratio, num, zero_add, Nat.cast_pow, ← div_pow, ← mean, pow_succ]
      field_simp; ring
  | succ n ih =>
    convert ((ih k).mul_left (k:ℝ)).add ((ih (k+1)).mul_left (k+1:ℝ)) using 1
    · funext i
      rw [pow_succ (i:ℝ), mul_assoc ((i:ℝ)^n), shift]
      ring
    · simp only [ratio, num, Nat.succ_add, Nat.add_succ, Nat.cast_pow, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one, pow_succ]
      field_simp
      ring

private theorem shiftTri (i k : ℕ) :
    (i.choose 2:ℝ)*i.choose k = (k.choose 2:ℝ)*i.choose k +
      k*(k+1:ℝ)*i.choose (k+1) + ((k+2).choose 2:ℝ)*i.choose (k+2) := by
  have h := shift i (k+1)
  rw [Nat.cast_add, Nat.cast_one] at h
  simp only [Nat.cast_choose_two, Nat.cast_add, Nat.cast_ofNat]
  linear_combination (((i:ℝ)+k-1)/2) * shift i k + (((k:ℝ)+1)/2) * h

theorem triangular (a b : ℕ) (hb : 0 < b) (n t k : ℕ) :
    let q : ℝ := rate a b
    HasSum (fun i : ℕ => (1-q)*q^i*((i:ℝ)^n * (i.choose 2:ℝ)^t * i.choose k))
      (ratio (tri a b n t k) (b^(n+2*t+k))) := by
  have pos : 0 < (b:ℝ) := by exact_mod_cast hb
  induction t generalizing k with
  | zero => simpa [tri] using moments a b hb n k
  | succ t ih =>
    have h := (((ih k).mul_left (k.choose 2:ℝ)).add
      ((ih (k+1)).mul_left ((k:ℝ)*(k+1)))).add ((ih (k+2)).mul_left ((k+2).choose 2:ℝ))
    convert h using 1
    · funext i
      rw [pow_succ (i.choose 2:ℝ), mul_assoc ((i:ℝ)^n), mul_assoc _ (i.choose 2:ℝ), shiftTri]
      ring
    · have add : n+2*(t+1)+k = (n+2*t+k)+2 := by omega
      rw [add, ← Nat.add_assoc _ k 2, ← Nat.add_assoc _ k 1]
      simp only [ratio, tri, Nat.cast_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        pow_succ]
      field_simp
      ring

def Valid (q : ℝ) (f : ℕ → ℝ) (G : ℕ → ℕ → ℝ) : Prop :=
  ∀ n t : ℕ, HasSum (fun i : ℕ => (1-q)*q^i*((i:ℝ)^n * (i.choose 2:ℝ)^t * f i)) (G n t)

theorem initial (a b : ℕ) (hb : 0 < b) :
    Valid (rate a b) (fun _ => 1) (moment a b) := by
  intro n t
  simpa only [Nat.choose_zero_right, Nat.cast_one, Nat.add_zero, moment] using triangular a b hb n t 0

end PowerTable

open PowerTable

abbrev Powers := ℕ → ℕ → ℝ

def Factor (f : ℕ → ℝ) (T : Powers → Powers) : Prop :=
  ∀ (q : ℝ) (g : ℕ → ℝ) (G : Powers), Valid q g G → Valid q (fun i => f i * g i) (T G)

variable {f g : ℕ → ℝ} {T U : Powers → Powers}

theorem Factor.fixed (c : ℝ) : Factor (fun _ => c) (fun G n t => c * G n t) := by
  intro q g G h n t
  convert (h n t).mul_left c using 1
  funext i; ring

theorem Factor.index : Factor (fun i => (i:ℝ)) (fun G n t => G (n+1) t) := by
  intro q g G h n t
  convert h (n+1) t using 1
  funext i; rw [pow_succ]; ring

theorem Factor.choose : Factor (fun i => (i.choose 2:ℝ)) (fun G n t => G n (t+1)) := by
  intro q g G h n t
  convert h n (t+1) using 1
  funext i; rw [pow_succ]; ring

theorem Factor.add (a : Factor f T) (b : Factor g U) :
    Factor (fun i => f i + g i) (fun G n t => T G n t + U G n t) := by
  intro q u G h n t
  convert (a q u G h n t).add (b q u G h n t) using 1
  funext i; ring

theorem Factor.right (h : Factor f T) (c : ℝ) :
    Factor (fun i => f i * c) (fun G n t => T G n t * c) := by
  intro q u G h' n t
  convert (h q u G h' n t).mul_right c using 1
  funext i; ring

theorem Factor.mul (a : Factor f T) (b : Factor g U) :
    Factor (fun i => f i * g i) (fun G => T (U G)) := by
  intro q u G h
  simpa only [mul_assoc] using a q _ _ (b q u G h)

theorem readsPoly {α : Type} (a b : ℕ) (hb : 0 < b) (d : ℕ → C α) (t : α → Option ℝ)
    (h : Factor f T) (hd : ∀ i, Reads (d i) t (f i)) :
    Reads (draw (rate a b) d) t (T (PowerTable.moment a b) 0 0) := by
  have h0 := h _ _ _ (initial a b hb) 0 0
  simp only [pow_zero, mul_one, one_mul] at h0
  unfold Reads at *
  rw [draw_probe]
  apply Summation.of_hasSum _ _ _ _ _ h0.summable.norm h0
  intro i
  rw [hd]
  rfl

theorem sumEq {a b c d : ℝ} (h : a = b) (k : c = d) : a+c = b+d :=
  congrArg₂ (· + ·) h k
theorem productEq {a b c d : ℝ} (h : a = b) (k : c = d) : a*c = b*d :=
  congrArg₂ (· * ·) h k
theorem ratioLeft (x : ℝ) : ratio 1 1 * x = x := by simp [ratio]
theorem ratioRight (x : ℝ) : x * ratio 1 1 = x := by simp [ratio]

theorem addZeroLeft (x : ℝ) : ratio 0 1 + x = x := by simp [ratio]
theorem addZeroRight (x : ℝ) : x + ratio 0 1 = x := by simp [ratio]
theorem mulZeroLeft (x : ℝ) : ratio 0 1 * x = ratio 0 1 := by simp [ratio]
theorem mulZeroRight (x : ℝ) : x * ratio 0 1 = ratio 0 1 := by simp [ratio]

theorem Reads.showAs {α : Type} {d : C α} {t : α → Option ℝ} {x y : ℝ}
    (h : Reads d t x) (e : x = y) : Reads d t y := e ▸ h

#qsym_check_axioms Reads.showAs
#qsym_check_axioms Factor.choose
#qsym_check_axioms Factor.right
#qsym_check_axioms readsPoly
#qsym_check_axioms Factor.index
#qsym_check_axioms Factor.add
#qsym_check_axioms Factor.mul
#qsym_check_axioms PowerTable.exact

end QSym.GeometricScope
