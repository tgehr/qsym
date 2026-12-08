import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Extinction probability of binary branching. A branch returns immediately with
probability `p`; otherwise both independent children must return. -/

namespace QSym.Distribution.Atomic
open Filter
open scoped Topology

/-- Probability that the process returns within `n` generations. -/
def binaryApprox (p : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => p + (1-p) * (binaryApprox p n)^2

theorem binaryApprox_nonneg {p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ) :
    0 ≤ binaryApprox p n := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact add_nonneg hp (mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg _))

theorem binaryApprox_mono {p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1) : Monotone (binaryApprox p) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact binaryApprox_nonneg hp h1 1
  | succ n ih =>
    exact add_le_add_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (binaryApprox_nonneg hp h1 n) ih 2) (sub_nonneg.mpr h1)) _

/-- Each finite approximation stays below every nonnegative fixed point. -/
private theorem binaryApprox_le_fixed {p b : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1)
    (hb : 0 ≤ b) (fixed : p + (1-p)*b^2 = b) (n : ℕ) : binaryApprox p n ≤ b := by
  induction n with
  | zero => exact hb
  | succ n ih =>
    change p + (1-p)*(binaryApprox p n)^2 ≤ b
    rw [← fixed]
    exact add_le_add_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (binaryApprox_nonneg hp h1 n) ih 2) (sub_nonneg.mpr h1)) _

theorem binaryApprox_iSup {p : ℝ} (hp : 0 < p) (h1 : p < 1) :
    (⨆ n, ENNReal.ofReal (binaryApprox p n)) = ENNReal.ofReal (min 1 (p / (1-p))) := by
  let L := ⨆ n, binaryApprox p n
  have hd : 0 < 1-p := sub_pos.mpr h1
  have one (n : ℕ) : binaryApprox p n ≤ 1 :=
    binaryApprox_le_fixed hp.le h1.le zero_le_one (by ring) n
  have ratio (n : ℕ) : binaryApprox p n ≤ p/(1-p) :=
    binaryApprox_le_fixed hp.le h1.le (div_nonneg hp.le hd.le) (by field_simp; ring) n
  have mono := binaryApprox_mono hp.le h1.le
  have lim : Tendsto (binaryApprox p) atTop (𝓝 L) :=
    tendsto_atTop_ciSup mono ⟨1, fun _ ⟨n, hn⟩ => hn ▸ one n⟩
  have fixed : L = p + (1-p)*L^2 :=
    tendsto_nhds_unique (lim.comp (tendsto_add_atTop_nat 1))
      (tendsto_const_nhds.add (tendsto_const_nhds.mul (lim.pow 2)))
  have root : (L - 1) * ((1-p)*L - p) = 0 := by nlinarith [fixed]
  have value : L = min 1 (p/(1-p)) := by
    apply le_antisymm (le_min (ciSup_le one) (ciSup_le ratio))
    change min 1 (p/(1-p)) ≤ L
    rcases mul_eq_zero.mp root with h | h
    · simpa only [sub_eq_zero.mp h] using (min_le_left (1:ℝ) (p/(1-p)))
    · have hL : L = p/(1-p) := (eq_div_iff hd.ne').mpr (by linarith [mul_comm L (1-p)])
      rw [hL]
      exact min_le_right _ _
  rw [← value]
  exact tendsto_nhds_unique (tendsto_atTop_iSup (fun _ _ h => ENNReal.ofReal_le_ofReal (mono h)))
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp lim)

end QSym.Distribution.Atomic
