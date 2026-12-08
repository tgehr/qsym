import Mathlib.Data.Real.Sqrt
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

/-- Finite binary unfoldings with independently chosen terminal and branch weights. -/
def binarySeries (p r : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => p + r * (binarySeries p r n)^2

theorem binarySeries_nonneg {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) (n : ℕ) :
    0 ≤ binarySeries p r n := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact add_nonneg hp (mul_nonneg hr (sq_nonneg _))

theorem binarySeries_mono {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) : Monotone (binarySeries p r) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact hp.trans_eq (by simp [binarySeries])
  | succ n ih =>
    exact add_le_add_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (binarySeries_nonneg hp hr n) ih 2) hr) _

/-- The smaller root, rationalized so a zero branch weight needs no special case. -/
noncomputable def binaryWeight (p r : ℝ) : ℝ := 2*p/(1+Real.sqrt (1-4*p*r))

theorem binaryWeight_nonneg {p r : ℝ} (hp : 0 ≤ p) : 0 ≤ binaryWeight p r :=
  div_nonneg (mul_nonneg (by norm_num) hp) (add_nonneg zero_le_one (Real.sqrt_nonneg _))

private theorem binaryWeight_roots {p r : ℝ} (disc : 0 ≤ 1-4*p*r) :
    p+r*(binaryWeight p r)^2 = binaryWeight p r ∧
      2*r*binaryWeight p r = 1-Real.sqrt (1-4*p*r) := by
  let s := Real.sqrt (1-4*p*r)
  let q := binaryWeight p r
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have sq : s^2 = 1-4*p*r := Real.sq_sqrt disc
  have den : 0 < 1+s := by linarith
  have root : q*(1+s) = 2*p := div_mul_cancel₀ _ den.ne'
  have slope : 2*r*q = 1-s := by
    apply mul_right_cancel₀ den.ne'
    calc
      (2*r*q)*(1+s) = 2*r*(q*(1+s)) := by ring
      _ = (1-s)*(1+s) := by rw [root]; nlinarith [sq]
  exact ⟨by change p+r*q^2 = q; nlinarith [congrArg (fun z : ℝ => z*q) slope], slope⟩

theorem binaryWeight_one_iff {p r : ℝ} (_hp : 0 ≤ p) (_hr : 0 ≤ r) (disc : 0 ≤ 1-4*p*r) :
    binaryWeight p r = 1 ↔ p+r=1 ∧ 2*r≤1 := by
  constructor
  · intro h
    obtain ⟨fixed,slope⟩ := binaryWeight_roots disc
    rw [h] at fixed slope
    exact ⟨by simpa using fixed, by linarith [Real.sqrt_nonneg (1-4*p*r)]⟩
  · rintro ⟨norm,subcritical⟩
    have square : 1-4*p*r = (1-2*r)^2 := by rw [show p = 1-r by linarith]; ring
    rw [binaryWeight, square, Real.sqrt_sq (by linarith)]
    apply (div_eq_iff (by linarith : 1+(1-2*r) ≠ 0)).mpr
    linarith

/-- Supremum of all finite generations, including coincident roots. -/
theorem binarySeries_iSup {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) (disc : 0 ≤ 1-4*p*r) :
    (⨆ n, ENNReal.ofReal (binarySeries p r n)) = ENNReal.ofReal (2*p/(1+Real.sqrt (1-4*p*r))) := by
  let q := binaryWeight p r
  have q0 : 0 ≤ q := binaryWeight_nonneg hp
  obtain ⟨fixed,slope⟩ := binaryWeight_roots disc
  change p+r*q^2 = q at fixed
  change 2*r*q = _ at slope
  have bound (n : ℕ) : binarySeries p r n ≤ q := by
    induction n with
    | zero => exact q0
    | succ n ih =>
      change p+r*(binarySeries p r n)^2 ≤ q
      conv_rhs => rw [← fixed]
      exact add_le_add_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (binarySeries_nonneg hp hr n) ih 2) hr) _
  let L := ⨆ n, binarySeries p r n
  have mono := binarySeries_mono hp hr
  have lim : Tendsto (binarySeries p r) atTop (𝓝 L) :=
    tendsto_atTop_ciSup mono ⟨q, fun _ ⟨n, hn⟩ => hn ▸ bound n⟩
  have stable : L = p+r*L^2 := tendsto_nhds_unique (lim.comp (tendsto_add_atTop_nat 1))
    (tendsto_const_nhds.add (tendsto_const_nhds.mul (lim.pow 2)))
  have eq : L = q := by
    by_contra h
    have lt : L < q := lt_of_le_of_ne (ciSup_le bound) h
    have factor : (q-L)*(1-r*(q+L)) = 0 := by nlinarith [stable, fixed]
    have sum := (mul_eq_zero.mp factor).resolve_left (sub_ne_zero.mpr (ne_of_gt lt))
    rcases hr.eq_or_lt with hz | hpos
    · simp [← hz] at sum
    · have strict := mul_lt_mul_of_pos_left (add_lt_add_left lt q) hpos
      linarith [Real.sqrt_nonneg (1-4*p*r)]
  change _ = ENNReal.ofReal q
  rw [← eq]
  exact tendsto_nhds_unique (tendsto_atTop_iSup (fun _ _ h => ENNReal.ofReal_le_ofReal (mono h)))
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp lim)

end QSym.Distribution.Atomic
