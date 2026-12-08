import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Absorption observations for finite nonnegative kernels. A weighted bound on
one transition gives a geometric error certificate for all finite unrollings. -/

namespace QSym.Absorption

open Filter
open scoped Topology

def step (Q : Fin n → Fin n → ℝ) (u : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j, Q i j * u j

def approx (Q : Fin n → Fin n → ℝ) (e : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0, _ => 0
  | d + 1, i => e i + step Q (approx Q e d) i

theorem step_mono {Q : Fin n → Fin n → ℝ} (hQ : ∀ i j, 0 ≤ Q i j)
    {u v : Fin n → ℝ} (h : u ≤ v) : step Q u ≤ step Q v :=
  fun i => Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hQ i j)

theorem approx_mono {Q : Fin n → Fin n → ℝ} {e : Fin n → ℝ}
    (hQ : ∀ i j, 0 ≤ Q i j) (he : ∀ i, 0 ≤ e i) : Monotone (approx Q e) := by
  apply monotone_nat_of_le_succ
  intro d
  induction d with
  | zero => simpa [approx, step] using he
  | succ d ih => exact fun i => add_le_add_left (step_mono hQ ih i) _

/-- A supersolution for the residual transitions certifies the exact value of
the least solution of the absorption equations, including almost-sure loops. -/
theorem approx_iSup (Q : Fin n → Fin n → ℝ) (e v w : Fin n → ℝ) (c : ℝ)
    (hQ : ∀ i j, 0 ≤ Q i j) (he : ∀ i, 0 ≤ e i) (v0 : ∀ i, 0 ≤ v i)
    (vle : ∀ i, v i ≤ w i) (fix : ∀ i, e i + step Q v i = v i)
    (c0 : 0 ≤ c) (c1 : c < 1) (hw : ∀ i, step Q w i ≤ c * w i) (i : Fin n) :
    (⨆ d, ENNReal.ofReal (approx Q e d i)) = ENNReal.ofReal (v i) := by
  have upper (d : ℕ) : approx Q e d ≤ v := by
    induction d with
    | zero => exact v0
    | succ d ih => exact fun j => (add_le_add_left (step_mono hQ ih j) _).trans_eq (fix j)
  have error (d : ℕ) (j : Fin n) : v j - approx Q e d j ≤ c ^ d * w j := by
    induction d generalizing j with
    | zero => simpa [approx] using vle j
    | succ d ih =>
      calc
        v j - approx Q e (d+1) j = ∑ k, Q j k * (v k - approx Q e d k) := by
          rw [← fix j]
          simp [approx, step, mul_sub, Finset.sum_sub_distrib]
        _ ≤ ∑ k, Q j k * (c ^ d * w k) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (ih k) (hQ j k)
        _ = c ^ d * step Q w j := by simp [step, Finset.mul_sum, mul_left_comm]
        _ ≤ c ^ d * (c * w j) := mul_le_mul_of_nonneg_left (hw j) (pow_nonneg c0 d)
        _ = c ^ (d+1) * w j := by rw [pow_succ, mul_assoc]
  have lim : Tendsto (fun d : ℕ => v i - c ^ d * w i) atTop (𝓝 (v i)) := by
    simpa using (tendsto_const_nhds (x := v i)).sub
      ((tendsto_pow_atTop_nhds_zero_of_lt_one c0 c1).mul_const (w i))
  have limit : Tendsto (fun d => approx Q e d i) atTop (𝓝 (v i)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le lim tendsto_const_nhds
      (fun d => sub_le_comm.mp (error d i)) (fun d => upper d i)
  exact iSup_eq_of_tendsto (fun a b h => ENNReal.ofReal_le_ofReal (approx_mono hQ he h i))
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp limit)

/-- A monotone finite unrolling which becomes constant has reached its exact
absorption value. -/
theorem eq_of_eventually {u : ℕ → ℝ} {N : ℕ} {r v : ℝ}
    (mono : Monotone u) (nonneg : ∀ n, 0 ≤ u n) (stable : ∀ n ≥ N, u n = r)
    (value : (⨆ n, ENNReal.ofReal (u n)) = ENNReal.ofReal v) (hv : 0 ≤ v) : r = v := by
  have atN := stable N le_rfl
  apply (ENNReal.ofReal_eq_ofReal_iff (atN ▸ nonneg N) hv).mp
  rw [← value]
  apply le_antisymm
  · rw [← atN]
    exact le_iSup (fun n => ENNReal.ofReal (u n)) N
  · apply iSup_le
    intro n
    apply ENNReal.ofReal_le_ofReal
    exact (mono (Nat.le_max_left n N)).trans_eq (stable _ (Nat.le_max_right n N))

end QSym.Absorption
