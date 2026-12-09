import QSym.Absorption

/-! The first nonnegative reward moment of a finite absorbing kernel is a
second linear system driven by its absorption mass. A coupled supersolution
bounds both errors with the same geometric rate. -/
namespace QSym.Absorption
open Filter
open scoped Topology

def firstApprox (Q : Fin n → Fin n → ℝ) (e b k : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0, _ => 0
  | d+1, i => b i + step Q (firstApprox Q e b k d) i + k i * step Q (approx Q e d) i

theorem firstApprox_mono {Q : Fin n → Fin n → ℝ} {e b k : Fin n → ℝ}
    (hQ : ∀ i j, 0 ≤ Q i j) (he : ∀ i, 0 ≤ e i) (hb : ∀ i, 0 ≤ b i) (hk : ∀ i, 0 ≤ k i) :
    Monotone (firstApprox Q e b k) := by
  apply monotone_nat_of_le_succ
  intro d
  induction d with
  | zero => simpa [firstApprox,approx,step] using hb
  | succ d ih =>
    exact fun i => add_le_add (add_le_add_left (step_mono hQ ih i) _)
      (mul_le_mul_of_nonneg_left (step_mono hQ (approx_mono hQ he (Nat.le_succ d)) i) (hk i))

private theorem step_sub (Q : Fin n → Fin n → ℝ) (u v : Fin n → ℝ) (i : Fin n) :
    step Q u i - step Q v i = step Q (fun j => u j - v j) i := by
  simp [step,mul_sub,Finset.sum_sub_distrib]

private theorem step_scale (Q : Fin n → Fin n → ℝ) (r : ℝ) (v : Fin n → ℝ) (i : Fin n) :
    step Q (fun j => r * v j) i = r * step Q v i := by
  simp [step,Finset.mul_sum,mul_left_comm]

theorem firstApprox_iSup (Q : Fin n → Fin n → ℝ) (e b k m u w z : Fin n → ℝ) (c : ℝ)
    (hQ : ∀ i j, 0 ≤ Q i j) (he : ∀ i, 0 ≤ e i) (hb : ∀ i, 0 ≤ b i) (hk : ∀ i, 0 ≤ k i)
    (hm0 : ∀ i, 0 ≤ m i) (hu0 : ∀ i, 0 ≤ u i)
    (hmw : ∀ i, m i ≤ w i) (huz : ∀ i, u i ≤ z i)
    (fixm : ∀ i, e i + step Q m i = m i)
    (fixu : ∀ i, b i + step Q u i + k i * step Q m i = u i)
    (c0 : 0 ≤ c) (c1 : c < 1) (hw : ∀ i, step Q w i ≤ c * w i)
    (hz : ∀ i, step Q z i + k i * step Q w i ≤ c * z i) (i : Fin n) :
    (⨆ d, ENNReal.ofReal (firstApprox Q e b k d i)) = ENNReal.ofReal (u i) := by
  have upper (d : ℕ) : approx Q e d ≤ m ∧ firstApprox Q e b k d ≤ u := by
    induction d with
    | zero => exact ⟨hm0,hu0⟩
    | succ d ih =>
      refine ⟨fun j => (add_le_add_left (step_mono hQ ih.1 j) _).trans_eq (fixm j), fun j => ?_⟩
      exact (add_le_add (add_le_add_left (step_mono hQ ih.2 j) _)
        (mul_le_mul_of_nonneg_left (step_mono hQ ih.1 j) (hk j))).trans_eq (fixu j)
  have error (d : ℕ) :
      (∀ j, m j - approx Q e d j ≤ c^d * w j) ∧
      (∀ j, u j - firstApprox Q e b k d j ≤ c^d * z j) := by
    induction d with
    | zero => simpa [firstApprox,approx] using And.intro hmw huz
    | succ d ih =>
      have bound (v a t : Fin n → ℝ) (h : ∀ j, v j - a j ≤ c^d * t j) (j : Fin n) :
          step Q v j - step Q a j ≤ c^d * step Q t j := by
        rw [step_sub,← step_scale]
        exact step_mono hQ h j
      have hm := bound _ _ _ ih.1
      have hu := bound _ _ _ ih.2
      constructor <;> intro j
      · calc
          m j - approx Q e (d+1) j = step Q m j - step Q (approx Q e d) j := by
            rw [← fixm j,approx]; ring
          _ ≤ c^d * step Q w j := hm j
          _ ≤ c^d * (c * w j) := mul_le_mul_of_nonneg_left (hw j) (pow_nonneg c0 d)
          _ = c^(d+1) * w j := by ring
      · calc
          u j - firstApprox Q e b k (d+1) j =
              (step Q u j - step Q (firstApprox Q e b k d) j) +
                k j * (step Q m j - step Q (approx Q e d) j) := by
            rw [← fixu j,firstApprox]; ring
          _ ≤ c^d * step Q z j + k j * (c^d * step Q w j) :=
            add_le_add (hu j) (mul_le_mul_of_nonneg_left (hm j) (hk j))
          _ = c^d * (step Q z j + k j * step Q w j) := by ring
          _ ≤ c^d * (c * z j) := mul_le_mul_of_nonneg_left (hz j) (pow_nonneg c0 d)
          _ = c^(d+1) * z j := by ring
  have lim : Tendsto (fun d : ℕ => u i - c^d * z i) atTop (𝓝 (u i)) := by
    simpa using (tendsto_const_nhds (x := u i)).sub
      ((tendsto_pow_atTop_nhds_zero_of_lt_one c0 c1).mul_const (z i))
  have tend : Tendsto (fun d => firstApprox Q e b k d i) atTop (𝓝 (u i)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le lim tendsto_const_nhds
      (fun d => sub_le_comm.mp ((error d).2 i)) (fun d => (upper d).2 i)
  exact iSup_eq_of_tendsto (fun a b h => ENNReal.ofReal_le_ofReal (firstApprox_mono hQ he hb hk h i))
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp tend)

end QSym.Absorption
