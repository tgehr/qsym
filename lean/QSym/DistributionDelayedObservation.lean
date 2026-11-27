import QSym.DistributionAtomicDivergence
import QSym.DistributionAtomicLimit
import QSym.SummationPrefix

/-! A finite delay before a recursive kernel starts emitting preserves signed
and partial scalar observations, including those of noncontracting loops. -/
noncomputable section
namespace QSym.Distribution.Atomic

theorem Approximates.zero_model {v : ℕ → Option (D α)} {s : ℕ → Model α}
    (h : Approximates v s) {n : ℕ} (empty : v n = some .zero) : s n = ⊥ := by
  obtain ⟨d, hd, hp⟩ := h.2 n
  cases Option.some.inj (empty.symm.trans hd)
  have bot : Presents (.zero : D α) (⊥ : Model α) := ⟨Represents.zero, visited_zero⟩
  exact (hp.eq_iff bot).mpr (fun _ => rfl)

private theorem stage_probe {u v : ℕ → Option (D α)} {s t : ℕ → Model α} (hu : Approximates u s)
    (hv : Approximates v t) (p : α → Option ℝ) {i j : ℕ} (same : s i = t j) :
    probe (u i) p = probe (v j) p := by
  obtain ⟨a, ha, pa⟩ := hu.2 i
  obtain ⟨b, hb, pb⟩ := hv.2 j
  rw [ha, hb]
  exact (pa.eq_iff pb).mp same p

private theorem probe_delayed_increments {u v : ℕ → Option (D α)} {s t : ℕ → Model α}
    (hu : Approximates u s) (hv : Approximates v t) (v0 : v 0 = some .zero)
    (k : ℕ) (shift : ∀ n, s (n+k) = t n) (p : α → Option ℝ) :
    probe (incrementSeries u) p = probe (incrementSeries v) p := by
  let diff (w : ℕ → Option (D α)) (n : ℕ) :=
    Value.add (probe (w (n+1)) p) (Value.mul (some (-1)) (probe (w n) p))
  have same (n : ℕ) := stage_probe hu hv p (shift n)
  have empty (i : ℕ) (hi : i ≤ k) : probe (u i) p = some 0 := by
    have start : s k = t 0 := by simpa using shift 0
    have bound : s i ≤ ⊥ := (hu.1 hi).trans_eq (start.trans (hv.zero_model v0))
    exact (stage_probe hu hv p ((le_bot_iff.mp bound).trans (hv.zero_model v0).symm)).trans (by rw [v0]; rfl)
  have initialSum : Summation.finite (Finset.range k) (diff u) = some 0 := by
    calc
      _ = Summation.finite (Finset.range k) (fun _ => some (0 : ℝ)) := by
        apply Summation.finite_congr
        intro n hn
        have lt := Finset.mem_range.mp hn
        simp [diff, empty n lt.le, empty (n+1) lt, Value.add, Value.mul]
      _ = _ := by simp [Summation.finite]
  have tail (n : ℕ) : diff u (n+k) = diff v n := by
    simp only [diff, show n+k+1 = n+1+k by omega, same]
  rw [probe_incrementSeries, probe_incrementSeries]
  change Summation.value norm (some (diff u)) = Summation.value norm (some (diff v))
  rw [SummationPrefix.split_prefix norm (diff u) k, initialSum, Value.add_zero_left, funext tail]

/-- Comparing the visited sets as well as the weights at each corresponding
stage retains the domain of all partial tests. The finite delay may be zero. -/
theorem CountableObservation.delayed {o : Option (D α) → Option ℝ} (obs : CountableObservation o)
    {u v : ℕ → Option (D α)} {s t : ℕ → Model α} (hu : Approximates u s) (hv : Approximates v t)
    (u0 : u 0 = some .zero) (v0 : v 0 = some .zero) (k : ℕ) (shift : ∀ n, s (n+k) = t n) :
    o (limitValue u) = o (limitValue v) := by
  cases obs.finite with
  | absent h => rw [h, h]
  | linear l =>
    rw [limitValue_eq hu, limitValue_eq hv, obs.at_chain l _ hu, obs.at_chain l _ hv,
      probe_realizeChain_limit hu u0 rfl, probe_realizeChain_limit hv v0 rfl]
    exact probe_delayed_increments hu hv v0 k shift _

/-- Pointwise density at the query also survives the delay, including an
undefined density at an atom with divergent charge. -/
theorem density_limitValue_delayed {u v : ℕ → Option (D ℝ)} {s t : ℕ → Model ℝ}
    (hu : Approximates u s) (hv : Approximates v t) (u0 : u 0 = some .zero) (v0 : v 0 = some .zero)
    (k : ℕ) (shift : ∀ n, s (n+k) = t n) (x : Option ℝ) :
    densityAtValue (limitValue u) x = densityAtValue (limitValue v) x := by
  cases x with
  | none => rw [densityAt_none_right, densityAt_none_right]
  | some x =>
    have sup : (⨆ n, s n) = ⨆ n, t n := le_antisymm
      (iSup_le fun n => (hu.1 (Nat.le_add_right n k)).trans ((shift n).symm ▸ le_iSup t n))
      (iSup_le fun n => shift n ▸ le_iSup s (n+k))
    rw [limitValue_eq hu, limitValue_eq hv, density_realizeChain hu rfl x (by rw [hu.zero_model u0]; rfl),
      density_realizeChain hv rfl x (by rw [hv.zero_model v0]; rfl), sup]

end QSym.Distribution.Atomic
