import QSym.DistributionAbsorption

/-! In the flat approximation, evaluating a fork needs both operands. A
cycle of such demands remains undefined at every finite unrolling, even
when an edge on the cycle has zero weight. -/
namespace QSym.Distribution.Atomic

def AbsorptionRow.stalledStep (r : AbsorptionRow n α) (s : Fin n → Bool) : Bool :=
  match r with
  | .stop _ | .reject => false
  | .advance _ j => s j
  | .fork _ _ j l => s j || s l

theorem absorption_stalled {ι α : Type}
    (f : (ι → Option (D α)) → Option (ι → Option (D α)))
    (states : Fin n → ι) (rows : Fin n → AbsorptionRow n α)
    (source : ∀ k i, (f k).bind (· (states i)) = (rows i).run (fun j => k (states j)))
    (s : Fin n → Bool) (closed : ∀ i, s i = true → (rows i).stalledStep s = true)
    (d : ℕ) (i : Fin n) (hs : s i = true) : Recursion.iterate f d (states i) = none := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    simp only [Recursion.iterate, source]
    have h := closed i hs
    cases r : rows i with
    | stop | reject => simp [r, AbsorptionRow.stalledStep] at h
    | advance q j =>
      have hj : s j = true := by simpa [r, AbsorptionRow.stalledStep] using h
      cases q <;> simp [AbsorptionRow.run, ih j hj, scaleValue]
    | fork p q j l =>
      rw [r] at h
      obtain hj | hl := Bool.or_eq_true_iff.mp h
      · simp [AbsorptionRow.run, ih j hj, scaleValue, addValue]
      · cases hz : Recursion.iterate f d (states j) <;>
          simp [AbsorptionRow.run, ih l hl, hz, scaleValue, addValue]

end QSym.Distribution.Atomic
