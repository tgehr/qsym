import QSym.AxiomCheck
import QSym.DistributionAtomicKernel

/-! When each step consults only the preceding rank, the recursive
kernel stabilizes after one more unfolding than the starting rank.
The argument does not depend on the state space or the noise law. -/
noncomputable section
namespace QSym.Distribution
variable {ι α β : Type}

structure Ranked (n : ℕ) (F : (ι → Option (D α)) → Option (ι → Option (D α)))
    (σ : ℕ → β → ι) (terminal : β → Option (D α)) : Prop where
  stop : ∀ g x, (F g).bind (· (σ 0 x)) = terminal x
  reads : ∀ i, i < n → ∀ x g h, (∀ y, g (σ i y) = h (σ i y)) →
    (F g).bind (· (σ (i+1) x)) = (F h).bind (· (σ (i+1) x))

variable {n : ℕ} {F : (ι → Option (D α)) → Option (ι → Option (D α))}
variable {σ : ℕ → β → ι} {terminal : β → Option (D α)}

theorem Ranked.stable (h : Ranked n F σ terminal) (i : ℕ) (hi : i ≤ n) (x : β)
    (j : ℕ) (hj : i < j) :
    Recursion.iterate F j (σ i x) = Recursion.iterate F (i+1) (σ i x) := by
  induction i generalizing j x with
  | zero =>
    cases j with
    | zero => omega
    | succ j => simp only [Recursion.iterate, h.stop]
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j => exact h.reads i hi x _ _ (fun y => ih (by omega) y j (by omega))

/-- A defined mass witnesses that the stabilized approximant is present.
It need not already be normalized. -/
theorem Ranked.value (h : Ranked n F σ terminal) (s : β) {k : ℝ}
    (mass : massValue (Recursion.iterate F (n+1) (σ n s)) = some k) :
    ((Atomic.functionValue (some F)).bind (fun f => (some (σ n s)).bind f)) =
      Recursion.iterate F (n+1) (σ n s) := by
  cases e : Recursion.iterate F (n+1) (σ n s) with
  | none => rw [e] at mass; contradiction
  | some d =>
    have stable : ∀ j, n+1 ≤ j → Recursion.iterate F j (σ n s) = some d :=
      fun j hj => (h.stable n le_rfl s j hj).trans e
    change (Recursion.settle (fun j => Recursion.iterate F j (σ n s))).orElse
      (fun _ => Atomic.kernelValueAt (fun k y => (F k).bind (· y)) (σ n s)) = some d
    rw [Recursion.settle_eq_some (n+1) stable]
    rfl

#qsym_check_axioms Ranked.stable
#qsym_check_axioms Ranked.value

end QSym.Distribution
