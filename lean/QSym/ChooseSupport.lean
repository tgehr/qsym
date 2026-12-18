import QSym.BinaryWalk
import QSym.AutomatonReport
import QSym.GeometricLaw

/-! A binomial coefficient carries its own finite support.  The remaining
weight and outcome must be total on the entire natural-number domain.
This is a terminal observation law, since an arbitrary partial test can
still fail at a point with weight zero. -/
noncomputable section
namespace QSym.Distribution.BinaryWalk
open Finset

def chooseAtoms {α : Type} (n : ℕ) (w : ℕ → ℝ) (v : ℕ → α) : Option (D α) :=
  seriesD fun k => ((n.choose k : ℝ) * w k) •ᵐ δᵐ (v k)

theorem pair_chooseAtoms {α : Type} (n : ℕ) (w : ℕ → ℝ) (v : ℕ → α) (t : α → ℝ) :
    (chooseAtoms n w v).bind (fun d => integrate d (fun x => some (t x))) =
      some (∑ k ∈ range (n+1), (n.choose k : ℝ) * w k * t (v k)) := by
  change Atomic.probe (chooseAtoms n w v) _ = _
  rw [chooseAtoms, seriesD, Atomic.probe_nat_sum,
      Summation.finite_support _ norm_zero (range (n+1))]
  · simp [Summation.finite, Atomic.probe, integrate, Value.mul]
  · intro i hi
    simp [Atomic.probe, integrate, Value.mul, Nat.choose_eq_zero_of_lt
      (show n < i from Nat.le_of_not_gt (mt mem_range.mpr hi))]

theorem chooseSupport (n : ℕ) (w : ℕ → ℝ) (v : ℕ → ℕ) :
    TotalEq (atoms (n+1) (fun k => (n.choose k : ℝ) * w k) v) (chooseAtoms n w v) := by
  intro t
  rw [pair_atoms, pair_chooseAtoms]

variable {n : ℕ} {w : ℕ → ℝ} {v : ℕ → ℕ}

theorem normalizedChoose {d : Option (D ℕ)}
    (h : Normalized d (atoms (n+1) (fun k => (n.choose k : ℝ) * w k) v)) :
    Normalized d (chooseAtoms n w v) := by
  obtain ⟨z, hz, mass, eq⟩ := h
  exact ⟨z, hz, mass, fun t => (eq t).trans (chooseSupport n w v t)⟩

theorem markedChoose {d : Option (D (D ℕ))}
    (h : Marked 0 d (atoms (n+1) (fun k => (n.choose k : ℝ) * w k) v)) :
    Marked 0 d (chooseAtoms n w v) :=
  ⟨Automaton.report (chooseSupport n w v) h.1,
    fun t => (h.2.1 t).trans (chooseSupport n w v t), h.2.2⟩

#qsym_check_axioms pair_chooseAtoms
#qsym_check_axioms chooseSupport
#qsym_check_axioms normalizedChoose
#qsym_check_axioms markedChoose

end QSym.Distribution.BinaryWalk
