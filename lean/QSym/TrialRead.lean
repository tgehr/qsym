import QSym.TrialMoments
import QSym.TrialPath

/-! Polynomial probes of the stopping time, successes and misses.
Carry the whole table through the probe. This also covers products of
different registers driven by the same trials. -/
noncomputable section
namespace QSym.TrialRead
open GeometricScope Distribution Distribution.Atomic GeometricBind TrialMoments WalkTrials

abbrev Table := ℕ → ℕ → ℕ → ℕ → ℝ

def Valid (q p : ℝ) (f : ℕ → ℕ → ℝ) (G : Table) : Prop :=
  ∀ n t s u : ℕ, HasSum (fun i : ℕ => (1-q)*q^i*((i:ℝ)^n * (i.choose 2:ℝ)^t *
      bin p i (fun j => (j:ℝ)^s * (↑(i-j:ℕ):ℝ)^u * f i j))) (G n t s u)

theorem initial (a b c d : ℕ) (hb : 0 < b) (hd : 0 < d) :
    Valid (rate a b) (rate c d) (fun _ _ => 1) (TrialMoments.moment a b c d) := by
  intro n t s u
  simpa only [mul_one] using TrialMoments.moments a b c d hb hd n t s u

def Factor (f : ℕ → ℕ → ℝ) (T : Table → Table) : Prop :=
  ∀ (q p : ℝ) (g : ℕ → ℕ → ℝ) (G : Table), Valid q p g G →
    Valid q p (fun i j => f i j * g i j) (T G)

variable {f g : ℕ → ℕ → ℝ} {T U : Table → Table}

theorem Factor.fixed (c : ℝ) : Factor (fun _ _ => c) (fun G n t s u => c * G n t s u) := by
  intro q p g G h n t s u
  convert (h n t s u).mul_left c using 1
  funext i
  simp only [bin, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem Factor.index : Factor (fun i _ => (i:ℝ)) (fun G n t s u => G (n+1) t s u) := by
  intro q p g G h n t s u
  convert h (n+1) t s u using 1
  funext i
  simp only [bin, pow_succ, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem Factor.choose : Factor (fun i _ => (i.choose 2:ℝ)) (fun G n t s u => G n (t+1) s u) := by
  intro q p g G h n t s u
  convert h n (t+1) s u using 1
  funext i
  simp only [bin, pow_succ, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem Factor.hits : Factor (fun _ j => (j:ℝ)) (fun G n t s u => G n t (s+1) u) := by
  intro q p g G h n t s u
  convert h n t (s+1) u using 1
  funext i
  simp only [bin, pow_succ, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem Factor.misses :
    Factor (fun i j => (↑(i-j:ℕ):ℝ)) (fun G n t s u => G n t s (u+1)) := by
  intro q p g G h n t s u
  convert h n t s (u+1) using 1
  funext i
  simp only [bin, pow_succ, mul_assoc]

theorem Factor.add (a : Factor f T) (b : Factor g U) :
    Factor (fun i j => f i j + g i j) (fun G n t s u => T G n t s u + U G n t s u) := by
  intro q p v G h n t s u
  convert (a q p v G h n t s u).add (b q p v G h n t s u) using 1
  funext i
  simp only [bin, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem Factor.right (h : Factor f T) (c : ℝ) :
    Factor (fun i j => f i j * c) (fun G n t s u => T G n t s u * c) := by
  intro q p v G h' n t s u
  convert (h q p v G h' n t s u).mul_right c using 1
  funext i
  simp only [bin, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem Factor.mul (a : Factor f T) (b : Factor g U) :
    Factor (fun i j => f i j * g i j) (fun G => T (U G)) := by
  intro q p v G h
  simpa only [mul_assoc] using a q p _ _ (b q p v G h)

theorem readsPoly {α : Type} (a b c d : ℕ) (hb : 0 < b) (hd : 0 < d)
    (g : ℕ → ℕ → C α) (t : α → Option ℝ)
    (h : Factor f T) (hg : ∀ i j, Reads (g i j) t (f i j)) :
    Reads (draw (rate a b) (fun i => trials i (rate c d) (g i))) t
      (T (TrialMoments.moment a b c d) 0 0 0 0) := by
  have h0 := h _ _ _ _ (initial a b c d hb hd) 0 0 0 0
  simp only [pow_zero, mul_one, one_mul] at h0
  unfold Reads at *
  rw [draw_probe]
  apply Summation.of_hasSum _ _ _ _ _ h0.summable.norm h0
  intro i
  have hi : probe (trials i (rate c d) (g i)) t = some (bin (rate c d) i (f i)) := by
    rw [probe_trials]
    unfold Recursion.Walk.total bin
    apply Recursion.Walk.finite_values
    intro j _
    dsimp only
    rw [hg]
    rfl
  rw [hi]
  rfl

#qsym_check_axioms readsPoly
#qsym_check_axioms Factor.index
#qsym_check_axioms Factor.hits
#qsym_check_axioms Factor.misses
#qsym_check_axioms Factor.choose
#qsym_check_axioms Factor.fixed
#qsym_check_axioms Factor.add
#qsym_check_axioms Factor.right
#qsym_check_axioms Factor.mul
end QSym.TrialRead
