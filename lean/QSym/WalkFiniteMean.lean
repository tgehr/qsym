import QSym.WalkTrials

/-! Keep a conditional mean as a finite weighted sum when the next
observation is not polynomial in this row's count. Each continuation
must give a defined reading, even at points with zero weight. -/
noncomputable section
namespace QSym.WalkFiniteMean
open Distribution Distribution.Atomic GeometricBind GeometricScope WalkTrials

variable {α : Type}

def sum (n : ℕ) (w f : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n+1), w i * f i

private theorem observe (n : ℕ) (w : ℕ → ℝ) (g : ℕ → C α) (t : α → Option ℝ)
    (f : ℕ → ℝ) (h : ∀ i, Reads (g i) t (f i)) :
    Reads (printed n w g) t (sum n w f) := by
  unfold Reads at *
  change (rangeRows (fun k => scaleValue (some (w k)) (g k)) (n+1)).bind (integrate · t) = _
  rw [pair_range]
  change Summation.finite _ (fun k => probe (scaleValue (some (w k)) (g k)) t) = _
  simp [probe_scale, h, Summation.finite, Value.mul, sum]

theorem weighted (n c d : ℕ) (hd : 0 < d) (g : ℕ → C α) (t : α → Option ℝ)
    (f : ℕ → ℝ) (h : ∀ i, Reads (g i) t (f i)) :
    Reads (trials n (rate c d) g) t
      (sum n (fun k => (n.choose k : ℝ) * (ratio c (c+d))^k * (ratio d (c+d))^(n-k)) f) := by
  rw [weights n c d hd g g (fun _ => rfl)]
  exact observe n _ g t f h

theorem fair (n : ℕ) (g : ℕ → C α) (t : α → Option ℝ)
    (f : ℕ → ℝ) (h : ∀ i, Reads (g i) t (f i)) :
    Reads (trials n (rate 1 1) g) t
      (sum n (fun k => (n.choose k : ℝ) * (1/2 : ℝ)^n) f) := by
  rw [WalkTrials.fair n g g (fun _ => rfl)]
  exact observe n _ g t f h

#qsym_check_axioms weighted
#qsym_check_axioms fair

end QSym.WalkFiniteMean
