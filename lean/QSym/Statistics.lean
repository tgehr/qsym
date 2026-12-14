import QSym.Collected
import QSym.DistributionWeightObservation

/-! A mass or first moment may be computable even when the full pushforward
measure cannot be presented in closed form. These statements use the
original measure, with no density reconstruction assumption. -/
namespace QSym.Distribution

theorem mean_of_masses {d : Option (D α)} {f : α → ℝ} {v : ℝ} (z m : ℝ)
    (mass : massValue d = some z)
    (moment : massValue (weightValue (some fun x => some (f x)) d) = some m)
    (positive : 0 < z) (result : m = z * v) : ConditionalMean d f v := by
  rw [mass_weight_test, result] at moment
  exact ⟨z, positive, mass, moment⟩

/-- Both successes and errors survive conditioning. The fraction of failures
is one minus the surviving success fraction. For a zero measure PSI uses the
separate convention that the error probability is one. -/
def FailureShare (all : Option (D α)) (success : Option (D β)) (p : ℝ) : Prop :=
  ∃ z s : ℝ, massValue all = some z ∧ massValue success = some s ∧
    0 ≤ s ∧ s ≤ z ∧ p = if z = 0 then 1 else 1 - s / z

macro "qsym_stat " proof:term:arg eqn:term:arg value:ident : tactic => `(tactic| (
  have h := $proof
  rw [← $eqn] at h
  unfold $value at h
  refine Eq.trans h ?_
  qsym_collect_casts
  qsym_collect_pairing
))

end QSym.Distribution
