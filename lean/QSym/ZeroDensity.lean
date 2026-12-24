import QSym.DistributionRange
import QSym.DistributionSum
import QSym.DistributionSequentialModel
import QSym.Region
import QSym.DistributionNullSupportModel
import QSym.LinearObservation
import QSym.IntegrationLaws
import QSym.FactorialLaw

/-! Conditions on a variable as decisions. -/
namespace QSym.Distribution

-- Expose the exceptional branch without evaluating any unchosen terms.
theorem not_nonzero_eq_zero (x : ℝ) :
    Value.not (Value.nonzero (some x)) = some (decide (x = 0)) := by
  by_cases h : x = 0 <;> simp [h, Value.not, Value.nonzero]

theorem and_decisions (p q : Prop) [Decidable p] [Decidable q] :
    Value.and (some (decide p)) (some (decide q)) = some (decide (p ∧ q)) := by
  by_cases h : p <;> simp [h, Value.and]

end QSym.Distribution
