import QSym.Binding
import QSym.DistributionAtomRows

/-! A source with deferred rows forms a distribution before its individual
rows are tested. Binding any supplied kernel preserves this definedness,
including when some rows fail or have infinite mass. -/
noncomputable section
namespace QSym.Distribution

inductive DeferredRows : Option (D α) → Prop where
  | zero : DeferredRows (some (.zero : D α))
  | density (w : ℝ → Option ℝ) (v : ℝ → Option α) : DeferredRows (some (.density w v))
  | integral (k : ℝ → D α) : DeferredRows (some (.integral k))
  | sum (k : ℤ → D α) : DeferredRows (some (.sum k))

namespace DeferredRows

theorem defined {d : Option (D α)} (h : DeferredRows d) : Binding.definedValue d = some true := by
  cases h <;> rfl

theorem lebesgue : DeferredRows lebesgueValue := density _ _

theorem weighted {d : Option (D α)} (h : DeferredRows d) (f : α → Option ℝ) :
    DeferredRows (weightValue (some f) d) := by
  cases h with
  | zero => exact zero
  | density _ _ => exact density _ _
  | integral _ => exact integral _
  | sum _ => exact sum _

theorem bindValue' {d : Option (D α)} (h : DeferredRows d) (k : α → Option (D β)) :
    DeferredRows (bindValue d (some k)) := by
  cases h with
  | zero => exact zero
  | density _ _ => exact integral _
  | integral _ => exact integral _
  | sum _ => exact sum _

private theorem realRows (rows : ℝ → D ℝ) : DeferredRows (some (GraphFibre.realIntegralRows rows)) := by
  unfold GraphFibre.realIntegralRows
  split
  · unfold GraphFibre.inLebesgueCoordinates
    dsimp only
    split <;> exact density _ _
  · split
    · exact density _ _
    · split
      · exact density _ _
      · exact integral _

theorem realBindValue' {d : Option (D α)} (h : DeferredRows d) (k : α → Option (D ℝ)) :
    DeferredRows (GraphFibre.realBindValue d (some k)) := by
  cases h with
  | zero => exact zero
  | density _ _ => exact realRows _
  | integral _ => exact realRows _
  | sum _ => exact sum _

theorem integralValue' (k : ℝ → Option (D α)) : DeferredRows (integralValue (some k)) := integral _

theorem realIntegralValue' (k : ℝ → Option (D ℝ)) : DeferredRows (GraphFibre.realIntegralValue (some k)) :=
  realRows _

theorem sumValue' (k : ℤ → Option (D α)) : DeferredRows (sumValue (some k)) := sum _

theorem sumNatValue' (k : ℕ → Option (D α)) : DeferredRows (sumNatValue (some k)) := sum _

end DeferredRows
end QSym.Distribution
