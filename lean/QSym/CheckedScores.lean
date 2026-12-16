import QSym.RawObservation
import QSym.LinearObservation
import QSym.Nested

/-! Identify a checked law by comparing its action on an arbitrary score
with the action of an independently reconstructed law. The conditional
can have an arbitrary unit-mass success branch. -/
noncomputable section
namespace QSym.Distribution

private theorem matching_scores {a b : Option (D α)} (eq : observeWith a = observeWith b) :
    TotalEq a b := by
  intro f
  have h := congrArg (fun z : Option ((α → Option ℝ) → Option ℝ) =>
    z.bind (· (fun y => some (f y)))) eq
  simpa only [observeWith, Option.some_bind, mass_weight_test] using h

theorem checked_scores {α : Type} (a : Option (D (D α))) (p : Option Bool)
    (d : Option (D α)) (hp : Binding.definedValue p = some true)
    (hm : massValue d = some 1)
    (eq : observeWith a = observeWith (Binding.conditionalValue p
      (tagSuccess d) (some (.dirac .zero)))) :
    let kept := if p = some true then d else zeroValue
    let error : ℝ := if p = some true then 0 else 1
    Normalized a (withFailure kept error) ∧ TotalEq a (withFailure kept error) := by
  have same := matching_scores eq
  have conclude {b : Option (D (D α))} (mass : massValue a = some 1)
      (h : TotalEq a b) : Normalized a b ∧ TotalEq a b := by
    obtain ⟨z,hz,hz',he⟩ := normalized_self_of_unit mass
    exact ⟨⟨z,hz,hz',fun f => (he f).trans (h f)⟩,h⟩
  cases p with
  | none => simp [Binding.definedValue] at hp
  | some raw =>
    cases raw with
    | false =>
      apply conclude (same.mass.trans rfl)
      intro f
      refine (same f).trans ?_
      change some (f .zero) = some (0 + 1 * f .zero)
      simp
    | true =>
      have h : massValue (tagSuccess d) = some 1 := by
        unfold tagSuccess
        rw [mass_bind_test, mass_weight_test]
        exact hm
      apply conclude (same.mass.trans h)
      intro f
      refine (same f).trans ?_
      simp only [if_true, withFailure, integrate_addValue]
      change _ = Value.add _ (some (0 * f .zero))
      rw [zero_mul, Value.add_zero_right]
      rfl
end QSym.Distribution
