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

/-- When the success mass vanishes we report the zero integral. When
it is positive the reported number is also the conditional expectation. -/
def CheckedMean (a : Option (D (D α))) (f : α → ℝ) (value : Option ℝ) : Prop :=
  let success := bindValue a (some some)
  ∃ v : ℝ, value = some v ∧ RawIntegral success f v ∧
    (ConditionalMean success f v ∨ (massValue success = some 0 ∧ v = 0))

private theorem join_observation (a : Option (D (D α))) (g : α → Option ℝ) :
    (bindValue a (some some)).bind (fun b => integrate b g) =
      (observeWith a).bind (· (fun b => integrate b g)) := by
  simp only [observeWith, Option.some_bind, mass_weight_test]
  cases a with
  | none => rfl
  | some d => exact integrate_bind d some g

theorem checked_mean {α : Type} (a : Option (D (D α))) (p : Option Bool)
    (d : Option (D α)) (f : α → ℝ) (m : Option ℝ) (hp : Binding.definedValue p = some true)
    (hm : massValue d = some 1) (hd : Binding.definedValue m = some true)
    (hi : massValue (weightValue (some fun x => some (f x)) d) = m)
    (eq : observeWith a = observeWith (Binding.conditionalValue p
      (tagSuccess d) (some (.dirac .zero)))) :
    CheckedMean a f (if p = some true then m else some 0) := by
  have project (g : α → Option ℝ) := (join_observation a g).trans
    (congrArg (fun z => Option.bind z (· (fun b => integrate b g))) eq)
  cases p with
  | none => simp [Binding.definedValue] at hp
  | some raw =>
    cases raw with
    | false =>
      refine ⟨0, rfl, ?_, .inr ⟨?_, rfl⟩⟩
      · refine (project (fun x => some (f x))).trans ?_
        simp only [observeWith, Option.some_bind, mass_weight_test]
        rfl
      · refine (project (fun _ => some 1)).trans ?_
        simp only [observeWith, Option.some_bind, mass_weight_test]
        rfl
    | true =>
      have scores (g : α → Option ℝ) :
          (bindValue a (some some)).bind (fun b => integrate b g) =
          d.bind (fun b => integrate b g) := by
        refine (project g).trans ?_
        change massValue (weightValue _ (tagSuccess d)) = _
        rw [mass_weight_test]
        cases d with
        | none => rfl
        | some b => exact integrate_bind b (fun x => some (.dirac (.dirac x))) (fun k => integrate k g)
      obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp (Option.some.inj hd)
      have mass : massValue (bindValue a (some some)) = some 1 :=
        (scores (fun _ => some 1)).trans hm
      rw [mass_weight_test] at hi
      have h := (scores (fun x => some (f x))).trans (hi.trans hv)
      refine ⟨v,hv,h,.inl ⟨1, by norm_num, mass, ?_⟩⟩
      rwa [one_mul]
end QSym.Distribution
