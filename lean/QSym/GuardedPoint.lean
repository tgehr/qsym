import QSym.RawObservation

/-! One arm of an observation returns a unit law, the other is rejection.
Preserve the distinction between empty evidence and a partial guard. -/
namespace QSym.Distribution

theorem guarded_unit {α : Type} (p : Option Bool) (live : Bool) (d : Option (D α))
    (hp : Binding.definedValue p = some true) (hm : massValue d = some 1) :
    let source := Binding.conditionalValue p (if live then d else zeroValue) (if live then zeroValue else d)
    let answer := if p = some live then d else zeroValue
    let error : ℝ := if p = some live then 0 else 1
    ((Normalized source answer ∨ TotalEq source zeroValue ∧ answer = zeroValue) ∧
      FailureShare source source error) ∧
    (TotalEq source answer ∧ FailureMass source source 0) := by
  have hz : massValue (zeroValue (α := α)) = some 0 := by simpa using mass_zeroValue (α := α)
  have active : (Normalized d d ∨ TotalEq d zeroValue ∧ d = zeroValue) ∧ FailureShare d d 0 :=
    ⟨.inl (normalized_self_of_unit hm), 1, 1, hm, hm, zero_le_one, le_rfl, by simp⟩
  have inactive : (Normalized (zeroValue (α := α)) zeroValue ∨ TotalEq (zeroValue (α := α)) zeroValue ∧
      (zeroValue (α := α)) = zeroValue) ∧ FailureShare (zeroValue (α := α)) (zeroValue (α := α)) 1 :=
    ⟨.inr ⟨fun _ => rfl, rfl⟩, 0, 0, hz, hz, le_rfl, le_rfl, by simp⟩
  cases p with
  | none => simp [Binding.definedValue] at hp
  | some b =>
    cases b <;> cases live
    · exact ⟨active, fun _ => rfl, 1, 1, hm, hm, zero_le_one, le_rfl, by simp⟩
    · exact ⟨inactive, fun _ => rfl, 0, 0, hz, hz, le_rfl, le_rfl, by simp⟩
    · exact ⟨inactive, fun _ => rfl, 0, 0, hz, hz, le_rfl, le_rfl, by simp⟩
    · exact ⟨active, fun _ => rfl, 1, 1, hm, hm, zero_le_one, le_rfl, by simp⟩

end QSym.Distribution
