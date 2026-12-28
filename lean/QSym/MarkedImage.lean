import QSym.BoundedImage

noncomputable section
namespace QSym.Distribution

/-! The relations of laws on rows, for bounded measurable tests: under the
condition that the program returns, and with marks for its results. -/
section
variable {α : Type} [MeasurableSpace α]

def ImageNormalized (d e : Option (D α)) : Prop := ∃ z, 0 < z ∧ massValue d = some z ∧ ImageEq (scaleValue (some z⁻¹) d) e

def MarkedImageEq (d e : Option (D (D α))) : Prop := ∀ f : D α → ℝ, Measurable (fun x => f (.dirac x)) → (∃ C, ∀ x, ‖f (.dirac x)‖ ≤ C) →
  (d.bind fun a => integrate a fun x => some (f x)) = e.bind fun a => integrate a fun x => some (f x)

theorem MarkedImageEq.mass {d e : Option (D (D α))} (h : MarkedImageEq d e) : massValue d = massValue e :=
  h (fun _ => 1) measurable_const ⟨‖(1 : ℝ)‖, fun _ => le_rfl⟩

def MarkedImageNormalized (d e : Option (D (D α))) : Prop := ∃ z, 0 < z ∧ massValue d = some z ∧ MarkedImageEq (scaleValue (some z⁻¹) d) e

end

end QSym.Distribution
