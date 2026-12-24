import QSym.GaussianPartition
import QSym.BoundedImage
import QSym.NestedBounded
import QSym.KnownValue

/-! Reports on a program from a report on a part of it. The part is known to be
another program, whose law has been shown. -/
noncomputable section
namespace QSym.Distribution

variable {α : Type} {a b c : Option (D ℝ)}

theorem BoundedEq.of_eq (h : a = b) (p : BoundedEq b c) : BoundedEq a c := h ▸ p
theorem BoundedNormalized.of_eq (h : a = b) (p : BoundedNormalized b c) : BoundedNormalized a c := h ▸ p
theorem Normalized.of_eq {a b c : Option (D α)} (h : a = b) (p : Normalized b c) : Normalized a c := h ▸ p
theorem MarkedBoundedEq.of_eq {a b c : Option (D (D ℝ))} (h : a = b) (p : MarkedBoundedEq b c) : MarkedBoundedEq a c := h ▸ p

theorem TotalEq.markedBounded {a b : Option (D (D ℝ))} (h : TotalEq a b) : MarkedBoundedEq a b := fun f _ _ => h f

/-! A positive factor changes the evidence only. -/
section
variable {d e : Option (D α)} {w : Option ℝ} {q : ℝ}

private theorem scaled_mass {z : ℝ} (hw : w = some q) (h : massValue d = some z) : massValue (scaleValue w d) = some (q * z) := by
  rw [mass_scaleValue, h, hw]; rfl

private theorem scaled_test (hw : w = some q) (hq : 0 < q) (z : ℝ) (f : α → Option ℝ) :
    (scaleValue (some (q * z)⁻¹) (scaleValue w d)).bind (fun d => integrate d f) = (scaleValue (some z⁻¹) d).bind (fun d => integrate d f) := by
  subst hw
  rw [integrate_scaleValue, integrate_scaleValue, integrate_scaleValue]
  cases d.bind (fun d => integrate d f) with
  | none => rfl
  | some v =>
    show some ((q * z)⁻¹ * (q * v)) = some (z⁻¹ * v)
    rw [mul_inv, mul_assoc, mul_left_comm z⁻¹, ← mul_assoc, inv_mul_cancel₀ hq.ne', one_mul]

theorem Normalized.scaled (hw : w = some q) (hq : 0 < q) (h : Normalized d e) : Normalized (scaleValue w d) e := by
  obtain ⟨z, hz, hm, ht⟩ := h
  exact ⟨q * z, mul_pos hq hz, scaled_mass hw hm, fun f => (scaled_test hw hq z _).trans (ht f)⟩

theorem BoundedNormalized.scaled (hw : w = some q) (hq : 0 < q) (h : BoundedNormalized a c) : BoundedNormalized (scaleValue w a) c := by
  obtain ⟨z, hz, hm, ht⟩ := h
  exact ⟨q * z, mul_pos hq hz, scaled_mass hw hm, fun f hf hb => (scaled_test hw hq z _).trans (ht f hf hb)⟩
end

/-- A returned law. Its presentation is known, because that of the program is. -/
theorem returnedLaw {m k : Option (D (D ℝ))} {x : Option (D ℝ)} (h : m = k) (hk : k.isSome = true) (hx : (withFailure x 0).isSome = true) (p : MarkedBoundedEq k (withFailure x 0)) :
    ViewNormalized (lawView markedView) (diracValue (diracValue m)) (withFailure (diracValue (withFailure x 0)) 0) ∧
    ViewEq (lawView markedView) (diracValue (diracValue m)) (withFailure (diracValue (withFailure x 0)) 0) :=
  checkedBoundedPoint ((congrArg Option.isSome h).trans hk) hx (p.of_eq h)

theorem ImageEq.image_unit {β : Type} (g : α → β) {e : Option (D α)} (h : massValue e = some 1) : massValue (image g e) = some 1 :=
  (image_mass g e).trans h

#qsym_check_axioms Normalized.scaled
#qsym_check_axioms BoundedNormalized.scaled
#qsym_check_axioms returnedLaw
end QSym.Distribution
