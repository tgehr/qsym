import QSym.Convolution
import QSym.DistributionBindObservation

/-!
Bounded measurable observations commute with a deterministic pushforward.
The map is applied after sampling, so a scalar law can be presented in
coordinates without re-running the scalar computation for each component.
-/
noncomputable section
namespace QSym.Distribution

def ImageEq {α : Type} [MeasurableSpace α] (d e : Option (D α)) : Prop :=
  ∀ f : α → ℝ, Measurable f → (∃ C, ∀ x, ‖f x‖ ≤ C) →
    (d.bind fun a => integrate a (fun x => some (f x))) =
      (e.bind fun a => integrate a (fun x => some (f x)))

namespace ImageEq
variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β]

theorem mass {d e : Option (D α)} (h : ImageEq d e) :
    massValue d = massValue e :=
  h (fun _ => 1) measurable_const ⟨‖(1 : ℝ)‖, fun _ => le_rfl⟩

theorem ofReal {d e : Option (D ℝ)} (h : BoundedEq d e) : ImageEq d e := h

def image (g : α → β) (d : Option (D α)) : Option (D β) :=
  bindValue d (some fun x => some (.dirac (g x)))

omit [MeasurableSpace α] [MeasurableSpace β] in
private theorem test (d : Option (D α)) (g : α → β) (f : β → ℝ) :
    ((image g d).bind fun a => integrate a (fun y => some (f y))) =
      (d.bind fun a => integrate a (fun x => some (f (g x)))) := by
  cases d with
  | none => rfl
  | some d => exact integrate_bind d (fun x => some (.dirac (g x))) (fun y => some (f y))

omit [MeasurableSpace α] [MeasurableSpace β] in
theorem image_mass (g : α → β) (d : Option (D α)) :
    massValue (image g d) = massValue d := test d g (fun _ => 1)

theorem push {d e : Option (D α)} (g : α → β) (hg : Measurable g) (h : ImageEq d e) :
    ImageEq (image g d) (image g e) := by
  intro f hf hb
  rw [test, test]
  exact h (f ∘ g) (hf.comp hg) (by obtain ⟨C,hC⟩ := hb; exact ⟨C, fun x => hC (g x)⟩)

def singleton (x : α) : Fin 1 → α := Fin.cases x Fin.elim0

theorem row {d e : Option (D α)} (h : ImageEq d e) :
    ImageEq (bindValue d (some fun x => some (.dirac (singleton x)))) (image singleton e) := by
  refine push _ ?_ h
  apply measurable_pi_lambda
  intro i
  fin_cases i
  exact measurable_id

open Readable in
theorem row_eval {a : Binding.Ty} [MeasurableSpace a.denote] {Γ : List Binding.Ty}
    {d : Binding.Expr Γ (.distribution a)} {ξ : QSym.Env} {ρ : Binding.Env Γ}
    {e : Option (D a.denote)} (h : ImageEq (α := a.denote) (d.evalDirect ξ ρ) e) :
    ImageEq (α := Fin 1 → a.denote) ((bindD (b := .vector a 1) d (lam a fun x => δ (vector a [useVar x]))).evalDirect ξ ρ)
      (image singleton e) := row h

end ImageEq
end QSym.Distribution
