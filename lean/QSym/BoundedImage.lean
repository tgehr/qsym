import QSym.Convolution
import QSym.DistributionBindObservation
import QSym.LinearTests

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

/- A total map sends total tests to total tests. The map need not be
measurable when the scalar report already proves this stronger relation. -/
omit [MeasurableSpace α] [MeasurableSpace β] in
theorem normalized (g : α → β) {d e : Option (D α)} (h : Normalized d e) :
    Normalized (image g d) (image g e) := by
  obtain ⟨z, hz, hm, ht⟩ := h
  refine ⟨z, hz, (image_mass g d).trans hm, ?_⟩
  intro f
  rw [integrate_scaleValue, test, test]
  have eq := ht (f ∘ g)
  rw [integrate_scaleValue] at eq
  exact eq

open Readable
variable {a b : Binding.Ty} {Γ : List Binding.Ty} {ξ : QSym.Env} {ρ : Binding.Env Γ}
  {d : Binding.Expr Γ (.distribution a)} {g : a.denote → b.denote}
  {e : Option (D a.denote)}

theorem normalized_eval {k : Binding.Expr Γ (.arrow a (.distribution b))}
    (hk : k.evalDirect ξ ρ = some (fun x => some (.dirac (g x))))
    (h : Normalized (d.evalDirect ξ ρ) e) :
    Normalized ((bindD d k).evalDirect ξ ρ) (image g e) := by
  change Normalized (bindValue _ (k.evalDirect ξ ρ)) _
  rw [hk]
  exact normalized g h

theorem checked_eval {k : Binding.Expr Γ (.arrow a (.distribution (.distribution b)))}
    (hk : k.evalDirect ξ ρ = some (fun x => some (.dirac (.dirac (g x)))))
    (h : Normalized (d.evalDirect ξ ρ) e) :
    Normalized ((bindD d k).evalDirect ξ ρ) (withFailure (image g e) 0) := by
  change Normalized (bindValue _ (k.evalDirect ξ ρ)) _
  rw [hk]
  obtain ⟨z, hz, hm, ht⟩ := normalized (fun x => Presentation.dirac (g x)) h
  refine ⟨z, hz, hm, ?_⟩
  intro f
  refine (ht f).trans ?_
  rw [test, withFailure, integrate_addValue]
  change _ = Value.add ((image Presentation.dirac (image g e)).bind
    (fun u => integrate u (fun x => some (f x)))) (some (0 * f .zero))
  rw [zero_mul, Value.add_zero_right, test, test]

end ImageEq

namespace Normalized

theorem of_total {α : Type} {d e p : Option (D α)} (h : TotalEq d e) (t : Normalized e p) :
    Normalized d p := by
  obtain ⟨z, hz, hm, ht⟩ := t
  refine ⟨z, hz, h.mass.trans hm, ?_⟩
  intro f
  rw [← ht f, integrate_scaleValue, integrate_scaleValue, h f]

open Readable
variable {a : Binding.Ty} {Γ : List Binding.Ty} {ξ : QSym.Env} {ρ : Binding.Env Γ}
  {u v : Binding.Expr Γ (.distribution a)} {p : Option (D a.denote)}

theorem add_null_left (hz : TotalEq (u.evalDirect ξ ρ) zeroValue)
    (h : Normalized (v.evalDirect ξ ρ) p) :
    Normalized ((addD u v).evalDirect ξ ρ) p :=
  of_total (Distribution.add_null_left hz (fun _ => rfl)) h

theorem add_null_right (hz : TotalEq (v.evalDirect ξ ρ) zeroValue)
    (h : Normalized (u.evalDirect ξ ρ) p) :
    Normalized ((addD u v).evalDirect ξ ρ) p :=
  of_total (Distribution.add_null_right (fun _ => rfl) hz) h

end Normalized
end QSym.Distribution
