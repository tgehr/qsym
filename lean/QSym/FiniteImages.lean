import QSym.NestedBounded
import QSym.IntervalSweep
import QSym.RecursionPick

/-! Integrating a finite choice that depends on a continuous parameter.
An integrable witness on each summand makes rearrangement valid even
though partial integration in general does not distribute over sums. -/
namespace QSym.Distribution.Uniform
open MeasureTheory
noncomputable section

def Images {α : Type} (unit : ℝ → α) (p : ℝ → ℝ) (k : ℝ → Option (D α)) (d : Option (D ℝ)) : Prop :=
  ∀ (f : α → ℝ), Measurable (fun x => f (unit x)) → (∃ C, ∀ x, ‖f (unit x)‖ ≤ C) →
    ∃ g : ℝ → ℝ, Integrable g ∧
      (∀ x, Value.mul (some (p x)) ((k x).bind fun r => integrate r (fun y => some (f y))) = some (g x)) ∧
      (d.bind fun r => integrate r (fun y => some (f (unit y)))) = some (∫ x, g x)

namespace Images
variable {α : Type} {unit : ℝ → α} {p : ℝ → ℝ} {k l : ℝ → Option (D α)} {d e : Option (D ℝ)}

theorem add (h : Images unit p k d) (j : Images unit p l e) :
    Images unit p (fun x => addValue (k x) (l x)) (addValue d e) := by
  intro f hf hb
  obtain ⟨g, hg, hu, hv⟩ := h f hf hb
  obtain ⟨g', hg', hu', hv'⟩ := j f hf hb
  refine ⟨fun x => g x + g' x, hg.add hg', ?_, ?_⟩
  · intro x
    rw [integrate_addValue, ← show Value.add (some (g x)) (some (g' x)) = some _ from rfl, ← hu x, ← hu' x]
    generalize (k x).bind _ = a
    generalize (l x).bind _ = b
    cases a <;> cases b <;> simp [Value.add,Value.mul,mul_add]
  · rw [integrate_addValue,hv,hv', integral_add hg hg']
    rfl

theorem scale (w : ℝ) (h : Images unit p k d) :
    Images unit p (fun x => scaleValue (some w) (k x)) (scaleValue (some w) d) := by
  intro f hf hb
  obtain ⟨g, hg, hu, hv⟩ := h f hf hb
  refine ⟨fun x => w * g x, hg.const_mul w, ?_, ?_⟩
  · intro x
    rw [integrate_scaleValue, ← show Value.mul (some w) (some (g x)) = some _ from rfl, ← hu x]
    generalize (k x).bind _ = a
    cases a <;> simp [Value.mul,mul_left_comm]
  · rw [integrate_scaleValue,hv,integral_const_mul]
    rfl

theorem linear (a b c t : ℝ) {u v : ℝ} (hab : a < b) (hc : c ≠ 0)
    (hu : min (c*a+t) (c*b+t) = u) (hv : max (c*a+t) (c*b+t) = v)
    (hk : ∀ x, k x = some (.dirac (unit (c*x+t)))) :
    Images unit (pdf a b) k (Convolution.law (pdf u v)) := by
  subst u; subst v
  intro f hf hb
  have hi : Integrable (fun x => pdf a b x * f (unit (c*x+t))) := by
    obtain ⟨C,hC⟩ := hb
    have hm : Measurable fun x => c*x+t := by fun_prop
    exact ((integrable a b).bdd_mul (hf.comp hm).aestronglyMeasurable
      ⟨C, fun x => hC (c*x+t)⟩).congr (Filter.Eventually.of_forall fun x => mul_comm _ _)
  refine ⟨_, hi, ?_, ?_⟩
  · intro x; rw [hk]; rfl
  · rw [← affine hab hc t _ hf hb, GraphFibre.realBind_total]
    exact Convolution.partial_of_integrable hi

theorem pairing (a b : ℝ) {q : ℝ → Option ℝ}
    (hp : ∀ x, q x = some (pdf a b x)) (h : Images unit (pdf a b) k d)
    (f : α → ℝ) (hf : Measurable fun x => f (unit x)) (hb : ∃ C, ∀ x, ‖f (unit x)‖ ≤ C) :
    ((bindValue (weightValue (some q) lebesgueValue) (some k)).bind
      fun r => integrate r (fun x => some (f x))) =
    (d.bind fun r => integrate r (fun x => some (f (unit x)))) := by
  obtain ⟨g, hg, hu, hv⟩ := h f hf hb
  rw [hv,Convolution.weight_law hp]
  change (bind (.density (fun x => some (pdf a b x)) some) k).bind _ = _
  rw [integrate_bind]
  change partialIntegral volume (fun x => Value.mul (some (pdf a b x))
    ((k x).bind fun r => integrate r (fun y => some (f y)))) = _
  simp_rw [hu]
  exact Convolution.partial_of_integrable hg

theorem report (a b : ℝ) {q : ℝ → Option ℝ} {k : ℝ → Option (D (D ℝ))}
    (hp : ∀ x, q x = some (pdf a b x)) (h : Images Presentation.dirac (pdf a b) k d) :
    MarkedBoundedEq (bindValue (weightValue (some q) lebesgueValue) (some k)) (withFailure d 0) := by
  intro f hf hb
  rw [Marks.with_failure_zero]
  exact pairing a b hp h f hf hb

theorem plain (a b : ℝ) {q : ℝ → Option ℝ} {k : ℝ → Option (D ℝ)}
    (hp : ∀ x, q x = some (pdf a b x)) (h : Images id (pdf a b) k d) :
    BoundedEq (GraphFibre.realBindValue (weightValue (some q) lebesgueValue) (some k)) d := by
  intro f hf hb
  rw [GraphFibre.realBind_total]
  exact pairing a b hp h f hf hb

private theorem bind_point (d : Option (D ℝ)) (k : ℝ → Option (D ℝ)) (f g : ℝ → ℝ)
    (point : ∀ x, k x = some (.dirac (g x))) :
    ((bindValue d (some k)).bind fun r => integrate r (fun x => some (f x))) =
      (d.bind fun r => integrate r (fun x => some (f (g x)))) := by
  cases d with
  | none => rfl
  | some r =>
    change (bind r k).bind _ = _
    rw [integrate_bind]
    simp_rw [point]
    rfl

/-- Composing real kernels requires totality of the intervening test. -/
theorem compose {r : Option (D ℝ)} {k l : ℝ → Option (D ℝ)}
    (point : ∀ x, ∃ y, l x = some (.dirac y))
    (h : BoundedEq (GraphFibre.realBindValue r (some fun x => bindValue (k x) (some l))) d) :
    BoundedEq (GraphFibre.realBindValue (GraphFibre.realBindValue r (some k)) (some l)) d := by
  choose g hg using point
  intro f hf hb
  rw [GraphFibre.realBind_total, bind_point _ _ _ g hg, GraphFibre.realBind_total,
    ← bind_point _ _ _ g hg, bindValue_assoc, ← GraphFibre.realBind_total]
  exact h f hf hb

macro "qsym_affine_choice_point" : tactic => `(tactic| (
  intro x
  norm_num [Functions.castQR, Functions.castZQ, Functions.castNZ, Function1.apply,
    massValue, integrate, bindValue, bind, Binding.conditionalValue, Value.nonzero, Value.not] <;> ring_nf
))

macro "qsym_affine_choice_total" : tactic => `(tactic| (
  intro x
  norm_num [Functions.castQR, Functions.castZQ, Functions.castNZ, Function1.apply]
))

#qsym_check_axioms compose
#qsym_check_axioms add
#qsym_check_axioms scale
#qsym_check_axioms linear
#qsym_check_axioms plain
#qsym_check_axioms report
end Images
end
end QSym.Distribution.Uniform
