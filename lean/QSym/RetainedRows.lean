import QSym.FilteredKernel

/-! A suffix which cannot change a retained observation contributes
only its mass. The mass of the whole chain witnesses the definedness
needed to propagate this fact through strict Lebesgue integration. -/
noncomputable section
namespace QSym.Distribution
open MeasureTheory
variable {α : Type} {p q : Option (D α)}

/-- Equality on total tests conditional on a finite source mass. -/
def Retained (p q : Option (D α)) : Prop := Value.Defined (massValue p) → TotalEq p q

namespace Retained

theorem finish (x : α) (h : TestsAt x p) :
    Retained p (scaleValue (massValue p) (diracValue (some x))) := by
  rintro ⟨z,hz⟩
  rw [hz]
  exact h.raw x z hz

theorem step {k l : ℝ → Option (D α)} {w : ℝ → Option ℝ}
    (h : ∀ t, Retained (k t) (l t)) :
    Retained (bindValue (weightValue (some w) lebesgueValue) (some k))
      (bindValue (weightValue (some w) lebesgueValue) (some l)) := by
  have hw : weightValue (some w) lebesgueValue = some (.density w some) := by
    simp [weightValue, weight, lebesgueValue, densityValue, Value.mul_one_left]
  rw [hw]
  intro hm f
  change Value.Defined ((bind (.density w some) k).bind fun d => integrate d (fun _ => some 1)) at hm
  rw [integrate_bind] at hm
  have finite : Value.Defined (partialIntegral volume
      (fun x => Value.mul (w x) (massValue (k x)))) := hm
  change (bind (.density w some) k).bind _ = (bind (.density w some) l).bind _
  rw [integrate_bind, integrate_bind]
  apply congrArg (integrate (.density w some))
  funext t
  exact h t ((Value.defined_mul ..).mp (((partialIntegral_defined_iff _ _).mp finite).1 t)).2 f

theorem raw (z : ℝ) (hm : massValue p = some z) (h : Retained p q) :
    TotalEq p q := h ⟨z,hm⟩

theorem normalize (z : ℝ) (hz : 0 < z) {r : Option ℝ} (hr : r = some z⁻¹)
    (hm : massValue p = some z) (h : Retained p q) :
    Normalized p (scaleValue r q) := by
  subst r
  refine ⟨z,hz,hm,fun f => ?_⟩
  rw [integrate_scaleValue, integrate_scaleValue, h ⟨z,hm⟩ f]

#qsym_check_axioms finish
#qsym_check_axioms step
#qsym_check_axioms raw
#qsym_check_axioms normalize
end Retained
end QSym.Distribution
