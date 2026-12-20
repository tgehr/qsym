import QSym.GaussianAffine
import QSym.MixtureBind

/-!
Distribute finite choices through real binds for bounded observations.
The linearity lemmas only prove a refinement. Requiring the observation
to exist on each resulting law turns that refinement into equality, even
when a scale is zero. No claim about arbitrary partial tests is needed.
-/
noncomputable section
namespace QSym.Distribution
open MeasureTheory Uniform.Spline

def BoundedModel (p a : Option (D ℝ)) :=
  BoundedEq p a ∧ ∀ f : ℝ → ℝ, Measurable f → (∃ C, ∀ x, ‖f x‖ ≤ C) →
    Value.Defined (Tree.observe a f)

namespace BoundedModel
variable {p q u a b : Option (D ℝ)} {r : ℝ}

theorem sound (h : BoundedModel p a) : BoundedEq p a := h.1

theorem join (h : Joined p q u) (hq : BoundedModel q a) (hu : BoundedModel u b) :
    BoundedModel p (addValue a b) := by
  have exists_sum (f : ℝ → ℝ) (hf : Measurable f) (hb : ∃ C, ∀ x, ‖f x‖ ≤ C) :
      Value.Defined (Tree.observe (addValue a b) f) := by
    rw [Tree.observe, integrate_addValue, Value.defined_add]
    exact ⟨hq.2 f hf hb, hu.2 f hf hb⟩
  refine ⟨?_, exists_sum⟩
  intro f hf hb
  have e := h f
  unfold Tree.observe at e
  rw [hq.1 f hf hb, hu.1 f hf hb, ← integrate_addValue] at e
  exact (e.eq_of_defined (exists_sum f hf hb)).symm

theorem factor (h : Factored p r q) (hq : BoundedModel q a) :
    BoundedModel p (scaleValue (some r) a) := by
  have exists_scaled (f : ℝ → ℝ) (hf : Measurable f) (hb : ∃ C, ∀ x, ‖f x‖ ≤ C) :
      Value.Defined (Tree.observe (scaleValue (some r) a) f) := by
    rw [Tree.observe, integrate_scaleValue, Value.defined_mul]
    exact ⟨⟨_,rfl⟩, hq.2 f hf hb⟩
  refine ⟨?_, exists_scaled⟩
  intro f hf hb
  have e := h f
  unfold Tree.observe at e
  rw [hq.1 f hf hb, ← integrate_scaleValue] at e
  exact (e.eq_of_defined (exists_scaled f hf hb)).symm

theorem density {g : ℝ → ℝ} (hg : Integrable g) (h : BoundedEq p (Convolution.law g)) :
    BoundedModel p (Convolution.law g) := by
  refine ⟨h, ?_⟩
  intro f hf hb
  have hi : Integrable (fun x => g x * f x) :=
    (hg.bdd_mul hf.aestronglyMeasurable hb).congr (Filter.Eventually.of_forall fun x => mul_comm _ _)
  exact ⟨_, Convolution.partial_of_integrable hi⟩

theorem normal {m v : ℝ} (hv : 0 < v) (h : Gaussian.Affine.Represents p id m v) :
    BoundedModel p (Convolution.law (Gaussian.pdf m v)) :=
  density (Gaussian.integrable _ hv) (Gaussian.Affine.scalar hv h)

theorem point {m : ℝ} (h : Gaussian.Affine.Represents p id m 0) :
    BoundedModel p (diracValue (some m)) := by
  refine ⟨?_, fun _ _ _ => ⟨_,rfl⟩⟩
  intro f hf hb
  exact (h f hf hb).trans ((Gaussian.Affine.point (embed := id) (m := m)
    (d := diracValue (some m)) rfl) f hf hb).symm

#qsym_check_axioms join
#qsym_check_axioms factor
#qsym_check_axioms normal
#qsym_check_axioms point

macro "qsym_bounded_join" : tactic => `(tactic| (
  apply join
  · qsym_joined
))

macro "qsym_bounded_factor" : tactic => `(tactic| (
  apply factor
  · qsym_factored
))

macro "qsym_gaussian_mixture_mass" : tactic => `(tactic| (
  simp (disch := norm_num) only [mass_addValue, mass_scaleValue, mass_dirac, Gaussian.mass_one] <;>
    norm_num [Value.add, Value.mul]
))

end BoundedModel
end QSym.Distribution
