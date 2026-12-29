import QSym.GaussianTests
import QSym.SampleTrace

/-! A checked radial observation. A zero radial coordinate represents a
failed test. Its density, not the exceptional point of a partial source
integral, justifies removing that failure from the displayed law. -/
noncomputable section
namespace QSym.Distribution.Gaussian.Ratio
open MeasureTheory

def checked (g : ℝ → ℝ → ℝ) (n q : ℝ) : D ℝ :=
  if q = 0 then .zero else .dirac (g n q)

/-- Separate integration of bounded tests in original draw order from
the change of variables used to compute the continuous density. -/
theorem observe {d : Option (D (D ℝ))} {v : ℝ} {w p : ℝ → ℝ}
    (g : ℝ → ℝ → ℝ) (mg : Measurable (Function.uncurry g))
    (hw : w 0 = 0) (hp : Integrable p)
    (test : ∀ (f : D ℝ → ℝ) {C : ℝ},
      Good (fun a : ℝ × ℝ => f (checked g a.1 a.2)) C →
      RawIntegral d f (∫ q, w q * ∫ n, pdf 0 v n * f (checked g n q)))
    (image : ∀ (f : ℝ → ℝ), Measurable f → ∀ {C : ℝ}, (∀ r, ‖f r‖ ≤ C) →
      (∫ q, w q * ∫ n, pdf 0 v n * f (g n q)) = ∫ r, p r * f r) :
    MarkedBoundedEq d (withFailure (Convolution.law p) 0) := by
  classical
  intro f hf hb
  obtain ⟨C,hC⟩ := hb
  have hg : Good (fun a : ℝ × ℝ => f (checked g a.1 a.2)) (max ‖f .zero‖ C) := by
    constructor
    · simp only [checked,apply_ite f]
      apply Measurable.ite
      · exact measurableSet_eq_fun measurable_snd measurable_const
      · exact measurable_const
      · exact hf.comp mg
    · intro a
      unfold checked
      split
      · exact le_max_left _ _
      · exact (hC _).trans (le_max_right _ _)
  refine (test f hg).trans ?_
  rw [Marks.with_failure_zero]
  have he : (∫ q, w q * ∫ n, pdf 0 v n * f (checked g n q)) =
      ∫ q, w q * ∫ n, pdf 0 v n * f (.dirac (g n q)) := by
    congr with q
    by_cases h : q = 0
    · simp [h, hw]
    · simp [checked, h]
  rw [he, image _ hf hC]
  exact (Convolution.partial_of_integrable (Radius.test hp measurable_id hf ⟨C,hC⟩)).symm

theorem transport {d e : Option (D (D ℝ))} {p : ℝ → ℝ} (h : SampleTrace.Same d e)
    (k : MarkedBoundedEq e (withFailure (Convolution.law p) 0)) :
    MarkedBoundedEq d (withFailure (Convolution.law p) 0) :=
  fun f hf hb => (h (fun x => some (f x))).trans (k f hf hb)

#qsym_check_axioms observe
#qsym_check_axioms transport
end QSym.Distribution.Gaussian.Ratio
