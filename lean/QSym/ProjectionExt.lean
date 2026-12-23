import Mathlib.MeasureTheory.Measure.CharacteristicFunction
import QSym.AxiomCheck

/-! A finite measure on a real tuple is determined by its scalar projections.
Keep the tuple representation used by the binding language, with no choice of
inner product on the function space. -/
namespace QSym.Distribution.Gaussian
open MeasureTheory

/-- Cramér–Wold in the form used by Gaussian elimination. Bounded measurable
tests determine each projected measure, hence its characteristic function. -/
theorem projection_ext {n : ℕ} {μ ν : Measure (Fin n → ℝ)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ t : Fin n → ℝ, ∀ f : ℝ → ℝ, Measurable f → (∃ C, ∀ x, ‖f x‖ ≤ C) →
      (∫ x, f (∑ i, t i * x i) ∂μ) = ∫ x, f (∑ i, t i * x i) ∂ν) : μ = ν := by
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun x t => ∑ i, t i * x i)
      (by intros; simp [mul_add, Finset.sum_add_distrib])
      (by intros; simp [Finset.mul_sum, mul_left_comm])
      (by intros; simp [add_mul, Finset.sum_add_distrib])
      (by intros; simp [Finset.mul_sum, mul_assoc])
  refine ext_of_integral_char_eq Real.continuous_probChar Real.probChar_ne_one (L := L) ?_ ?_ ?_
  · intro v hv
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    refine DFunLike.ne_iff.mpr ⟨Pi.single i 1, ?_⟩
    simpa [L, Pi.single_apply] using hi
  · change Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) => ∑ i, p.2 i * p.1 i)
    fun_prop
  intro t
  let p := fun x : Fin n → ℝ => ∑ i, t i * x i
  have hp : Measurable p := by unfold p; fun_prop
  have same : μ.map p = ν.map p := by
    apply Measure.ext
    intro s hs
    let f := s.indicator (fun _ => (1 : ℝ))
    have hf : Measurable f := measurable_const.indicator hs
    have hb : ∃ C, ∀ x, ‖f x‖ ≤ C := by
      refine ⟨1, fun x => ?_⟩
      by_cases hx : x ∈ s <;> simp [f, hx]
    have he : (∫ x, f x ∂μ.map p) = ∫ x, f x ∂ν.map p := by
      rw [integral_map hp.aemeasurable hf.aestronglyMeasurable,
          integral_map hp.aemeasurable hf.aestronglyMeasurable]
      exact h t f hf hb
    apply (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
    simpa only [f, integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one] using he
  let c := fun y : ℝ => (Real.probChar y : ℂ)
  have hc : Measurable c := (continuous_induced_dom.comp Real.continuous_probChar).measurable
  change (∫ v, c (p v) ∂μ) = ∫ v, c (p v) ∂ν
  rw [← integral_map hp.aemeasurable hc.aestronglyMeasurable,
      ← integral_map hp.aemeasurable hc.aestronglyMeasurable, same]

#qsym_check_axioms projection_ext

end QSym.Distribution.Gaussian
