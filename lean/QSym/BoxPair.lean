import QSym.AxiomCheck
import QSym.BoxDefs
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Differences within independent pairs of equal-width uniform intervals.
The overlap is computed before normalizing, so the same rule also applies
to Lebesgue integrals and to subprobability densities. -/
noncomputable section
namespace QSym.Distribution.BoxRadius
open MeasureTheory Set

private def window (l h : ℝ) := (Icc l h).indicator (fun _ => (1:ℝ))

private theorem window_measurable (l h : ℝ) : Measurable (window l h) :=
  measurable_const.indicator measurableSet_Icc

private theorem window_integrable (l h : ℝ) : Integrable (window l h) :=
  (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const.mpr (Or.inr measure_Icc_lt_top))

private theorem window_pair (l h : ℝ) (g : ℝ → ℝ) :
    (∫ x, window l h x * g x) = ∫ x in Icc l h, g x := by
  simp only [window, ← indicator_mul_left, one_mul, integral_indicator measurableSet_Icc]

/-- The overlap at displacement z is the unnormalized triangular kernel. -/
private theorem overlap (l h z : ℝ) :
    (∫ x, window l h x * window l h (x-z)) = tent (h-l) z := by
  have point (x : ℝ) : window l h x * window l h (x-z) =
      window (max l (l+z)) (min h (h+z)) x := by
    have e : x ∈ Icc (max l (l+z)) (min h (h+z)) ↔ x ∈ Icc l h ∧ x-z ∈ Icc l h := by
      simp only [mem_Icc, max_le_iff, le_min_iff]
      constructor <;> rintro ⟨⟨_,_⟩,⟨_,_⟩⟩ <;>
        exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
    by_cases a : x ∈ Icc l h <;> by_cases b : x-z ∈ Icc l h <;>
      simp [window, indicator, a, b, e]
  simp_rw [point]
  rw [window, integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc,
    smul_eq_mul, mul_one, tent]
  rcases le_total 0 z with h0 | h0
  · rw [abs_of_nonneg h0, min_eq_left (by linarith), max_eq_right (show l ≤ l+z by linarith)]
    congr 1
    ring
  · rw [abs_of_nonpos h0, min_eq_right (by linarith), max_eq_left (show l+z ≤ l by linarith)]
    congr 1
    ring

/-- Push forward by subtraction, tracking the compact support needed for Fubini. -/
theorem difference {l h : ℝ} (f : ℝ → ℝ) (hm : Measurable f) {C : ℝ}
    (hf : ∀ x, ‖f x‖ ≤ C) :
    (∫ x in Icc l h, ∫ y in Icc l h, f (x-y)) = ∫ z, tent (h-l) z * f z := by
  let g (x z : ℝ) := window l h x * window l h (x-z) * f z
  have mg : Measurable (Function.uncurry g) :=
    (((window_measurable l h).comp measurable_fst).mul
      ((window_measurable l h).comp (measurable_fst.sub measurable_snd))).mul
      (hm.comp measurable_snd)
  have ig : Integrable (Function.uncurry g) (volume.prod volume) := by
    refine (((window_integrable l h).mul_prod (window_integrable (l-h) (h-l))).mul_const C).mono'
      mg.aestronglyMeasurable (Filter.Eventually.of_forall ?_)
    rintro ⟨x,z⟩
    change ‖g x z‖ ≤ window l h x * window (l-h) (h-l) z * C
    by_cases hx : x ∈ Icc l h
    · by_cases hxz : x-z ∈ Icc l h
      · have hz : z ∈ Icc (l-h) (h-l) := by
          obtain ⟨a,b⟩ := hx
          obtain ⟨c,d⟩ := hxz
          exact ⟨by linarith, by linarith⟩
        simpa [g, window, hx, hxz, hz] using hf z
      · have hc := (norm_nonneg (f z)).trans (hf z)
        by_cases hz : z ∈ Icc (l-h) (h-l) <;> simp [g, window, hx, hxz, hz, hc]
    · simp [g, window, hx]
  have row (x : ℝ) : (∫ z, g x z) = window l h x * ∫ y in Icc l h, f (x-y) := by
    rw [← integral_sub_left_eq_self (g x) volume x]
    simp only [g, sub_sub_cancel, mul_assoc, integral_const_mul]
    rw [window_pair]
  have col (z : ℝ) : (∫ x, g x z) = tent (h-l) z * f z := by
    unfold g
    rw [integral_mul_const, overlap]
  have eq := integral_integral_swap (f := g) ig
  simp_rw [row, col] at eq
  exact (window_pair l h _).symm.trans eq

theorem tent_measurable (a : ℝ) : Measurable (tent a) := (continuous_tent a).measurable

theorem tent_integrable (a : ℝ) : Integrable (tent a) := by
  have hs : (Icc (-a) a).indicator (tent a) = tent a := by
    funext x
    by_cases h : x ∈ Icc (-a) a
    · exact indicator_of_mem h _
    have ha := not_le.mp (fun k : |x| ≤ a => h (abs_le.mp k))
    rw [indicator_of_not_mem h, tent, max_eq_right (sub_nonpos.mpr ha.le)]
  exact hs ▸ (integrable_indicator_iff measurableSet_Icc).mpr (continuous_tent a).integrableOn_Icc

theorem pair_integrable {l h u v : ℝ} (_ha : l < h) (_hb : u < v)
    (F : ℝ → ℝ → ℝ) (hm : Measurable (Function.uncurry F)) {C : ℝ} (hF : ∀ x y, ‖F x y‖ ≤ C) :
    Integrable (fun p : ℝ × ℝ => tent (h-l) p.1 * tent (v-u) p.2 * F p.1 p.2) := by
  rw [Measure.volume_eq_prod]
  exact (((tent_integrable (h-l)).mul_prod (tent_integrable (v-u))).bdd_mul
    hm.aestronglyMeasurable ⟨C,fun p => hF p.1 p.2⟩).congr
      (Filter.Eventually.of_forall fun _ => mul_comm _ _)

/-- Push forward the two independent differences, retaining any bounded
measurable observation of their joint value. -/
theorem pair {l h u v : ℝ} (ha : l < h) (hb : u < v)
    (F : ℝ → ℝ → ℝ) (hm : Measurable (Function.uncurry F)) {C : ℝ} (hF : ∀ x y, ‖F x y‖ ≤ C) :
    (∫ x in Icc l h, ∫ y in Icc l h, ∫ z in Icc u v, ∫ w in Icc u v, F (x-y) (z-w)) =
      ∫ p : ℝ × ℝ, tent (h-l) p.1 * tent (v-u) p.2 * F p.1 p.2 := by
  let k (x : ℝ) := ∫ y, tent (v-u) y * F x y
  have row (x : ℝ) : (∫ z in Icc u v, ∫ w in Icc u v, F x (z-w)) = k x :=
    difference (F x) (hm.comp (measurable_const.prodMk measurable_id)) (hF x)
  have km : Measurable k :=
    (((tent_measurable (v-u)).comp measurable_snd).mul hm).stronglyMeasurable.integral_prod_right'.measurable
  have kb (x : ℝ) : ‖k x‖ ≤ ∫ y, tent (v-u) y * C := by
    apply norm_integral_le_of_norm_le ((tent_integrable (v-u)).mul_const C)
    refine Filter.Eventually.of_forall fun y => ?_
    have h0 : 0 ≤ tent (v-u) y := le_max_right _ _
    rw [norm_mul, Real.norm_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left (hF x y) h0
  have hi := pair_integrable ha hb F hm hF
  rw [Measure.volume_eq_prod] at hi
  simp_rw [row]
  rw [difference k km kb, Measure.volume_eq_prod, integral_prod _ hi]
  simp only [k, mul_assoc, integral_const_mul]

#qsym_check_axioms difference
#qsym_check_axioms pair_integrable
#qsym_check_axioms pair

end QSym.Distribution.BoxRadius
