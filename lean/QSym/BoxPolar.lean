import QSym.BoxPair
import QSym.BoxAngle
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-! The radial image of independent interval differences. The polar
change of variables is performed on the entire product density, which is
integrable even when the observable is only bounded and measurable. -/
noncomputable section
namespace QSym.Distribution.BoxRadius
open MeasureTheory Set Real

/-- Polar disintegration for integrable planar scores. The nonnegative
change of variables proves absolute integrability before Fubini. -/
theorem polar {g : ℝ × ℝ → ℝ} (hm : Measurable g) (hi : Integrable g) :
    (∫ p, g p) = ∫ r in Ioi (0:ℝ), ∫ t in Ioo (-π) π, r * g (r*cos t,r*sin t) := by
  have h : IntegrableOn (fun p : ℝ × ℝ => p.1 • g (polarCoord.symm p)) polarCoord.target := by
    have mg : Measurable (fun p : ℝ × ℝ => p.1 • g (polarCoord.symm p)) := by
      simp only [polarCoord_symm_apply, smul_eq_mul]
      exact measurable_fst.mul (hm.comp (by fun_prop))
    refine ⟨mg.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
    have eq := lintegral_comp_polarCoord_symm (fun p => ‖g p‖ₑ)
    apply lt_of_eq_of_lt _ (hasFiniteIntegral_iff_enorm.mp hi.2)
    refine Eq.trans ?_ eq
    refine setLIntegral_congr_fun polarCoord.open_target.measurableSet (Filter.Eventually.of_forall ?_)
    intro p hp
    have hp0 : 0 < p.1 := hp.1
    rw [enorm_smul, Real.enorm_of_nonneg hp0.le]
    rfl
  rw [polarCoord_target, Measure.volume_eq_prod] at h
  rw [← integral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod,
    setIntegral_prod _ h]
  simp only [smul_eq_mul, polarCoord_symm_apply]

/-- Radial pushforward against every bounded measurable test. No
ordering of the two side lengths is needed. -/
theorem radius {l h u v : ℝ} (ha : l < h) (hb : u < v) (f : ℝ → ℝ)
    (hm : Measurable f) {C : ℝ} (hF : ∀ x, ‖f x‖ ≤ C) :
    (∫ x in Icc l h, ∫ y in Icc l h, ∫ z in Icc u v, ∫ w in Icc u v,
      f (√((x-y)^2+(z-w)^2))) =
      4 * (∫ r in Ioo 0 (√((h-l)^2+(v-u)^2)), r * angle (h-l) (v-u) r * f r) := by
  let F (x y : ℝ) := f (√(x^2+y^2))
  have m : Measurable (Function.uncurry F) :=
    hm.comp (show Measurable (fun p : ℝ × ℝ => √(p.1^2+p.2^2)) by fun_prop)
  have b (x y : ℝ) : ‖F x y‖ ≤ C := hF _
  have joint := pair_integrable ha hb F m b
  have measurableJoint : Measurable (fun p : ℝ × ℝ =>
      tent (h-l) p.1 * tent (v-u) p.2 * F p.1 p.2) :=
    (((tent_measurable _).comp measurable_fst).mul
      ((tent_measurable _).comp measurable_snd)).mul m
  refine (pair ha hb F m b).trans ((polar measurableJoint joint).trans ?_)
  rw [← integral_const_mul, ← Ioi_inter_Iio (a := (0:ℝ)), ← setIntegral_indicator measurableSet_Iio]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr0 := mem_Ioi.mp hr
  have ray (t : ℝ) : F (r*cos t) (r*sin t) = f r := by
    simp only [F, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one, sqrt_sq hr0.le]
  simp only [ray, integral_const_mul, integral_mul_const]
  by_cases hcut : r < √((h-l)^2+(v-u)^2)
  · rw [indicator_of_mem (mem_Iio.mpr hcut),
      angular (sub_pos.mpr ha) (sub_pos.mpr hb) hr0 ((lt_sqrt hr0.le).mp hcut)]
    ring
  · rw [indicator_of_not_mem (mt mem_Iio.mp hcut),
      angular_zero (sub_pos.mpr ha) (sub_pos.mpr hb) hr0
        (not_lt.mp (mt (lt_sqrt hr0.le).mpr hcut)), zero_mul, mul_zero]

#qsym_check_axioms polar
#qsym_check_axioms radius

end QSym.Distribution.BoxRadius
