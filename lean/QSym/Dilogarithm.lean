import QSym.UniformSpline

/-! Real dilogarithm on the part of its domain used by log-uniform CDFs. -/
noncomputable section
namespace QSym.Distribution.LogConvolution
open MeasureTheory Set

/-- The standard integral representation of Li₂ for arguments in [0,1). -/
def li2 (y : ℝ) : ℝ := ∫ t in (0 : ℝ)..y, -Real.log (1-t) / t

private theorem li2_measurable : Measurable (fun t : ℝ => -Real.log (1-t) / t) := by
  fun_prop

/-- The apparent singularity at zero is harmless: the integrand is bounded
by 1/(1-y) on (0,y], by the logarithm inequality at 1/(1-t). -/
theorem li2_integrable {y : ℝ} (hy : 0 ≤ y) (hy' : y < 1) :
    IntervalIntegrable (fun t => -Real.log (1-t) / t) volume 0 y := by
  refine (intervalIntegral.intervalIntegrable_const (1/(1-y))).mono_fun'
    li2_measurable.aestronglyMeasurable ?_
  rw [uIoc_of_le hy]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht₀ : 0 < t := ht.1
  have ht₁ : 0 < 1-t := sub_pos.mpr (ht.2.trans_lt hy')
  have hn : 0 ≤ -Real.log (1-t) :=
    neg_nonneg.mpr (Real.log_nonpos ht₁.le (sub_le_self _ ht₀.le))
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hn ht₀.le)]
  calc
    _ ≤ ((1-t)⁻¹ - 1) / t := by
      apply div_le_div_of_nonneg_right _ ht₀.le
      rw [← Real.log_inv]
      exact Real.log_le_sub_one_of_pos (inv_pos.mpr ht₁)
    _ = 1 / (1-t) := by field_simp; ring
    _ ≤ 1 / (1-y) := one_div_le_one_div_of_le (sub_pos.mpr hy') (sub_le_sub_left ht.2 _)

theorem li2_deriv {y : ℝ} (hy : 0 < y) (hy' : y < 1) :
    HasDerivAt li2 (-Real.log (1-y) / y) y := by
  apply intervalIntegral.integral_hasDerivAt_right (li2_integrable hy.le hy')
  · exact li2_measurable.stronglyMeasurable.stronglyMeasurableAtFilter
  · exact (((continuousAt_const.sub continuousAt_id).log (sub_pos.mpr hy').ne').neg).div
      continuousAt_id hy.ne'

theorem dilog_interval {l h z : ℝ} (hl : 0 < l) (lh : l ≤ h) (hz : h < z) (c : ℝ) :
    (∫ x in l..h, (Real.log (z-x)-c)/x) =
      (Real.log z-c)*Real.log (h/l) + li2 (l/z) - li2 (h/z) := by
  have hz₀ := (hl.trans_le lh).trans hz
  have pos (x : ℝ) (hx : x ∈ uIcc l h) : 0 < x ∧ x < z := by
    rw [uIcc_of_le lh] at hx
    exact ⟨hl.trans_le hx.1, hx.2.trans_lt hz⟩
  have deriv (x : ℝ) (hx : x ∈ uIcc l h) :
      HasDerivAt (fun t => (Real.log z-c)*Real.log t - li2 (t/z))
        ((Real.log (z-x)-c)/x) x := by
    obtain ⟨hx₀,hxz⟩ := pos x hx
    have d := li2_deriv (div_pos hx₀ hz₀) ((div_lt_one hz₀).mpr hxz)
    have comp := d.comp x ((hasDerivAt_id' x).div_const z)
    apply (((Real.hasDerivAt_log hx₀.ne').const_mul (Real.log z-c)).sub comp).congr_deriv
    rw [show 1-x/z = (z-x)/z by field_simp, Real.log_div (sub_pos.mpr hxz).ne' hz₀.ne']
    field_simp
    ring
  have cont : ContinuousOn (fun x => (Real.log (z-x)-c)/x) (uIcc l h) :=
    (((continuousOn_const.sub continuousOn_id).log
      (fun x hx => (sub_pos.mpr (pos x hx).2).ne')).sub continuousOn_const).div
      continuousOn_id (fun x hx => (pos x hx).1.ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt deriv cont.intervalIntegrable,
    Real.log_div (hl.trans_le lh).ne' hl.ne']
  ring

#qsym_check_axioms dilog_interval

end QSym.Distribution.LogConvolution
