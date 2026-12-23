import QSym.SlidingLog
import QSym.Dilogarithm

/-! Integrate the conditional CDF of a second log-uniform coordinate. -/
noncomputable section
namespace QSym.Distribution.LogConvolution
open MeasureTheory Set SlidingLog

def cumulativeSum (a b c d z : ℝ) :=
  if z ≤ Real.exp a + Real.exp c then 0 else
  if Real.exp b + Real.exp d ≤ z then 1 else
  let l := max (Real.exp a) (z - Real.exp d)
  let h := min (Real.exp b) (z - Real.exp c)
  ((d-c)*(Real.log l - a) + (Real.log z-c)*Real.log (h/l) + li2 (l/z) - li2 (h/z)) /
    ((b-a)*(d-c))

/-- Split a compactly supported integrand into two continuous pieces and a
zero tail. The half-open intervals also handle empty first or last pieces. -/
private theorem split_support {a b l h : ℝ} (al : a ≤ l) (lh : l ≤ h) (hb : h ≤ b)
    {f g j : ℝ → ℝ} (first : EqOn f g (Ioc a l)) (middle : EqOn f j (Ioc l h))
    (last : EqOn f (fun _ => 0) (Ioc h b)) (cg : ContinuousOn g (Icc a l))
    (cj : ContinuousOn j (Icc l h)) :
    (∫ x in Ioc a b, f x) = (∫ x in Ioc a l, g x) + ∫ x in Ioc l h, j x := by
  have i : IntegrableOn f (Ioc a l) :=
    (cg.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun first.symm measurableSet_Ioc
  have k : IntegrableOn f (Ioc l h) :=
    (cj.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun middle.symm measurableSet_Ioc
  have t : IntegrableOn f (Ioc h b) :=
    integrableOn_zero.congr_fun last.symm measurableSet_Ioc
  have ik := i.union k
  rw [Ioc_union_Ioc_eq_Ioc al lh] at ik
  have dis (u v w : ℝ) : Disjoint (Ioc u v) (Ioc v w) :=
    Set.disjoint_left.mpr fun _ hx hy => (not_lt.mpr hx.2) hy.1
  rw [← Ioc_union_Ioc_eq_Ioc (al.trans lh) hb,
    setIntegral_union (dis ..) measurableSet_Ioc ik t,
    ← Ioc_union_Ioc_eq_Ioc al lh, setIntegral_union (dis ..) measurableSet_Ioc i k,
    setIntegral_congr_fun measurableSet_Ioc first, setIntegral_congr_fun measurableSet_Ioc middle,
    setIntegral_congr_fun measurableSet_Ioc last, integral_zero, add_zero]

theorem overlap {a b c d : ℝ} (ab : a < b) (cd : c < d) (z : ℝ) :
    (∫ x, shifted a b x * cumulative c d (z-x)) = cumulativeSum a b c d z := by
  let f := fun x : ℝ => (b-a)⁻¹ / x * cumulative c d (z-x)
  let g := fun x : ℝ => (b-a)⁻¹ * x⁻¹
  have ac := Real.exp_lt_exp.mpr ab
  have ce := Real.exp_lt_exp.mpr cd
  have full {x : ℝ} (hx : Real.exp d ≤ z-x) : f x = g x := by
    simp [f,g,cumulative,ce.trans_le hx,not_lt.mpr hx,div_eq_mul_inv]
  have empty {x : ℝ} (hx : z-x ≤ Real.exp c) : f x = 0 := by
    simp [f,cumulative,not_lt.mpr hx]
  have straight (v : ℝ) (av : Real.exp a ≤ v) :
      (∫ x in Ioc (Real.exp a) v, g x) = (Real.log v-a)/(b-a) := by
    have vp := (Real.exp_pos a).trans_le av
    unfold g
    rw [← intervalIntegral.integral_of_le av, intervalIntegral.integral_const_mul,
      integral_inv_of_pos (Real.exp_pos a) vp, Real.log_div vp.ne' (Real.exp_pos a).ne',
      Real.log_exp, div_eq_mul_inv, mul_comm]
  have product (x : ℝ) :
      shifted a b x * cumulative c d (z-x) = (Icc (Real.exp a) (Real.exp b)).indicator f x := by
    exact (Set.indicator_mul_left _ (fun t => (b-a)⁻¹ / t) (fun t => cumulative c d (z-t))).symm
  simp_rw [product]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc, cumulativeSum]
  by_cases lo : z ≤ Real.exp a + Real.exp c
  · have zero : EqOn f (fun _ => 0) (Ioc (Real.exp a) (Real.exp b)) := by
      intro x hx
      exact empty (by linarith [hx.1])
    rw [if_pos lo, setIntegral_congr_fun measurableSet_Ioc zero, integral_zero]
  rw [if_neg lo]
  by_cases hi : Real.exp b + Real.exp d ≤ z
  · have one : EqOn f g (Ioc (Real.exp a) (Real.exp b)) := by
      intro x hx
      exact full (by linarith [hx.2])
    rw [if_pos hi, setIntegral_congr_fun measurableSet_Ioc one, straight _ ac.le,
      Real.log_exp, div_self (sub_pos.mpr ab).ne']
  rw [if_neg hi]
  let l := max (Real.exp a) (z-Real.exp d)
  let h := min (Real.exp b) (z-Real.exp c)
  have al : Real.exp a ≤ l := le_max_left _ _
  have hb : h ≤ Real.exp b := min_le_left _ _
  have lh : l < h :=
    max_lt (lt_min ac (by linarith)) (lt_min (by linarith) (by linarith))
  have lp := (Real.exp_pos a).trans_le al
  have hz : h < z := lt_of_le_of_lt (min_le_right _ _) (sub_lt_self _ (Real.exp_pos c))
  have first : EqOn f g (Ioc (Real.exp a) l) := by
    intro x hx
    have hx' := (le_max_iff.mp hx.2).resolve_left (not_le.mpr hx.1)
    exact full (by linarith)
  let j := fun x => ((Real.log (z-x)-c)/x)/((b-a)*(d-c))
  have mid : EqOn f j (Ioc l h) := by
    intro x hx
    have hx₁ : z-x < Real.exp d := by linarith [(max_lt_iff.mp hx.1).2]
    have hx₂ : Real.exp c ≤ z-x := by linarith [(le_min_iff.mp hx.2).2]
    have e : cumulative c d (z-x) = (Real.log (z-x)-c)/(d-c) := by
      rcases hx₂.eq_or_lt with h₀|h₀
      · simp [cumulative, ← h₀]
      · rw [cumulative,if_pos h₀,if_pos hx₁]
    unfold f j
    rw [e]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have last : EqOn f (fun _ => 0) (Ioc h (Real.exp b)) := by
    intro x hx
    have hx' := (min_lt_iff.mp hx.1).resolve_left (not_lt.mpr hx.2)
    exact empty (by linarith)
  have cg : ContinuousOn g (Icc (Real.exp a) l) :=
    continuousOn_const.mul (continuousOn_id.inv₀ (fun _ hx => ((Real.exp_pos a).trans_le hx.1).ne'))
  have cj : ContinuousOn j (Icc l h) :=
    ((((continuousOn_const.sub continuousOn_id).log
      (fun _ hx => (sub_pos.mpr (hx.2.trans_lt hz)).ne')).sub continuousOn_const).div
      continuousOn_id (fun _ hx => (lp.trans_le hx.1).ne')).div_const _
  rw [split_support al lh.le hb first mid last cg cj, straight _ al,
    ← intervalIntegral.integral_of_le lh.le]
  unfold j
  rw [intervalIntegral.integral_div, dilog_interval lp lh.le hz]
  have hu := (sub_pos.mpr ab).ne'
  have hv := (sub_pos.mpr cd).ne'
  dsimp only
  field_simp
  ring

#qsym_check_axioms overlap
end QSym.Distribution.LogConvolution
