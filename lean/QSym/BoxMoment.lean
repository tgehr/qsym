import QSym.AxiomCheck
import QSym.BoxDefs
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! First radial moment of the product of two triangular weights. The two
side corrections have the same primitive, interchanging the side lengths.
Its derivative is only used in the interior, away from the square root at
the lower endpoint. -/
noncomputable section
namespace QSym.Distribution.BoxRadius
open Real Set MeasureTheory

def mean (a b : ℝ) :=
  let d := √(a^2+b^2)
  (a^3/b^2 + b^3/a^2 + d*(3-a^2/b^2-b^2/a^2))/15 +
    (b^2/(6*a) * log ((a+d)/b) + a^2/(6*b) * log ((b+d)/a))

/-- Separate the rational, diagonal and logarithmic terms of the mean.
This form lets a renderer collect the rational terms when the diagonal
is itself rational. -/
theorem mean_display (a b : ℝ) :
    let d := √(a^2+b^2)
    mean a b = (a^3/b^2 + b^3/a^2)/15 + (3-a^2/b^2-b^2/a^2)/15*d +
      b^2/(6*a) * log ((a+d)/b) + a^2/(6*b) * log ((b+d)/a) := by
  unfold mean
  dsimp
  ring

private theorem radical_ratio {a r : ℝ} (ha : 0 < a) (hr : a ≤ r) :
    √(1-(a/r)^2) = √(r^2-a^2)/r := by
  have hp := ha.trans_le hr
  rw [show 1-(a/r)^2 = (r^2-a^2)/r^2 by field_simp,
    sqrt_div (by nlinarith) _, sqrt_sq hp.le]

private theorem deriv_radical {a r : ℝ} (ha : 0 < a) (hr : a < r) :
    HasDerivAt (fun u => √(u^2-a^2)) (r/√(r^2-a^2)) r := by
  have hs : 0 < r^2-a^2 := by nlinarith
  convert (((hasDerivAt_id' r).pow 2).sub_const (a^2)).sqrt hs.ne' using 1
  norm_num
  ring

private theorem deriv_log {a r : ℝ} (ha : 0 < a) (hr : a < r) :
    HasDerivAt (fun u => log ((u+√(u^2-a^2))/a)) (1/√(r^2-a^2)) r := by
  have hp := ha.trans hr
  have hs : 0 < √(r^2-a^2) := sqrt_pos.2 (by nlinarith)
  have h := ((hasDerivAt_id' r).add (deriv_radical ha hr)).div_const a
  convert h.log (by dsimp; positivity) using 1
  field_simp
  ring

private theorem deriv_arc {a r : ℝ} (ha : 0 < a) (hr : a < r) :
    HasDerivAt (fun u => arccos (a/u)) (a/(r*√(r^2-a^2))) r := by
  have hp := ha.trans hr
  have hs : 0 < √(r^2-a^2) := sqrt_pos.2 (by nlinarith)
  have hl : a/r ≠ -1 := by have := div_pos ha hp; linarith
  have hu : a/r ≠ 1 := ((div_lt_one hp).mpr hr).ne
  have h := (hasDerivAt_const r a).div (hasDerivAt_id' r) hp.ne'
  convert (hasDerivAt_arccos hl hu).comp r h using 1
  dsimp
  rw [radical_ratio ha hr.le]
  field_simp
  ring

private def side (a b r : ℝ) :=
  r^2 * (b*√(r^2-a^2) - a*b*arccos (a/r) - (r-a)^2/2)

private def primitive (a b r : ℝ) :=
  b * (r * √(r^2-a^2) * (6*r^2+a^2) + a^4 * log ((r+√(r^2-a^2))/a))/24 -
    a*b * r^3 * arccos (a/r)/3 - (r-a)^3 * (6*r^2 + 3*a*r + a^2)/60

set_option maxHeartbeats 600000 in
private theorem deriv_primitive {a r : ℝ} (ha : 0 < a) (hr : a < r) (b : ℝ) :
    HasDerivAt (primitive a b) (side a b r) r := by
  have hp := ha.trans hr
  have hs : 0 < r^2-a^2 := by nlinarith
  have ht := sqrt_pos.2 hs
  have i := hasDerivAt_id' r
  have k := (i.pow 2).const_mul 6
  have u := ((i.mul (deriv_radical ha hr)).mul (k.add_const (a^2))).add
    ((deriv_log ha hr).const_mul (a^4))
  have v := ((i.pow 3).const_mul (a*b)).mul (deriv_arc ha hr)
  have w := ((i.sub_const a).pow 3).mul ((k.add (i.const_mul (3*a))).add_const (a^2))
  convert (((u.const_mul b).div_const 24).sub (v.div_const 3)).sub (w.div_const 60) using 1
  unfold side
  norm_num
  field_simp
  ring_nf
  rw [show √(r^2-a^2)^3 = (r^2-a^2) * √(r^2-a^2) by rw [pow_succ, sq_sqrt hs.le]]
  ring

private theorem cont_arc {a d : ℝ} (ha : 0 < a) :
    ContinuousOn (fun r => arccos (a/r)) (Icc a d) :=
  (continuousOn_const.div continuousOn_id (fun _ hr => (ha.trans_le hr.1).ne')).arccos

private theorem cont_primitive {a d : ℝ} (ha : 0 < a) (b : ℝ) :
    ContinuousOn (primitive a b) (Icc a d) := by
  have hc := cont_arc (d := d) ha
  have hl : ContinuousOn (fun r => log ((r+√(r^2-a^2))/a)) (Icc a d) := by
    apply ContinuousOn.log
    · fun_prop
    · intro r hr
      have := ha.trans_le hr.1
      positivity
  unfold primitive
  fun_prop

private theorem cap_moment {a d : ℝ} (ha : 0 < a) (hd : a < d) (b : ℝ) :
    IntegrableOn (fun r => r^2 * cap a b r) (Ioo 0 d) ∧
      (∫ r in Ioo (0:ℝ) d, r^2 * cap a b r) = primitive a b d := by
  have hc : ContinuousOn (side a b) (Icc a d) := by
    have h := cont_arc (d := d) ha
    unfold side
    fun_prop
  have his : IntegrableOn (side a b) (Icc a d) := hc.integrableOn_Icc
  have h : (fun r => r^2 * cap a b r) = (Ioi a).indicator (side a b) := by
    funext r
    simp only [indicator, mem_Ioi, side, cap]
    split <;> simp
  rw [h]
  constructor
  · unfold IntegrableOn
    rw [integrable_indicator_iff measurableSet_Ioi, IntegrableOn, Measure.restrict_restrict
      measurableSet_Ioi, Ioi_inter_Ioo, max_eq_left ha.le]
    exact his.mono_set Ioo_subset_Icc_self
  · have hz : primitive a b a = 0 := by
      simp [primitive, div_self ha.ne']
    rw [setIntegral_indicator measurableSet_Ioi, Ioo_inter_Ioi, max_eq_right ha.le,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hd.le,
      intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hd.le (cont_primitive ha b)
        (fun r hr => (deriv_primitive ha hr.1 b).hasDerivWithinAt)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hd.le).mpr his), hz, sub_zero]

private def base (a b r : ℝ) := r^2 * (a*b*π/2 - (a+b)*r + r^2/2)

private def basePrimitive (a b r : ℝ) := a*b*π*r^3/6 - (a+b)*r^4/4 + r^5/10

private theorem base_moment {d : ℝ} (hd : 0 < d) (a b : ℝ) :
    IntegrableOn (base a b) (Ioo 0 d) ∧
      (∫ r in Ioo (0:ℝ) d, base a b r) = basePrimitive a b d := by
  have hc : Continuous (base a b) := by unfold base; fun_prop
  have deriv : ∀ r : ℝ, HasDerivAt (basePrimitive a b) (base a b r) r := by
    intro r
    have i := hasDerivAt_id' r
    convert ((((i.pow 3).const_mul (a*b*π)).div_const 6).sub
      (((i.pow 4).const_mul (a+b)).div_const 4)).add ((i.pow 5).div_const 10) using 1
    unfold base
    norm_num
    ring
  refine ⟨hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hd.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => deriv r) (hc.intervalIntegrable _ _)]
  simp [basePrimitive]

private theorem diagonal {a b d : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (he : d^2 = a^2+b^2) :
    √(d^2-a^2) = b ∧ √(d^2-b^2) = a ∧ arccos (b/d) = π/2 - arccos (a/d) := by
  have ha' : a < d := by nlinarith
  have h₁ : √(d^2-a^2) = b := by rw [he, add_sub_cancel_left, sqrt_sq hb.le]
  have h₂ : √(d^2-b^2) = a := by rw [he, add_sub_cancel_right, sqrt_sq ha.le]
  refine ⟨h₁, h₂, ?_⟩
  rw [arccos_eq_arcsin (div_nonneg ha.le hd.le), radical_ratio ha ha'.le, h₁]
  rfl

private theorem scaled_mean {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let d := √(a^2+b^2)
    a^2*b^2 * mean a b = (a^5+b^5+d*(3*a^2*b^2-a^4-b^4))/15 +
      (a*b^4 * log ((a+d)/b) + b*a^4 * log ((b+d)/a))/6 := by
  unfold mean
  dsimp
  field_simp
  ring

set_option maxHeartbeats 600000 in
private theorem evaluate {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let d := √(a^2+b^2)
    4/(a^2*b^2) * (basePrimitive a b d + primitive a b d + primitive b a d) = mean a b := by
  intro d
  have hd : 0 < d := by unfold d; positivity
  have h : d^2 = a^2+b^2 := sq_sqrt (by positivity)
  obtain ⟨ha', hb', hc⟩ := diagonal ha hb hd h
  rw [div_mul_eq_mul_div, div_eq_iff (by positivity), mul_comm (mean a b), scaled_mean ha hb]
  unfold basePrimitive primitive
  rw [ha', hb', hc, add_comm d b, add_comm d a]
  linear_combination -(d*(a^2+b^2+6*d^2)/15) * h

/-- The first moment for independent triangular displacements with
positive widths. At the diagonal, the two angular cuts add to π/2. -/
theorem moment {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    4/(a^2*b^2) * (∫ r in Ioo (0:ℝ) (√(a^2+b^2)), r^2 * angle a b r) = mean a b := by
  let d := √(a^2+b^2)
  have hd : 0 < d := by unfold d; positivity
  have h : d^2 = a^2+b^2 := sq_sqrt (by positivity)
  obtain ⟨ia, ea⟩ := cap_moment ha (show a < d by nlinarith) b
  obtain ⟨ib, eb⟩ := cap_moment hb (show b < d by nlinarith) a
  obtain ⟨i, e⟩ := base_moment hd a b
  have decomp : (fun r => r^2 * angle a b r) =
      fun r => base a b r + r^2 * cap a b r + r^2 * cap b a r := by
    funext r
    unfold angle base
    rw [mul_add, mul_add]
  rw [decomp, integral_add (i.add'' ia) ib, integral_add i ia, e, ea, eb]
  exact evaluate ha hb

#qsym_check_axioms mean_display
#qsym_check_axioms moment
end QSym.Distribution.BoxRadius
