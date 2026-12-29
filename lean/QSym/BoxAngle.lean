import QSym.BoxDefs
import QSym.AxiomCheck
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The angular average of a pair of symmetric triangular kernels.
Inside the diagonal the angular caps removed by the two sides do not overlap,
so both are given by the same one-sided correction with the widths exchanged. -/
noncomputable section
namespace QSym.Distribution.BoxRadius
open Set Real MeasureTheory

/-- Clamp the argument to the first contact radius. This extends the side
correction continuously through both the contact point and radius zero. -/
theorem continuous_cap {a : ℝ} (ha : 0 < a) (b : ℝ) : Continuous (cap a b) := by
  have he : cap a b = fun r => b * √((max a r)^2-a^2) -
      a*b*arccos (a/max a r) - (max a r-a)^2/2 := by
    funext r
    by_cases h : a < r
    · rw [cap, if_pos h, max_eq_right h.le]
    · simp [cap, h, max_eq_left (not_lt.mp h), div_self ha.ne', arccos_one]
  rw [he]
  have hne (r : ℝ) : max a r ≠ 0 := (ha.trans_le (le_max_left a r)).ne'
  fun_prop (disch := exact hne)

theorem continuous_angle {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Continuous (angle a b) := by
  have h : Continuous (fun r : ℝ => a*b*π/2 - (a+b)*r + r^2/2) := by fun_prop
  exact (h.add (continuous_cap ha b)).add (continuous_cap hb a)

private def area (a b r t : ℝ) :=
  (a - r*cos t) * (b - r*sin t)

private def correction (a b r t : ℝ) :=
  max (r*cos t - a) 0 * (b - r*sin t)

private def primitive (a b r t : ℝ) :=
  a*b*t - b*(r*sin t) + a*(r*cos t) + (r*sin t)^2/2

private theorem continuous_area (a b r : ℝ) : Continuous (area a b r) := by
  unfold area
  fun_prop

private theorem continuous_correction (a b r : ℝ) : Continuous (correction a b r) := by
  unfold correction
  fun_prop

private theorem sector (a b r t : ℝ) :
    (∫ u in (0:ℝ)..t, area a b r u) = primitive a b r t - a*r := by
  have hd (u : ℝ) : HasDerivAt (primitive a b r) (area a b r u) u := by
    have hs := (hasDerivAt_sin u).const_mul r
    have hc := (hasDerivAt_cos u).const_mul r
    have hi := (hasDerivAt_id' u).const_mul (a*b)
    convert ((hi.sub (hs.const_mul b)).add (hc.const_mul a)).add
      ((hs.pow 2).div_const 2) using 1
    unfold area
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    ((continuous_area a b r).intervalIntegrable _ _)]
  simp [primitive]

private theorem circle (r t : ℝ) : (r*cos t)^2 + (r*sin t)^2 = r^2 := by
  rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one]

private theorem cutValue {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (h : a < r)
    (hcos : r * cos (arccos (a/r)) = a) (b : ℝ) :
    -(primitive a b r (arccos (a/r)) - a*r) = cap a b r := by
  let t := arccos (a/r)
  have hsin : r * sin t = √(r^2 - a^2) := by
    have he := circle r t
    rw [hcos] at he
    rw [← show (r*sin t)^2 = r^2 - a^2 by linarith, sqrt_sq]
    exact mul_nonneg hr.le (sin_nonneg_of_nonneg_of_le_pi (arccos_nonneg _) (arccos_le_pi _))
  unfold primitive cap
  rw [if_pos h, hcos, hsin, sq_sqrt (by nlinarith : 0 ≤ r^2 - a^2)]
  ring

private theorem cap_integral {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (b : ℝ) :
    (∫ u in (0:ℝ)..π/2, correction a b r u) = cap a b r := by
  have zero (t : ℝ) (ht : t ≤ π/2) (hle : ∀ u, t ≤ u → u ≤ π/2 → r*cos u ≤ a) :
      (∫ u in t..π/2, correction a b r u) = 0 := by
    calc
      _ = ∫ _ in t..π/2, (0:ℝ) := by
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [uIcc_of_le ht] at hu
        rw [correction, max_eq_right (sub_nonpos.mpr (hle u hu.1 hu.2)), zero_mul]
      _ = _ := by simp
  by_cases h : a < r
  · let t := arccos (a/r)
    have ht : 0 ≤ t := arccos_nonneg _
    have hq : t ≤ π/2 := arccos_le_pi_div_two.mpr (div_pos ha hr).le
    have hcos : r*cos t = a := by
      rw [show t = arccos (a/r) from rfl, cos_arccos (by linarith [div_pos ha hr])
        ((div_lt_one hr).mpr h).le, mul_div_cancel₀ _ hr.ne']
    have after : (∫ u in t..π/2, correction a b r u) = 0 := by
      refine zero t hq fun u hlo hhi => ?_
      exact (mul_le_mul_of_nonneg_left (cos_le_cos_of_nonneg_of_le_pi ht
        (by linarith [pi_pos]) hlo) hr.le).trans hcos.le
    have before : (∫ u in (0:ℝ)..t, correction a b r u) = ∫ u in (0:ℝ)..t, -area a b r u := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le ht] at hu
      have le := mul_le_mul_of_nonneg_left (cos_le_cos_of_nonneg_of_le_pi hu.1
        (arccos_le_pi _) hu.2) hr.le
      rw [hcos] at le
      rw [correction, max_eq_left (sub_nonneg.mpr le), area]
      ring
    have hc := continuous_correction a b r
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 t) (hc.intervalIntegrable t (π/2)), after, add_zero,
      before, intervalIntegral.integral_neg, sector]
    exact cutValue ha hr h hcos b
  · rw [cap, if_neg h]
    refine zero 0 (by positivity) fun u _ _ => ?_
    exact (mul_le_of_le_one_right hr.le (cos_le_one u)).trans (not_lt.mp h)

private theorem split_tents {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x^2+y^2 < a^2+b^2) :
    tent a x * tent b y =
      (a-x)*(b-y) + max (x-a) 0 * (b-y) + max (y-b) 0 * (a-x) := by
  unfold tent
  rw [abs_of_nonneg hx, abs_of_nonneg hy]
  rcases le_total x a with hxa | hxa
  · rw [max_eq_left (sub_nonneg.mpr hxa), max_eq_right (sub_nonpos.mpr hxa)]
    rcases le_total y b with hyb | hyb
    · rw [max_eq_left (sub_nonneg.mpr hyb), max_eq_right (sub_nonpos.mpr hyb)]
      ring
    · rw [max_eq_right (sub_nonpos.mpr hyb), max_eq_left (sub_nonneg.mpr hyb)]
      ring
  · have hyb : y ≤ b := by
      by_contra! e
      exact (not_le.mpr h) (add_le_add (pow_le_pow_left₀ ha.le hxa 2)
        (pow_le_pow_left₀ hb.le e.le 2))
    rw [max_eq_right (sub_nonpos.mpr hxa), max_eq_left (sub_nonneg.mpr hxa),
      max_eq_left (sub_nonneg.mpr hyb), max_eq_right (sub_nonpos.mpr hyb)]
    ring

private theorem quadrant {a b r : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr : 0 < r) (h : r^2 < a^2+b^2) :
    (∫ t in (0:ℝ)..π/2, tent a (r*cos t) * tent b (r*sin t)) = angle a b r := by
  let reflected (t : ℝ) := correction b a r (π/2 - t)
  have hc : Continuous reflected :=
    (continuous_correction b a r).comp (continuous_const.sub continuous_id)
  have hi := continuous_area a b r
  have hj := continuous_correction a b r
  calc
    _ = ∫ t in (0:ℝ)..π/2, area a b r t + correction a b r t + reflected t := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le (by positivity : 0 ≤ π/2)] at ht
      have hx := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [ht.1, pi_pos]) ht.2
      have hy := sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, pi_pos])
      unfold reflected correction area
      rw [cos_pi_div_two_sub, sin_pi_div_two_sub]
      exact split_tents ha hb (mul_nonneg hr.le hx) (mul_nonneg hr.le hy)
        ((circle r t).trans_lt h)
    _ = _ := by
      rw [intervalIntegral.integral_add ((hi.add hj).intervalIntegrable _ _)
        (hc.intervalIntegrable _ _), intervalIntegral.integral_add
        (hi.intervalIntegrable _ _) (hj.intervalIntegrable _ _)]
      unfold reflected
      rw [intervalIntegral.integral_comp_sub_left (correction b a r), sub_self, sub_zero,
        cap_integral ha hr, cap_integral hb hr, sector]
      simp only [primitive, sin_pi_div_two, cos_pi_div_two, angle]
      ring

/-- The sides can be exchanged, with no restrictions on which of the two
cuts are reached by the circle. -/
theorem angular {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (h : r^2 < a^2+b^2) :
    (∫ θ in Ioo (-π) π, tent a (r * cos θ) * tent b (r * sin θ)) = 4 * angle a b r := by
  let f (t : ℝ) := tent a (r * cos t) * tent b (r * sin t)
  have hc : Continuous f :=
    ((continuous_tent a).comp (continuous_const.mul continuous_cos)).mul
      ((continuous_tent b).comp (continuous_const.mul continuous_sin))
  have even : (∫ t in (-π)..π, f t) = 2 * ∫ t in (0:ℝ)..π, f t := by
    have he := intervalIntegral.integral_comp_neg (a := 0) (b := π) f
    simp only [neg_zero, f, sin_neg, cos_neg, mul_neg, tent, abs_neg] at he
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (-π) 0) (hc.intervalIntegrable 0 π), two_mul]
    exact congrArg (· + ∫ t in (0:ℝ)..π, f t) he.symm
  have folded : (∫ t in (0:ℝ)..π, f t) = 2 * ∫ t in (0:ℝ)..π/2, f t := by
    have he := intervalIntegral.integral_comp_sub_left (a := 0) (b := π/2) f π
    simp only [sub_zero, show π - π/2 = π/2 by ring, f, sin_pi_sub, cos_pi_sub, mul_neg, tent,
      abs_neg] at he
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 (π/2)) (hc.intervalIntegrable (π/2) π), two_mul]
    exact congrArg ((∫ t in (0:ℝ)..π/2, f t) + ·) he.symm
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le
    (by linarith [pi_pos] : -π ≤ π)]
  change (∫ t in (-π)..π, f t) = _
  rw [even, folded, ← mul_assoc, show (2:ℝ)*2 = 4 by norm_num]
  exact congrArg (4 * ·) (quadrant ha hb hr h)

/-- On and beyond the diagonal, at least one triangular factor is zero. -/
theorem angular_zero {a b r : ℝ} (_ha : 0 < a) (_hb : 0 < b) (_hr : 0 < r)
    (h : a^2+b^2 ≤ r^2) :
    (∫ θ in Ioo (-π) π, tent a (r * cos θ) * tent b (r * sin θ)) = 0 := by
  have hs (t : ℝ) : tent a (r * cos t) * tent b (r * sin t) = 0 := by
    by_cases hx : a ≤ |r * cos t|
    · rw [tent, max_eq_right (sub_nonpos.mpr hx), zero_mul]
    have hy : b ≤ |r * sin t| := by
      by_contra! hn
      have left := pow_lt_pow_left₀ (not_le.mp hx) (abs_nonneg _) (by decide : 2 ≠ 0)
      have right := pow_lt_pow_left₀ hn (abs_nonneg _) (by decide : 2 ≠ 0)
      rw [sq_abs] at left right
      exact (not_lt.mpr h) ((circle r t).symm.trans_lt (add_lt_add left right))
    unfold tent
    rw [max_eq_right (sub_nonpos.mpr hy), mul_zero]
  simp only [hs, integral_zero]

#qsym_check_axioms continuous_angle
#qsym_check_axioms angular
#qsym_check_axioms angular_zero
end QSym.Distribution.BoxRadius
