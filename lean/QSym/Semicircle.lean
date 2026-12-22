import QSym.DistributionCauchy
import Mathlib.Analysis.SpecialFunctions.Integrals

/-! The area below the square root of a concave quadratic.  Substitution by
a sine handles the two roots without differentiating an inverse at either one. -/

noncomputable section
namespace QSym.Distribution.StepSource.Semicircle
open Real Set

private theorem angular (m r k : ℝ) (hr : 0 < r) (hk : 0 < k)
    (a b : ℝ) (ha : a ∈ Icc (-(π/2)) (π/2)) (hb : b ∈ Icc (-(π/2)) (π/2)) :
    (∫ x in m + r * sin a..m + r * sin b, √(k * (r^2 - (x-m)^2))) =
      √k * r^2 * ((cos b * sin b - cos a * sin a + b - a) / 2) := by
  let f (t : ℝ) := m + r * sin t
  let g (x : ℝ) := √(k * (r^2 - (x-m)^2))
  have h (t : ℝ) (_ : t ∈ uIcc a b) : HasDerivAt f (r * cos t) t :=
    ((Real.hasDerivAt_sin t).const_mul r).const_add m
  calc
    _ = ∫ t in a..b, g (f t) * (r * cos t) :=
      (intervalIntegral.integral_comp_mul_deriv (g := g) h (by fun_prop)
        (by unfold g; fun_prop)).symm
    _ = ∫ t in a..b, (√k * r^2) * cos t ^ 2 := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      have hc := Real.cos_nonneg_of_mem_Icc (uIcc_subset_Icc ha hb ht)
      have eq : r^2 - (f t - m)^2 = (r * cos t)^2 := by
        unfold f
        linear_combination -r^2 * Real.sin_sq_add_cos_sq t
      unfold g
      rw [eq, Real.sqrt_mul hk.le, Real.sqrt_sq (mul_nonneg hr.le hc)]
      ring
    _ = _ := by rw [intervalIntegral.integral_const_mul, integral_cos_sq]

/-- Twice the signed area from 0 to the unit coordinate `u`, for `-1 ≤ u ≤ 1`. -/
def primitive (u : ℝ) : ℝ := arcsin u + u * √(1 - u^2)

/-- A cut of an arch, including either or both endpoints. -/
theorem areaBetween (m r k : ℝ) (hr : 0 < r) (hk : 0 < k) (a b : ℝ)
    (ha : a ∈ Icc (m-r) (m+r)) (hb : b ∈ Icc (m-r) (m+r)) :
    (∫ x in a..b, √(k * (r^2 - (x-m)^2))) =
      √k * r^2 * (primitive ((b-m)/r) - primitive ((a-m)/r)) / 2 := by
  have hs (x : ℝ) (hx : x ∈ Icc (m-r) (m+r)) :
      sin (arcsin ((x-m)/r)) = (x-m)/r :=
    sin_arcsin ((le_div_iff₀ hr).mpr (by linarith [hx.1]))
      ((div_le_iff₀ hr).mpr (by linarith [hx.2]))
  have ht (x : ℝ) : arcsin ((x-m)/r) ∈ Icc (-(π/2)) (π/2) :=
    ⟨neg_pi_div_two_le_arcsin _, arcsin_le_pi_div_two _⟩
  have he (x : ℝ) : m + r * ((x-m)/r) = x := by
    field_simp
  have h := angular m r k hr hk _ _ (ht a) (ht b)
  rw [hs a ha, hs b hb, he, he, cos_arcsin, cos_arcsin] at h
  rw [h]
  unfold primitive
  ring

theorem area (m r k : ℝ) (hr : 0 < r) (hk : 0 < k) :
    (∫ x in m-r..m+r, √(k * (r^2 - (x-m)^2))) = √k * r^2 * π / 2 := by
  have h := angular m r k hr hk (-(π/2)) (π/2)
    ⟨le_rfl, neg_le_self pi_div_two_pos.le⟩ ⟨neg_le_self pi_div_two_pos.le, le_rfl⟩
  simp only [sin_neg, sin_pi_div_two, cos_neg, cos_pi_div_two, mul_neg, mul_one,
    ← sub_eq_add_neg] at h
  rw [h]
  ring

theorem leftArea (m r k : ℝ) (hr : 0 < r) (hk : 0 < k) :
    (∫ x in m-r..m, √(k * (r^2 - (x-m)^2))) = √k * r^2 * π / 4 := by
  have h := angular m r k hr hk (-(π/2)) 0
    ⟨le_rfl, neg_le_self pi_div_two_pos.le⟩ ⟨neg_nonpos.mpr pi_div_two_pos.le, pi_div_two_pos.le⟩
  simp only [sin_neg, sin_pi_div_two, cos_neg, cos_pi_div_two, sin_zero, mul_zero, add_zero,
    mul_neg, mul_one, ← sub_eq_add_neg] at h
  rw [h]
  ring

theorem rightArea (m r k : ℝ) (hr : 0 < r) (hk : 0 < k) :
    (∫ x in m..m+r, √(k * (r^2 - (x-m)^2))) = √k * r^2 * π / 4 := by
  have h := angular m r k hr hk 0 (π/2)
    ⟨neg_nonpos.mpr pi_div_two_pos.le, pi_div_two_pos.le⟩ ⟨neg_le_self pi_div_two_pos.le, le_rfl⟩
  simp only [sin_pi_div_two, cos_pi_div_two, sin_zero, mul_zero, add_zero, mul_one] at h
  rw [h]
  ring

end QSym.Distribution.StepSource.Semicircle
