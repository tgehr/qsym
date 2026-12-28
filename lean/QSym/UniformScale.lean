import QSym.GaussianFibre

/-! A uniform scale interval can cross zero. Use an odd primitive for
the even Gaussian row, with a separate choice of density at its centre. -/
noncomputable section
namespace QSym.Distribution.Gaussian.Fibre
open MeasureTheory Plane Set

private def kernel (u x : ℝ) := Real.exp (-(u/x^2)) / |x|

/-- The exponential integral E₁, evaluated only at positive arguments. -/
def E1 (u : ℝ) := ∫ t in Ici (1:ℝ), Real.exp (-(u*t)) / t

/-- Substitute t = 1/x² in the defining integral. -/
theorem E1_unit (u : ℝ) : E1 u = 2 * ∫ x in (0:ℝ)..1, kernel u x := by
  let f := (Ici (1:ℝ)).indicator fun t => Real.exp (-(u*t)) / t
  have H : E1 u = ∫ t in Ioi (0:ℝ), f t := by
    unfold f E1
    rw [setIntegral_indicator measurableSet_Ici,
      inter_eq_right.mpr (show Ici (1:ℝ) ⊆ Ioi 0 from fun t ht => lt_of_lt_of_le (zero_lt_one : (0:ℝ) < 1) ht)]
  rw [H, ← integral_comp_rpow_Ioi f (p:=-2) (by norm_num),
      intervalIntegral.integral_of_le zero_le_one, ← Ioi_inter_Iic,
      ← setIntegral_indicator measurableSet_Iic, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hp : 0 < x := hx
  have rng : (x^2)⁻¹ ∈ Ici (1:ℝ) ↔ x ∈ Iic (1:ℝ) := by
    rw [mem_Ici, mem_Iic, one_le_inv₀ (by positivity : 0 < x^2)]
    constructor <;> intro h <;> nlinarith
  rw [show (-2:ℝ)-1 = -((3:ℕ):ℝ) by norm_num, Real.rpow_neg hp.le,
    Real.rpow_natCast, Real.rpow_neg hp.le, Real.rpow_two, smul_eq_mul]
  by_cases h : x ∈ Iic (1:ℝ)
  · simp only [f,indicator_of_mem (rng.mpr h),indicator_of_mem h,kernel,abs_of_pos hp,
      abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2), div_eq_mul_inv]
    field_simp
    ring
  · simp [f,indicator_of_not_mem (rng.not.mpr h),indicator_of_not_mem h]

def side (u x : ℝ) :=
  if x = 0 then 0 else if x < 0 then -E1 (u/x^2) else E1 (u/x^2)

private theorem finite {u : ℝ} (hu : 0 < u) (a b : ℝ) :
    IntervalIntegrable (kernel u) volume a b := by
  have h : Continuous (fun x : ℝ => |x| / u) := by fun_prop
  refine (h.intervalIntegrable a b).mono_fun (by unfold kernel; exact
    (show Measurable (fun x : ℝ => Real.exp (-(u/x^2)) / |x|) by fun_prop).aestronglyMeasurable) ?_
  refine Filter.Eventually.of_forall fun x => ?_
  simp only [kernel,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ Real.exp (-(u/x^2)) / |x| by positivity),
    abs_of_nonneg (show 0 ≤ |x|/u by positivity)]
  by_cases hx : x = 0
  · simp [hx]
  have h0 : 0 < |x| := abs_pos.mpr hx
  rw [div_le_div_iff₀ h0 hu, ← sq, sq_abs, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _),
    ← div_le_iff₀ (sq_pos_of_ne_zero hx)]
  exact le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _)

private theorem primitive (u b : ℝ) :
    (∫ x in (0:ℝ)..b, kernel u x) = side u b / 2 := by
  by_cases hb : b = 0
  · simp [hb,side]
  have scale (x : ℝ) : kernel u (b*x) = |b|⁻¹ * kernel (u/b^2) x := by
    unfold kernel
    rw [mul_pow, ← div_div, abs_mul, div_mul_eq_div_div]
    ring
  have H := intervalIntegral.integral_comp_mul_left (a:=0) (b:=1) (kernel u) hb
  simp only [scale,intervalIntegral.integral_const_mul,smul_eq_mul,mul_zero,mul_one] at H
  rw [side,if_neg hb]
  split_ifs with h
  · rw [abs_of_neg h, inv_neg, neg_mul, ← mul_neg] at H
    rw [E1_unit]
    replace H := mul_left_cancel₀ (inv_ne_zero hb) H
    linarith
  · rw [abs_of_pos (lt_of_le_of_ne (not_lt.mp h) (Ne.symm hb))] at H
    rw [E1_unit]
    replace H := mul_left_cancel₀ (inv_ne_zero hb) H
    linarith

def scaledPdf (a b w h z : ℝ) :=
  if z = h then
    if 0 < a ∨ b < 0 then Real.log (max |a| |b| / min |a| |b|) / ((b-a)*√(2*Real.pi*w)) else 0
  else
    let u := (z-h)^2 / (2*w)
    (side u b - side u a) / (2*(b-a)*√(2*Real.pi*w))

private theorem factor (z h x : ℝ) {w : ℝ} :
    pdf h (x^2*w) z = (√(2*Real.pi*w))⁻¹ * kernel ((z-h)^2/(2*w)) x := by
  unfold pdf kernel
  rw [show 2*Real.pi*(x^2*w) = x^2*(2*Real.pi*w) by ring, Real.sqrt_mul (sq_nonneg x),
    Real.sqrt_sq_eq_abs,show -(2*(x^2*w))⁻¹*(z-h)^2 = -((z-h)^2/(2*w)/x^2) by
      simp only [div_eq_mul_inv, mul_inv]; ring]
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem scaledColumn {a b w : ℝ} (m h : ℝ) (hab : a < b) (hw : 0 < w) :
    ∀ᵐ z, (∫ x, Uniform.pdf a b x * pdf h ((x-m)^2*w) z) =
      scaledPdf (a-m) (b-m) w h z := by
  filter_upwards [off h] with z hz
  have hu : 0 < (z-h)^2/(2*w) := by have := sub_ne_zero.mpr hz; positivity
  rw [Uniform.pairing hab.le]
  simp_rw [factor _ _ _ (w:=w)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right,
    ← intervalIntegral.integral_interval_sub_left (finite hu 0 (b-m)) (finite hu 0 (a-m)),
    primitive,primitive,scaledPdf,if_neg hz, sub_sub_sub_cancel_right]
  simp only [div_eq_mul_inv, mul_inv]
  ring

theorem uniformScale (m e h : ℝ) {a b n v : ℝ} (hab : a < b) (hv : 0 < v) (he : e ≠ 0)
    {k : ℝ → ℝ → Option (D ℝ)}
    (hk : ∀ x y, k x y = some (.dirac (e*(x-m)*(y-n) + h))) :
    Cell (Uniform.pdf a b) (pdf n v) k univ
      (.density (fun z => some (scaledPdf (a-m) (b-m) (e^2*v) h z)) some) := by
  refine image (s:=fun x => e*(x-m)) (t:=fun _ => h)
    (Uniform.integrable a b) (Uniform.measurable a b) hv (by fun_prop) measurable_const ?_ ?_ hk
  · filter_upwards [off m] with x hx using mul_ne_zero he (sub_ne_zero.mpr hx)
  · simp_rw [show ∀ x, (e*(x-m))^2*v = (x-m)^2*(e^2*v) by intro x; ring]
    exact scaledColumn m h hab (by positivity)

#qsym_check_axioms uniformScale
end QSym.Distribution.Gaussian.Fibre
