import QSym.GaussianFibre

/-! Product of two centered, jointly Gaussian variables. We use independent
coordinates x,y and allow a shear c*x in the second factor. -/
noncomputable section
namespace QSym.Distribution.Gaussian.Fibre
open MeasureTheory Plane Set

private def schlafli (s t : ℝ) : ℝ :=
  Real.exp (-(t^2+s^2/t^2)/2) / t

/-- Modified Bessel function of the second kind, order zero, in
Schläfli's integral representation. Used only for positive arguments. -/
def besselK0 (s : ℝ) : ℝ :=
  (1/2) * ∫ u in Ioi (0 : ℝ), Real.exp (-(u+s^2/u)/2) / u

theorem besselK0_root (s : ℝ) : besselK0 s = ∫ t in Ioi (0 : ℝ), schlafli s t := by
  unfold besselK0
  rw [← integral_comp_rpow_Ioi_of_pos zero_lt_two, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hp : 0 < x := hx
  norm_num [schlafli,smul_eq_mul,Real.rpow_two]
  field_simp
  ring

theorem rescale (s : ℝ) {l : ℝ} (hl : 0 < l) :
    (∫ x : ℝ, l * schlafli s |l*x|) = 2 * besselK0 s := by
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun y => schlafli s |y|) l,
    smul_eq_mul, abs_of_pos (inv_pos.mpr hl), ← mul_assoc, mul_inv_cancel₀ hl.ne',
    one_mul, integral_comp_abs, besselK0_root]

/-- The variance of x is t. The independent residual variance of the
second factor is w. The value at the pole does not affect the measure. -/
def productPdf (t w c h z : ℝ) :=
  if z = h then 0 else
    Real.exp (c/w*(z-h)) * besselK0 (√((t⁻¹+c^2/w)/w)*|z-h|) /
      (Real.pi * √(t*w))

private theorem exponent {x t w l u : ℝ} (hx : x ≠ 0) (ht : 0 < t) (hw : 0 < w)
    (c z : ℝ) (hl : l^2 = t⁻¹+c^2/w) (hu : u^2 = (t⁻¹+c^2/w)/w) :
    -(2*t)⁻¹*x^2 + -(2*(x^2*w))⁻¹*(z-c*x^2)^2 =
      c/w*z + -(|l*x|^2+(u*|z|)^2/|l*x|^2)/2 := by
  rw [sq_abs, mul_pow, hl, mul_pow, hu, sq_abs]
  have H : 0 < t⁻¹+c^2/w := by positivity
  rw [show (t⁻¹+c^2/w)/w*z^2/((t⁻¹+c^2/w)*x^2) = z^2/(w*x^2) by
    field_simp; ring]
  field_simp
  ring

private theorem normalizer {x t w : ℝ} (ht : 0 < t) (hw : 0 < w) :
    √(2 * Real.pi * t) * √(2 * Real.pi * (x^2*w)) =
      2 * Real.pi * √(t*w) * |x| := by
  rw [← Real.sqrt_mul (by positivity),
      show 2*Real.pi*t*(2*Real.pi*(x^2*w)) = (2*Real.pi)^2*(t*w)*x^2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity), Real.sqrt_sq_eq_abs]

theorem productColumn (m c h : ℝ) {t w : ℝ} (ht : 0 < t) (hw : 0 < w) :
    ∀ᵐ z, (∫ x, pdf m t x * pdf (c*(x-m)^2+h) ((x-m)^2*w) z) =
      productPdf t w c h z := by
  filter_upwards [off h] with z hz
  let l := √(t⁻¹+c^2/w)
  let u := √((t⁻¹+c^2/w)/w)
  have hl : 0 < l := by unfold l; positivity
  let a := Real.exp (c/w*(z-h)) / (2 * Real.pi * √(t*w))
  have eq : (fun x => pdf m t x * pdf (c*(x-m)^2+h) ((x-m)^2*w) z) =ᵐ[volume]
      fun x => a * (l * schlafli (u*|z-h|) |l*(x-m)|) := by
    filter_upwards [off m] with x hx
    unfold pdf schlafli a
    rw [mul_mul_mul_comm, ← mul_inv, normalizer ht hw, ← Real.exp_add,
      show z-(c*(x-m)^2+h) = z-h-c*(x-m)^2 by ring,
      exponent (sub_ne_zero.mpr hx) ht hw c (z-h) (show l^2 = _ from Real.sq_sqrt (by positivity))
        (show u^2 = _ from Real.sq_sqrt (by positivity)),
      Real.exp_add, abs_mul, abs_of_pos hl]
    have hxm : 0 < |x-m| := abs_pos.mpr (sub_ne_zero.mpr hx)
    field_simp
    ring
  rw [integral_congr_ae eq, integral_const_mul, integral_sub_right_eq_self
        (fun x => l * schlafli (u*|z-h|) |l*x|) m, rescale _ hl]
  unfold a productPdf
  rw [if_neg hz]
  unfold u
  ring

theorem normalProduct (e c h : ℝ) {m n t v : ℝ} (ht : 0 < t) (hv : 0 < v) (he : e ≠ 0)
    {k : ℝ → ℝ → Option (D ℝ)}
    (hk : ∀ x y, k x y = some (.dirac (e*(x-m)*(y-n) + (c*(x-m)^2+h)))) :
    Cell (pdf m t) (pdf n v) k univ
      (.density (fun z => some (productPdf t (e^2*v) c h z)) some) := by
  refine image (s:=fun x => e*(x-m)) (t:=fun x => c*(x-m)^2+h)
    (integrable _ ht) (by unfold pdf; fun_prop) hv (by fun_prop) (by fun_prop) ?_ ?_ hk
  · filter_upwards [off m] with x hx using mul_ne_zero he (sub_ne_zero.mpr hx)
  · simp_rw [show ∀ x, (e*(x-m))^2*v = (x-m)^2*(e^2*v) by intro x; ring]
    exact productColumn m c h ht (by positivity)

#qsym_check_axioms normalProduct
end QSym.Distribution.Gaussian.Fibre
