import QSym.BesselTail
import QSym.ExponentialVariance
import QSym.GaussianPartition

/-! Gaussian scales with a signed affine variance. Only the positive
half of the outer Gaussian supplies successful values. Multiplicative
convolution evaluates the density there, and a reciprocal beta factor
integrates it from the center to an arbitrary signed threshold. -/
noncomputable section
namespace QSym.Special
open MeasureTheory Real Set

/-- The gamma factors of the Meijer G with lower parameters 0, 1/4, 1/2. -/
def scaleProduct :=
  mellinPair (gammaKernel (1/4)) (mellinPair (gammaKernel (1/2)) (gammaKernel 0))

/-- The reciprocal beta kernel has Mellin transform
Γ(1/4-s) / Γ(5/4-s) in its strip of convergence. -/
def reciprocalBeta (x : ℝ) := if 1 < x then (x⁻¹) ^ ((1:ℝ)/4) else 0

/-- The G function with upper parameter 3/4, numerator lower parameters
0, 1/4, 1/2 and denominator lower parameter −1/4. -/
def meijerGScale := mellinPair scaleProduct reciprocalBeta

theorem quarter {x : ℝ} (hx : 0 ≤ x) : x ^ ((1:ℝ)/4) = √(√x) := by
  rw [sqrt_eq_rpow, sqrt_eq_rpow, ← Real.rpow_mul hx]
  norm_num

theorem half_pair {x : ℝ} (hx : 0 < x) :
    mellinPair (gammaKernel (1/2)) (gammaKernel 0) x = √π * exp (-(2*√x)) := by
  have h := (besselK_scale one_pos hx (one_ne_zero : (1:ℕ) ≠ 0) (1/2)).2
  simp only [pow_one, one_mul, div_one, Nat.cast_one] at h
  have e : mellinPair (gammaKernel (1/2)) (gammaKernel 0) x =
      ∫ t in Ioi (0:ℝ), t^((1:ℝ)/2) * t⁻¹ * exp (-(t+x/t)) := by
    unfold mellinPair
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [gammaKernel, neg_add, exp_add, rpow_zero]
    ring
  rw [e, h, besselK_half, ← sqrt_eq_rpow, ← mul_assoc]
  congr 1
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity), sq_sqrt pi_pos.le]
  field_simp
  ring

/-- Integrate the multiplicative kernel after a fourth power change
of variable. The endpoint at zero has no effect on the integral. -/
theorem meijerGScale_eval {z : ℝ} (hz : 0 < z) :
    meijerGScale z = 4 * ∫ t in Ioo (0:ℝ) 1, scaleProduct (z*t^4) := by
  let u := fun t : ℝ => z*t^4
  have der (t : ℝ) : HasDerivAt u (4*z*t^3) t := by
    refine ((hasDerivAt_pow 4 t).const_mul z).congr_deriv ?_
    norm_num; ring
  have inj : InjOn u (Ioo 0 1) := by
    have mon : StrictMonoOn u (Ioo 0 1) := by
      intro x hx y _ h
      exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h hx.1.le (by norm_num)) hz
    exact mon.injOn
  have img : u '' Ioo 0 1 = Ioo 0 z := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, ⟨ht,hl⟩,rfl⟩
      exact ⟨mul_pos hz (pow_pos ht _), mul_lt_of_lt_one_right hz
        (pow_lt_one₀ ht.le hl (by norm_num))⟩
    intro x hx
    have hp := div_pos hx.1 hz
    have hl := (div_lt_one hz).mpr hx.2
    have less {t : ℝ} (ht : 0 < t) (h : t < 1) : √t < 1 := by simpa using sqrt_lt_sqrt ht.le h
    refine ⟨√(√(x/z)), ⟨by positivity, less (sqrt_pos.2 hp) (less hp hl)⟩, ?_⟩
    unfold u
    rw [show 4 = 2*2 by rfl, pow_mul, sq_sqrt (by positivity), sq_sqrt hp.le, mul_div_cancel₀ _ hz.ne']
  have eq : meijerGScale z = ∫ x in Ioo (0:ℝ) z, scaleProduct x * (x/z)^((1:ℝ)/4) * x⁻¹ := by
    have h : Ioi (0:ℝ) ∩ Iio z = Ioo 0 z := rfl
    rw [meijerGScale, mellinPair, ← h, ← setIntegral_indicator measurableSet_Iio]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hp : 0 < x := hx
    simp [reciprocalBeta, one_lt_div hp, indicator]
  rw [eq, ← img, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun t _ => (der t).hasDerivWithinAt) inj, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have hp := ht.1
  have root : (u t/z)^((1:ℝ)/4) = t := by
    unfold u
    rw [mul_div_cancel_left₀ _ hz.ne', quarter (by positivity), show 4 = 2*2 by rfl,
      pow_mul, sqrt_sq (sq_nonneg _), sqrt_sq hp.le]
  rw [abs_of_pos (by positivity), smul_eq_mul, root]
  unfold u
  field_simp
  ring

#qsym_check_axioms meijerGScale_eval
end QSym.Special

namespace QSym.Distribution.Gaussian.VarianceScale
open MeasureTheory Real Set Special

def closed (w v z : ℝ) :=
  1/4 + (2/w)^((1:ℝ)/4) * z * meijerGScale (z^4/(32*w*v^2)) / (16 * √v * π^((3:ℝ)/2))

private def factor (w v : ℝ) := (2/w)^((1:ℝ)/4) / (4 * √v * π^((3:ℝ)/2))

def marginal (w v x : ℝ) := factor w v * scaleProduct (x^4/(32*w*v^2))

private theorem constant {w v t : ℝ} (hw : 0 < w) (hv : 0 < v) (ht : 0 < t) :
    (√(2*π*w))⁻¹ * (√(2*π*(v*t)))⁻¹ =
    factor w v * (t/w * ((t^2/(2*w))^((1:ℝ)/4) * √π * (t^2/(2*w))⁻¹)) := by
  unfold factor
  rw [show (3:ℝ)/2 = 1/2+1 by norm_num, rpow_add pi_pos, ← sqrt_eq_rpow, rpow_one,
    quarter (by positivity), quarter (by positivity)]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  simp (disch := positivity) only [mul_pow, div_pow, inv_pow, sq_sqrt]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  simp (disch := positivity) only [mul_pow, div_pow, inv_pow, sq_sqrt]
  field_simp
  ring

/-- The substitution u = t²/(2w) turns the outer density into the
gamma factor of order 1/4. The inner one supplies the half-order pair. -/
theorem column {w v x : ℝ} (hw : 0 < w) (hv : 0 < v) (hx : x ≠ 0) :
    (∫ t in Ioi (0:ℝ), pdf 0 w t * pdf 0 (v*t) x) = marginal w v x := by
  let u := fun t : ℝ => t^2/(2*w)
  have der (t : ℝ) : HasDerivAt u (t/w) t := by
    refine ((hasDerivAt_pow 2 t).div_const (2*w)).congr_deriv ?_
    norm_num
    ring
  have inj : InjOn u (Ioi 0) := by
    have hm : StrictMonoOn u (Ioi 0) := by
      intro x hx y _ h
      exact div_lt_div_of_pos_right (pow_lt_pow_left₀ h (mem_Ioi.mp hx).le (by norm_num)) (by positivity)
    exact hm.injOn
  have img : u '' Ioi 0 = Ioi 0 := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t,ht,rfl⟩
      exact div_pos (sq_pos_of_pos (mem_Ioi.mp ht)) (by positivity)
    intro y hy
    have h : 0 < y := hy
    exact ⟨√(y*(2*w)), by rw [mem_Ioi]; positivity, by
      unfold u
      rw [sq_sqrt (by positivity), mul_div_cancel_right₀ _ (by positivity)]⟩
  rw [marginal, scaleProduct, mellinPair]
  conv_rhs => rw [← img]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun t _ => (der t).hasDerivWithinAt) inj, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht' : 0 < t := ht
  have hu : 0 < u t := by unfold u; positivity
  have hx2 : 0 < x^2 := sq_pos_of_ne_zero hx
  have hs : x^4/(32*w*v^2) / u t = (x^2/(4*v*t))^2 := by
    unfold u
    field_simp
    ring
  rw [abs_of_pos (div_pos ht' hw), smul_eq_mul, hs, half_pair (sq_pos_of_pos (by positivity)),
    sqrt_sq (by positivity), gammaKernel]
  simp only [u, pdf, sub_zero]
  rw [show -(2*w)⁻¹*t^2 = -(t^2/(2*w)) by ring,
    show -(2*(v*t))⁻¹*x^2 = -(2*(x^2/(4*v*t))) by field_simp; ring,
    mul_mul_mul_comm, constant hw hv ht']
  ring

#qsym_check_axioms column

theorem mixing {w v : ℝ} (hw : 0 < w) (hv : 0 < v) :
    ExponentialVariance.Mixing 0 v (pdf 0 w) (marginal w v) :=
  ⟨hv, by unfold pdf; fun_prop, (integrable 0 hw).integrableOn, fun hx => column hw hv hx⟩

private theorem mass {w v : ℝ} (hw : 0 < w) (hv : 0 < v) (z : ℝ) :
    (∫ t in Ioi (0:ℝ), pdf 0 w t * ∫ x in Iic z, pdf 0 (v*t) x) =
    ∫ x in Iic z, marginal w v x := by
  have h := ((mixing hw hv).pairing ((Iic z).indicator (fun _ => 1))
    (measurable_const.indicator measurableSet_Iic) ⟨1, by
      intro x
      by_cases hx : x ≤ z <;> simp [indicator, hx]⟩).2.2
  simpa only [← indicator_mul_right, mul_one, integral_indicator measurableSet_Iic] using h

private theorem shift {w v : ℝ} (hw : 0 < w) (hv : 0 < v) (z : ℝ) :
    (∫ x in (0:ℝ)..z, marginal w v x) = closed w v z - 1/4 := by
  by_cases hz : z = 0
  · subst z
    simp [closed]
  have harg : 0 < z^4/(32*w*v^2) := by positivity
  have p := intervalIntegral.smul_integral_comp_mul_left (f := marginal w v) (a:=0) (b:=1) z
  rw [smul_eq_mul, mul_zero, mul_one, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo] at p
  have e (t : ℝ) : marginal w v (z*t) = factor w v * scaleProduct (z^4/(32*w*v^2)*t^4) := by
    rw [marginal, mul_pow, mul_div_right_comm]
  rw [← p, closed, meijerGScale_eval harg]
  simp_rw [e]
  rw [integral_const_mul]
  unfold factor
  ring

/-- Success mass of the two-stage centered Gaussian below any signed cut. -/
theorem cdf {w v : ℝ} (hw : 0 < w) (hv : 0 < v) (z : ℝ) :
    (∫ t in Ioi (0:ℝ), pdf 0 w t * ∫ x in Iic z, pdf 0 (v*t) x) = closed w v z := by
  have mid : (∫ x in Iic 0, marginal w v x) = 1/4 := by
    rw [← mass hw hv 0]
    calc
      _ = ∫ t in Ioi (0:ℝ), pdf 0 w t * (1/2) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        rw [Partition.lower 0 (mul_pos hv (mem_Ioi.mp ht)), Partition.cdf_center]
      _ = _ := by
        rw [integral_mul_const, Partition.upper 0 hw, Partition.cdf_center]
        norm_num
  have hi : Integrable (marginal w v) := by
    simpa only [mul_one] using ((mixing hw hv).pairing (fun _ => 1)
      measurable_const ⟨1, by simp⟩).2.1
  have h := intervalIntegral.integral_Iic_sub_Iic (a:=0) (b:=z) hi.integrableOn hi.integrableOn
  rw [mid, shift hw hv] at h
  rw [mass hw hv z]
  exact sub_left_inj.mp h

#qsym_check_axioms cdf

/-- The two positive scales enter the answer only through w v² / 2. -/
theorem closed_eq {w v : ℝ} (hw : 0 < w) (hv : 0 < v) (z : ℝ) :
    closed w v z = 1/4 + z * meijerGScale (z^4/(64*(w*v^2/2))) /
      (16 * (w*v^2/2)^((1:ℝ)/4) * π^((3:ℝ)/2)) := by
  have e : (2/w)^((1:ℝ)/4) * (w*v^2/2)^((1:ℝ)/4) = √v := by
    rw [← mul_rpow (by positivity) (by positivity),
      show 2/w * (w*v^2/2) = v^2 by field_simp; ring,
      quarter (sq_nonneg _), sqrt_sq hv.le]
  rw [closed, show 64*(w*v^2/2) = 32*w*v^2 by ring, ← e]
  congr 1
  field_simp
  ring

#qsym_check_axioms closed_eq
end QSym.Distribution.Gaussian.VarianceScale
