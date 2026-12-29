import QSym.GaussianQuotient
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-! The quotient of a centered Gaussian by an independent squared radius
in three coordinates. Its scaled density uses one Meijer G. The Mellin
transform verifies both upper parameters and the normalization. -/
noncomputable section
namespace QSym.Distribution.Gaussian.Ratio
open Real Set MeasureTheory

/-- Euler integral of G_{2,1}^{1,2} with upper parameters −1/4 and
−3/4 and lower parameter zero. Its transform is proved on the full
real strip of convergence in `meijerG_mellin`. -/
def meijerG (z : ℝ) :=
  √π / (2:ℝ)^((3:ℝ)/2) * ∫ u in Ioi (0:ℝ), u^((3:ℝ)/2) * exp (-u - z/4 * u^2)

def density (v c r : ℝ) :=
  if r = 0 then 3 * √(v/(2*π)) / |c|
  else 8 * √v / |c| * meijerG (8*v*(r/c)^2) / π^((3:ℝ)/2)

private theorem three_halves {x : ℝ} (hx : 0 < x) : x ^ ((3:ℝ)/2) = x * √x := by
  rw [show (3:ℝ)/2 = 1 + 1/2 by norm_num, rpow_add hx, rpow_one, sqrt_eq_rpow]

private theorem scaled_row {v c u : ℝ} (hv : 0 < v) (hc : c ≠ 0) (hu : 0 < u) (r : ℝ) :
    2*v * (chi v (2*v*u) * (2*v*u / |c| * pdf 0 v (2*v*u/c*r))) =
      2*√(2*v)/(π*|c|) * (u^((3:ℝ)/2) * exp (-u - (8*v*(r/c)^2)/4 * u^2)) := by
  have he : -u - (8*v*(r/c)^2)/4 * u^2 =
      -(2*v)⁻¹ * (2*v*u) + -(2*v)⁻¹ * (2*v*u/c*r-0)^2 := by
    field_simp
    ring
  rw [chi, if_pos (show 0 < 2*v*u by positivity), pdf, he, exp_add,
    three_halves hu, sqrt_mul (show 0 ≤ 2*v by positivity)]
  have hp : 0 < 2*π*v := by positivity
  have hs := sqrt_pos.2 hp
  have := abs_pos.mpr hc
  field_simp
  ring_nf
  rw [show √(2:ℝ)^3 = 2*√2 by rw [pow_succ,sq_sqrt zero_le_two],
    show √v^3 = v*√v by rw [pow_succ,sq_sqrt hv.le], sq_sqrt pi_pos.le]
  ring

private theorem zero_integral :
    (∫ u in Ioi (0:ℝ), u^((3:ℝ)/2) * exp (-u)) = 3 * √π / 4 := by
  have h := Gamma_eq_integral (show (0:ℝ) < 1/2 + 1 + 1 by norm_num)
  rw [Gamma_add_one (by norm_num : (1:ℝ)/2 + 1 ≠ 0),
    Gamma_add_one (by norm_num : (1:ℝ)/2 ≠ 0), Gamma_one_half_eq,
    show (1:ℝ)/2+1+1-1 = 3/2 by norm_num] at h
  refine Eq.trans ?_ (h.symm.trans (by ring))
  exact setIntegral_congr_fun measurableSet_Ioi fun u _ => mul_comm _ _

private theorem scaled_integral {v c : ℝ} (hv : 0 < v) (hc : c ≠ 0) (r : ℝ) :
    mixture v c r = 2*√(2*v)/(π*|c|) *
      (∫ u in Ioi (0:ℝ), u^((3:ℝ)/2) * exp (-u - (8*v*(r/c)^2)/4 * u^2)) := by
  let f (q : ℝ) := chi v q * (q / |c| * pdf 0 v (q/c*r))
  have h := integral_comp_mul_left_Ioi f 0 (show 0 < 2*v by positivity)
  rw [mul_zero, smul_eq_mul, ← div_eq_inv_mul] at h
  have e : (∫ q in Ioi (0:ℝ), f q) = mixture v c r := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro q hq
    change chi v q * _ = 0
    rw [chi, if_neg (mt mem_Ioi.mpr hq), zero_mul]
  rw [← e, ← (eq_div_iff (show 2*v ≠ 0 by positivity)).mp h, mul_comm _ (2*v),
    ← integral_const_mul, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun u hu => scaled_row hv hc hu r

theorem closed {v c : ℝ} (hv : 0 < v) (hc : c ≠ 0) (r : ℝ) :
    mixture v c r = density v c r := by
  rw [scaled_integral hv hc, density]
  have hp := pi_pos
  have hπ := sqrt_pos.2 hp
  have ht : 0 < √(2:ℝ) := by positivity
  have h := abs_pos.mpr hc
  split
  · subst r
    simp only [zero_div, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, sub_zero]
    rw [zero_integral]
    rw [sqrt_div hv.le, sqrt_mul zero_le_two, sqrt_mul zero_le_two]
    field_simp
    ring_nf
    rw [sq_sqrt zero_le_two, sq_sqrt hp.le]
    ring
  · rw [meijerG, three_halves two_pos, three_halves pi_pos, sqrt_mul zero_le_two]
    generalize (∫ u in Ioi (0:ℝ), u^((3:ℝ)/2) * exp (-u - (8*v*(r/c)^2)/4 * u^2)) = A
    field_simp
    ring_nf
    rw [sq_sqrt zero_le_two]
    ring

#qsym_check_axioms closed

private def transform (s u z : ℝ) :=
  z^(s-1) * (u^((3:ℝ)/2) * exp (-u - z/4 * u^2))

private theorem transform_row {s u : ℝ} (hs : 0 < s) (hu : 0 < u) :
    IntegrableOn (transform s u) (Ioi 0) ∧
      (∫ z in Ioi (0:ℝ), transform s u z) =
        (4^s * Gamma s) * (exp (-u) * u^((5:ℝ)/2-2*s-1)) := by
  have he : transform s u = fun z =>
      (u^((3:ℝ)/2) * exp (-u)) * (z^(s-1) * exp (-(u^2/4) * z^(1:ℝ))) := by
    funext z
    rw [transform, rpow_one, show -u-z/4*u^2 = -u + -(u^2/4)*z by ring, exp_add]
    ring
  have hp : 0 < u^2/4 := by positivity
  have hq : -1 < s-1 := by linarith
  rw [he]
  refine ⟨(integrableOn_rpow_mul_exp_neg_mul_rpow hq le_rfl hp).const_mul _, ?_⟩
  rw [integral_const_mul, integral_rpow_mul_exp_neg_mul_rpow one_pos hq hp,
    sub_add_cancel, div_one, div_one, div_one, mul_one,
    div_rpow (sq_nonneg _) (show (0:ℝ) ≤ 4 by norm_num),
    ← rpow_two, ← rpow_mul hu.le, rpow_neg (show (0:ℝ) ≤ 4 by norm_num),
    div_inv_eq_mul,
    show (5:ℝ)/2-2*s-1 = 3/2+2*(-s) by ring, rpow_add hu]
  ring

private theorem transform_integrable {s : ℝ} (hs : 0 < s) (ht : s < 5/4) :
    Integrable (Function.uncurry (transform s))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  apply (integrable_prod_iff (by apply Measurable.aestronglyMeasurable; unfold Function.uncurry transform; fun_prop)).mpr
  refine ⟨(ae_restrict_mem measurableSet_Ioi).mono fun u hu => (transform_row hs hu).1, ?_⟩
  have h := GammaIntegral_convergent (show 0 < (5:ℝ)/2-2*s by linarith)
  refine (h.const_mul (4^s * Gamma s)).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  change 4^s * Gamma s * (exp (-u) * u^((5:ℝ)/2-2*s-1)) =
    ∫ z in Ioi (0:ℝ), ‖transform s u z‖
  rw [← (transform_row hs hu).2]
  refine setIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
  have h₁ := mem_Ioi.mp hu
  have h₂ := mem_Ioi.mp hz
  exact (Real.norm_of_nonneg (by unfold transform; positivity)).symm

private theorem duplication {s : ℝ} (hs : s < 5/4) :
    √π / (2:ℝ)^((3:ℝ)/2) * (4^s * Gamma s * Gamma ((5:ℝ)/2-2*s)) =
      Gamma s * Gamma (5/4-s) * Gamma (7/4-s) := by
  have eq := Gamma_mul_Gamma_add_half_of_pos (sub_pos.mpr hs)
  rw [show (5:ℝ)/4-s+1/2 = 7/4-s by ring, show 2*((5:ℝ)/4-s) = 5/2-2*s by ring] at eq
  rw [mul_assoc (Gamma s), eq,
    show (1:ℝ) - (5/2-2*s) = 2*s - 3/2 by ring, rpow_sub two_pos,
    rpow_mul zero_le_two, rpow_two, show (2:ℝ)^2 = 4 by norm_num]
  ring

/-- The standard parameter identification uses the Mellin density
Γ(s) Γ(1−(−1/4)−s) Γ(1−(−3/4)−s). -/
theorem meijerG_mellin {s : ℝ} (hs : 0 < s) (ht : s < 5/4) :
    (∫ z in Ioi (0:ℝ), z^(s-1) * meijerG z) =
      Gamma s * Gamma (5/4-s) * Gamma (7/4-s) := by
  have eq (z : ℝ) : z^(s-1) * meijerG z =
      √π / (2:ℝ)^((3:ℝ)/2) * (∫ u in Ioi (0:ℝ), transform s u z) := by
    unfold meijerG transform
    rw [integral_const_mul]
    ring
  simp_rw [eq]
  rw [integral_const_mul, ← integral_integral_swap (transform_integrable hs ht), ← duplication ht,
    Gamma_eq_integral (show 0 < (5:ℝ)/2-2*s by linarith), ← integral_const_mul (4^s * Gamma s)]
  refine congrArg (fun x => √π / (2:ℝ)^((3:ℝ)/2) * x) ?_
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  exact (transform_row hs (mem_Ioi.mp hu)).2

#qsym_check_axioms meijerG_mellin
end QSym.Distribution.Gaussian.Ratio
