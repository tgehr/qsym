import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import QSym.AxiomCheck

/-!
Two families of functions for integrals that have no elementary value: the
exponential integral, and the modified Bessel functions of the second kind.
-/
noncomputable section
namespace QSym.Special
open MeasureTheory Set Filter Topology Real

/-! The exponential integral. -/

/-- The difference quotient `(exp (-x) - 1) / x`, with its limit at zero. -/
private def fall : ℝ → ℝ := dslope (fun x => exp (-x)) 0

private theorem fall_continuous : Continuous fall := by
  rw [continuous_iff_continuousOn_univ]
  exact (continuousOn_dslope univ_mem).2 ⟨by fun_prop, by fun_prop⟩

private theorem fall_eq {x : ℝ} (h : x ≠ 0) : fall x = exp (-x) / x - x⁻¹ := by
  unfold fall
  rw [dslope_of_ne _ h, slope_def_field, neg_zero, exp_zero, sub_zero, sub_div, one_div]

/-- The exponential integral `E₁`: for a positive number the integral of `exp (-t) / t` from there to infinity, see `expint_of_pos`. For a negative one it is the principal value, so that the derivative is the same. -/
def expint (x : ℝ) : ℝ := (∫ t in Ioi (1 : ℝ), exp (-t) / t) - log x - ∫ t in (1 : ℝ)..x, fall t

theorem expint_hasDerivAt {x : ℝ} (h : x ≠ 0) : HasDerivAt expint (-(exp (-x) / x)) x := by
  have d := ((hasDerivAt_const x (∫ t in Ioi (1 : ℝ), exp (-t) / t)).sub (hasDerivAt_log h)).sub
    (intervalIntegral.integral_hasDerivAt_right (fall_continuous.intervalIntegrable 1 x) (fall_continuous.stronglyMeasurableAtFilter _ _) fall_continuous.continuousAt)
  refine d.congr_deriv ?_
  rw [fall_eq h]; ring

private theorem tail : IntegrableOn (fun t : ℝ => exp (-t) / t) (Ioi 1) := by
  refine (integrableOn_exp_neg_Ioi 1).mono' (by exact (show Measurable fun t : ℝ => exp (-t) / t by fun_prop).aestronglyMeasurable) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t (ht : 1 < t) => ?_)
  rw [norm_of_nonneg (div_nonneg (exp_pos _).le (zero_le_one.trans ht.le))]
  exact div_le_self (exp_pos _).le ht.le

private theorem away {x : ℝ} (h : 0 < x) : ∀ t ∈ uIcc 1 x, t ≠ 0 := fun _ ht => ((lt_min one_pos h).trans_le ht.1).ne'

theorem expint_of_pos {x : ℝ} (h : 0 < x) : expint x = (∫ t in Ioi (1 : ℝ), exp (-t) / t) - ∫ t in (1 : ℝ)..x, exp (-t) / t := by
  have i : IntervalIntegrable (fun t : ℝ => t⁻¹) volume 1 x := intervalIntegral.intervalIntegrable_inv (away h) continuousOn_id
  have e : ∫ t in (1 : ℝ)..x, exp (-t) / t = log x + ∫ t in (1 : ℝ)..x, fall t := by
    have l : ∫ t in (1 : ℝ)..x, t⁻¹ = log x := by rw [integral_inv_of_pos one_pos h, div_one]
    rw [← l, ← intervalIntegral.integral_add i (fall_continuous.intervalIntegrable 1 x)]
    refine intervalIntegral.integral_congr fun t ht => ?_
    dsimp only
    rw [fall_eq (away h t ht)]; ring
  rw [e]; unfold expint; ring

theorem expint_tendsto : Tendsto expint atTop (𝓝 0) := by
  have t := (tendsto_const_nhds (x := ∫ t in Ioi (1 : ℝ), exp (-t) / t)).sub (intervalIntegral_tendsto_integral_Ioi 1 tail tendsto_id)
  rw [sub_self] at t
  exact t.congr' ((eventually_gt_atTop 0).mono fun x hx => (expint_of_pos hx).symm)

private theorem falling : StrictAntiOn expint (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) (fun x hx => (expint_hasDerivAt (ne_of_gt hx)).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Ioi] at hx
  rw [(expint_hasDerivAt (ne_of_gt hx)).deriv]
  exact neg_neg_of_pos (div_pos (exp_pos _) hx)

theorem expint_pos {x : ℝ} (h : 0 < x) : 0 < expint x := by
  have l : 0 ≤ expint (x + 1) := le_of_tendsto expint_tendsto ((eventually_gt_atTop (x + 1)).mono fun y hy =>
    (falling (add_pos h one_pos) ((add_pos h one_pos).trans hy) hy).le)
  exact l.trans_lt (falling h (add_pos h one_pos) (lt_add_one x))

theorem expint_measurable : Measurable expint :=
  (measurable_const.sub measurable_log).sub (intervalIntegral.continuous_primitive (fun a b => fall_continuous.intervalIntegrable a b) 1).measurable
#qsym_check_axioms expint_hasDerivAt
#qsym_check_axioms expint_tendsto
#qsym_check_axioms expint_pos

/-! Bessel functions. -/

/-- The modified Bessel function of the second kind of an order `n` at a positive number. The integral does not exist elsewhere, and this is zero there. -/
def besselK (n s : ℝ) : ℝ := ∫ t in Ioi (0 : ℝ), exp (-(s * cosh t)) * cosh (n * t)

private theorem steep (t : ℝ) : t ^ 2 / 4 ≤ cosh t := by
  wlog h : 0 ≤ t generalizing t
  · have := this (-t) (by linarith)
    rwa [neg_sq, cosh_neg] at this
  rw [cosh_eq]
  linarith [quadratic_le_exp_of_nonneg h, exp_pos (-t)]

/-- An exponential function does not matter beside this one. -/
theorem besselK_decays {s : ℝ} (h : 0 < s) (c : ℝ) : Integrable fun t : ℝ => exp (-(s * cosh t)) * exp (c * t) := by
  refine ((integrable_exp_neg_mul_sq (by positivity : 0 < s / 8)).const_mul (exp (2 * c ^ 2 / s))).mono' (by exact (show Continuous fun t : ℝ => exp (-(s * cosh t)) * exp (c * t) by fun_prop).aestronglyMeasurable) ?_
  refine .of_forall fun t => ?_
  rw [norm_of_nonneg (by positivity), ← exp_add, ← exp_add]
  refine exp_le_exp.2 ?_
  have a := mul_le_mul_of_nonneg_left (steep t) h.le
  have b : c * t ≤ 2 * c ^ 2 / s + s / 8 * t ^ 2 := by
    have : 2 * c ^ 2 / s + s / 8 * t ^ 2 - c * t = (4 * c - s * t) ^ 2 / (8 * s) := by field_simp; ring
    linarith [div_nonneg (sq_nonneg (4 * c - s * t)) (by positivity : 0 ≤ 8 * s)]
  linarith

theorem besselK_integrable {s : ℝ} (h : 0 < s) (c : ℝ) : Integrable fun t : ℝ => exp (-(s * cosh t)) * cosh (c * t) := by
  have := ((besselK_decays h c).add (besselK_decays h (-c))).div_const 2
  refine this.congr (.of_forall fun t => ?_)
  simp only [Pi.add_apply]
  rw [cosh_eq (c * t), neg_mul]; ring

theorem besselK_even (n s : ℝ) : besselK (-n) s = besselK n s := by
  unfold besselK; simp only [neg_mul, cosh_neg]

theorem besselK_natAbs (n : ℤ) (s : ℝ) : besselK n.natAbs s = besselK n s := by
  rw [Nat.cast_natAbs, Int.cast_abs]
  rcases abs_choice (n : ℝ) with e | e <;> rw [e]
  exact besselK_even _ _

theorem besselK_nonneg (n s : ℝ) : 0 ≤ besselK n s := integral_nonneg fun _ => (mul_pos (exp_pos _) (cosh_pos _)).le

theorem besselK_pos (n : ℝ) {s : ℝ} (h : 0 < s) : 0 < besselK n s := by
  refine (setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun _ => (mul_pos (exp_pos _) (cosh_pos _)).le) (besselK_integrable h n).integrableOn).2 ?_
  rw [show Function.support (fun t : ℝ => exp (-(s * cosh t)) * cosh (n * t)) = univ from eq_univ_of_forall fun t => (mul_pos (exp_pos _) (cosh_pos _)).ne', univ_inter, volume_Ioi]
  exact ENNReal.zero_lt_top

theorem besselK_neg (n : ℝ) {s : ℝ} (h : s ≤ 0) : besselK n s = 0 := by
  refine integral_undef fun i => ?_
  have : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioi 0)) := i.mono' aestronglyMeasurable_const (.of_forall fun t => by
    rw [norm_one, ← one_mul (1 : ℝ)]
    exact mul_le_mul (one_le_exp (neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg h (cosh_pos t).le))) (one_le_cosh _) zero_le_one (exp_pos _).le)
  rcases integrableOn_const.1 this with e | e
  · exact one_ne_zero e
  · rw [volume_Ioi] at e; exact lt_irrefl _ e

/-- The derivative by the functions of the orders on both sides. -/
theorem besselK_hasDerivAt (n : ℝ) {s : ℝ} (h : s ≠ 0) : HasDerivAt (besselK n) (-((besselK (n - 1) s + besselK (n + 1) s) / 2)) s := by
  rcases lt_or_gt_of_ne h with l | l
  · rw [besselK_neg _ l.le, besselK_neg _ l.le, add_zero, zero_div, neg_zero]
    exact (hasDerivAt_const s 0).congr_of_eventuallyEq ((eventually_lt_nhds l).mono fun x hx => besselK_neg n hx.le)
  have wide (t : ℝ) : cosh t * cosh (n * t) = (cosh ((n - 1) * t) + cosh ((n + 1) * t)) / 2 := by
    rw [show (n + 1) * t = n * t + t by ring, show (n - 1) * t = n * t - t by ring, cosh_add, cosh_sub]; ring
  have half : 0 < s / 2 := half_pos l
  have dominated : Integrable (fun t : ℝ => cosh t * (exp (-(s / 2 * cosh t)) * cosh (n * t))) (volume.restrict (Ioi 0)) := by
    refine ((((besselK_integrable half (n - 1)).add (besselK_integrable half (n + 1))).div_const 2).congr (.of_forall fun t => ?_)).integrableOn
    simp only [Pi.add_apply]
    rw [mul_left_comm, wide]; ring
  have d := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ))) (F := fun s t => exp (-(s * cosh t)) * cosh (n * t))
    (F' := fun s t => -(cosh t * (exp (-(s * cosh t)) * cosh (n * t)))) (x₀ := s) (bound := fun t => cosh t * (exp (-(s / 2 * cosh t)) * cosh (n * t))) half
    (.of_forall fun x => (by fun_prop : Continuous fun t => exp (-(x * cosh t)) * cosh (n * t)).aestronglyMeasurable) (besselK_integrable l n).integrableOn
    (by fun_prop : Continuous fun t => -(cosh t * (exp (-(s * cosh t)) * cosh (n * t)))).aestronglyMeasurable
    (.of_forall fun t x hx => ?_) dominated (.of_forall fun t x _ => ?_)).2
  · refine d.congr_deriv ?_
    unfold besselK
    rw [integral_neg, ← integral_add (besselK_integrable l _).integrableOn (besselK_integrable l _).integrableOn, ← integral_div]
    refine congrArg _ (integral_congr_ae (.of_forall fun t => ?_))
    dsimp only
    rw [mul_left_comm, wide]; ring
  · have hx : s / 2 ≤ x := by
      have := (abs_lt.1 (by simpa [dist_eq] using hx : |x - s| < s / 2)).1
      linarith
    rw [norm_neg, norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hx (cosh_pos t).le))) (cosh_pos _).le) (cosh_pos t).le
  · have := (((hasDerivAt_id x).mul_const (cosh t)).neg.exp).mul_const (cosh (n * t))
    refine this.congr_deriv ?_
    simp only [id, one_mul]; ring

theorem besselK_measurable (n : ℝ) : Measurable (besselK n) :=
  measurable_of_continuousOn_compl_singleton 0 fun _ hx => (besselK_hasDerivAt n hx).continuousAt.continuousWithinAt

theorem besselK_tendsto (n : ℝ) : Tendsto (besselK n) atTop (𝓝 0) := by
  have lim : Tendsto (fun s : ℝ => exp (-(s - 1)) * besselK n 1) atTop (𝓝 0) := by
    have := (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id)).mul_const (besselK n 1)
    rw [zero_mul] at this
    exact this
  refine squeeze_zero' (.of_forall fun s => besselK_nonneg n s) ((eventually_ge_atTop 1).mono fun s hs => ?_) lim
  unfold besselK
  rw [← integral_const_mul]
  refine setIntegral_mono (besselK_integrable (one_pos.trans_le hs) n).integrableOn ((besselK_integrable one_pos n).const_mul _).integrableOn fun t => ?_
  dsimp only
  rw [← mul_assoc, ← exp_add]
  refine mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) (cosh_pos _).le
  nlinarith [one_le_cosh t]
#qsym_check_axioms besselK_pos
#qsym_check_axioms besselK_hasDerivAt
#qsym_check_axioms besselK_tendsto

end QSym.Special
