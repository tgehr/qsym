import QSym.SpecialIntegrals

/-! Integrating a Bessel density above a strictly positive cutoff.
The first weighted tail has a Bessel primitive. The mass tail is a Mellin
convolution of two gamma kernels with the (0,1) indicator. -/
noncomputable section
namespace QSym.Special
open MeasureTheory Set Filter Topology Real

private theorem besselK_decay {s : ℝ} (hs : 1 ≤ s) (ν : ℝ) :
    besselK ν s ≤ exp (-(s - 1)) * besselK ν 1 := by
  unfold besselK
  rw [← integral_const_mul]
  refine setIntegral_mono (besselK_integrable (zero_lt_one.trans_le hs) _).integrableOn
    ((besselK_integrable one_pos _).const_mul _).integrableOn fun t => ?_
  dsimp only
  rw [← mul_assoc, ← exp_add]
  refine mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) (cosh_pos _).le
  nlinarith [one_le_cosh t]

theorem pow_besselK_tendsto (k : ℕ) (ν : ℝ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun u : ℝ => u^k * besselK ν (r*u)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) r hr).mul_const
    (exp 1 * besselK ν 1)
  simp only [zero_mul, Real.rpow_natCast] at h
  refine squeeze_zero_norm' ?_ h
  filter_upwards [eventually_ge_atTop (1/r)] with u hu
  have hu' : 0 < u := (div_pos one_pos hr).trans_le hu
  have hs : 1 ≤ r*u := by rwa [mul_comm, ← div_le_iff₀ hr]
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hu'.le _) (besselK_nonneg _ _))]
  refine (mul_le_mul_of_nonneg_left (besselK_decay hs ν) (pow_nonneg hu'.le k)).trans_eq ?_
  rw [show -(r*u-1) = -r*u + 1 by ring, exp_add]
  ring

private theorem besselK_primitive (n : ℕ) {r u : ℝ} (hr : 0 < r) (hu : 0 < u) :
    HasDerivAt (fun t : ℝ => -(t^(n+2) * besselK ((n:ℝ)+2) (r*t)) / r)
      (u^(n+2) * besselK ((n:ℝ)+1) (r*u)) u := by
  have hs := mul_pos hr hu
  have k := (besselK_hasDerivAt ((n:ℝ)+2) hs.ne').comp u ((hasDerivAt_id' u).const_mul r)
  refine ((((hasDerivAt_pow (n+2) u).mul k).neg).div_const r).congr_deriv ?_
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat, Nat.add_sub_cancel,
    show n+2-1 = n+1 by omega, mul_one]
  rw [besselK_next ((n:ℝ)+2) hs, show (n:ℝ)+2-1 = (n:ℝ)+1 by ring, pow_succ u (n+1)]
  field_simp
  ring

/-- The moment with one extra power has a single boundary term. -/
theorem besselK_tail_moment (n : ℕ) {r d : ℝ} (hr : 0 < r) (hd : 0 < d) :
    IntegrableOn (fun u : ℝ => u^(n+2) * besselK ((n:ℝ)+1) (r*u)) (Ioi d) ∧
      (∫ u in Ioi d, u^(n+2) * besselK ((n:ℝ)+1) (r*u)) =
        d^(n+2) / r * besselK ((n:ℝ)+2) (r*d) := by
  have lim := (pow_besselK_tendsto (n+2) ((n:ℝ)+2) hr).neg.div_const r
  rw [neg_zero, zero_div] at lim
  have der (u : ℝ) (h : u ∈ Ici d) := besselK_primitive n hr (hd.trans_le h)
  have hi := integrableOn_Ioi_deriv_of_nonneg' (a := d) der
    (fun u hu => mul_nonneg (pow_nonneg (hd.le.trans (le_of_lt hu)) _) (besselK_nonneg _ _)) lim
  refine ⟨hi, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' der hi lim]
  ring

#qsym_check_axioms besselK_tail_moment

theorem besselK_tail_integrable (n : ℕ) {r d : ℝ} (hr : 0 < r) (hd : 0 < d) :
    IntegrableOn (fun u : ℝ => u^(n+1) * besselK ((n:ℝ)+1) (r*u)) (Ioi d) := by
  refine ((besselK_tail_moment n hr hd).1.div_const d).mono' ?_ ?_
  · exact ((measurable_id.pow_const _).mul ((besselK_measurable _).comp (measurable_const.mul measurable_id))).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu' : d < u := hu
  have hx := mul_nonneg (pow_nonneg (hd.trans hu').le (n+1)) (besselK_nonneg ((n:ℝ)+1) (r*u))
  rw [Real.norm_of_nonneg hx, le_div_iff₀ hd, pow_succ u (n+1), mul_right_comm (u^(n+1)) u]
  exact mul_le_mul_of_nonneg_left hu'.le hx

/-- Multiplicative convolution with Haar element dx/x on the positive reals. -/
def mellinPair (f g : ℝ → ℝ) (z : ℝ) : ℝ :=
  ∫ x in Ioi (0:ℝ), f x * g (z/x) * x⁻¹

def gammaKernel (a x : ℝ) : ℝ := x ^ a * exp (-x)

def betaStep (x : ℝ) : ℝ := if 0 < x ∧ x < 1 then 1 else 0

/-- Meijer G with upper parameter 1 and lower parameters 0, a, b,
all three lower parameters on the numerator side.  The beta kernel has
Mellin transform 1/s and the gamma factors have shifts a and b. -/
def meijerGTail (a b z : ℝ) :=
  mellinPair (mellinPair (gammaKernel a) (gammaKernel b)) betaStep z

theorem mellinPair_step (f : ℝ → ℝ) {z : ℝ} (hz : 0 < z) :
    mellinPair f betaStep z = ∫ x in Ioi z, f x * x⁻¹ := by
  have inter : Ioi (0:ℝ) ∩ Ioi z = Ioi z := inter_eq_right.mpr (Ioi_subset_Ioi hz.le)
  unfold mellinPair
  conv_rhs => rw [← inter, ← setIntegral_indicator measurableSet_Ioi]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have h : 0 < x := hx
  simp [betaStep, div_pos hz h, div_lt_one h, indicator]

private theorem pair_gamma (n : ℕ) {x : ℝ} (hx : 0 < x) :
    mellinPair (gammaKernel ((n:ℝ)+3/2)) (gammaKernel (1/2)) x =
      2 * (√x)^(n+2) * besselK ((n:ℝ)+1) (2 * √x) := by
  have h := (besselK_scale one_pos hx (one_ne_zero : (1:ℕ) ≠ 0) (((n+1 : ℕ)):ℝ)).2
  simp only [pow_one, one_mul, div_one, Nat.cast_one, Real.rpow_natCast] at h
  have e : mellinPair (gammaKernel ((n:ℝ)+3/2)) (gammaKernel (1/2)) x =
      √x * ∫ t in Ioi (0:ℝ), t^(n+1) * t⁻¹ * exp (-(t + x/t)) := by
    rw [mellinPair, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht' : 0 < t := ht
    rw [gammaKernel, gammaKernel, show (n:ℝ) + 3/2 = ((n+1:ℕ):ℝ) + 1/2 by push_cast; ring,
      rpow_add ht', Real.rpow_natCast, ← sqrt_eq_rpow, ← sqrt_eq_rpow,
      Real.sqrt_div hx.le, neg_add, exp_add]
    have hs := Real.sqrt_pos.mpr ht'
    field_simp; ring
  rw [e, h, Nat.cast_add, Nat.cast_one, pow_succ (√x) (n+1)]
  ring

/-- The Mellin tail at a squared argument is the unnormalized Bessel
integral. This identity uses only a change of variables on a positive ray. -/
private theorem meijerGTail_square (n : ℕ) {r d : ℝ} (hr : 0 < r) (hd : 0 < d) :
    meijerGTail ((n:ℝ)+3/2) (1/2) ((r*d/2)^2) =
      (r^(n+2) / 2^n) * ∫ u in Ioi d, u^(n+1) * besselK ((n:ℝ)+1) (r*u) := by
  let f := fun u : ℝ => (r*u/2)^2
  have mono : StrictMonoOn f (Ici d) := by
    intro u hu v _ huv
    have h : 0 < u := hd.trans_le hu
    exact pow_lt_pow_left₀ (by gcongr) (by positivity) (by norm_num)
  have inj : InjOn f (Ioi d) := (mono.mono Ioi_subset_Ici_self).injOn
  have img : f '' Ioi d = Ioi ((r*d/2)^2) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨u,hu,rfl⟩
      exact mono (left_mem_Ici) (Ioi_subset_Ici_self hu) hu
    · intro x hx
      have h : (r*d/2)^2 < x := hx
      have hx' : 0 < x := (sq_nonneg _).trans_lt h
      refine ⟨2 * √x / r, ?_, ?_⟩
      · have e : r*d/2 < √x := (Real.lt_sqrt (by positivity)).mpr h
        rw [mem_Ioi, lt_div_iff₀ hr]
        linarith
      · unfold f
        rw [mul_div_cancel₀ _ hr.ne', mul_div_cancel_left₀ _ two_ne_zero, Real.sq_sqrt hx'.le]
  have der (u : ℝ) : HasDerivAt f (r^2*u/2) u := by
    refine ((((hasDerivAt_id' u).const_mul r).div_const 2).pow 2).congr_deriv ?_
    norm_num; ring
  rw [meijerGTail, mellinPair_step _ (by positivity), ← img,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi (fun t _ => (der t).hasDerivWithinAt) inj,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have h : 0 < u := hd.trans hu
  dsimp only [f]
  rw [abs_of_pos (by positivity), smul_eq_mul, pair_gamma n (by positivity),
    Real.sqrt_sq (by positivity), mul_div_cancel₀ _ two_ne_zero,
    div_pow, mul_pow, pow_add (2:ℝ) n 2, pow_succ u (n+1)]
  field_simp
  ring

/-- Integral of a polynomial times the Bessel function of the matching order. -/
theorem besselK_tail (n : ℕ) {r d : ℝ} (hr : 0 < r) (hd : 0 < d) :
    IntegrableOn (fun u : ℝ => u^(n+1) * besselK ((n:ℝ)+1) (r*u)) (Ioi d) ∧
      (∫ u in Ioi d, u^(n+1) * besselK ((n:ℝ)+1) (r*u)) =
        (2:ℝ)^n / r^(n+2) * meijerGTail ((n:ℝ)+3/2) (1/2) ((r*d/2)^2) := by
  refine ⟨besselK_tail_integrable n hr hd, ?_⟩
  rw [meijerGTail_square n hr hd, ← mul_assoc, div_mul_div_cancel₀ (by positivity), div_self (by positivity), one_mul]

#qsym_check_axioms besselK_tail
end QSym.Special
