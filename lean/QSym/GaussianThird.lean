import QSym.GaussianOrder

/-! Moments of Gaussian extrema. Reflection about the common mean turns the
central moment of the third order statistic into a two-draw calculation. -/
noncomputable section
namespace QSym.Distribution.Gaussian.Order
open MeasureTheory Set Partition

theorem integrable_first (m : ℝ) {v : ℝ} (hv : 0 < v) :
    Integrable (fun x => pdf m v x * x) := by
  have hi := ((integrable_mul_exp_neg_mul_sq (show 0 < (2*v)⁻¹ by positivity)).const_mul
    (√(2 * Real.pi * v))⁻¹).comp_sub_right m
  exact (hi.add ((integrable m hv).mul_const m)).congr
    (Filter.Eventually.of_forall fun x => by simp [pdf]; ring)

theorem chance_measurable (top : Bool) (m : ℝ) {v : ℝ} (hv : 0 < v) :
    Measurable (chance top m v) := by
  have h : Continuous (cdf m v) := continuous_iff_continuousAt.mpr fun x =>
    ((hasDerivAt_primitive m hv x).const_add (1/2 : ℝ)).continuousAt
  cases top
  · exact (continuous_const.sub h).measurable
  · exact h.measurable

theorem chance_mem (top : Bool) (m : ℝ) {v : ℝ} (hv : 0 < v) (x : ℝ) :
    chance top m v x ∈ Icc (0:ℝ) 1 := by
  have hp : ∀ y, 0 ≤ pdf m v y := by intro y; unfold pdf; positivity
  have hl : 0 ≤ cdf m v x := by rw [← lower m hv x]; exact integral_nonneg hp
  have hu : 0 ≤ 1 - cdf m v x := by rw [← Partition.upper m hv x]; exact integral_nonneg hp
  cases top
  · exact ⟨hu, sub_le_self _ hl⟩
  · exact ⟨hl, sub_nonneg.mp hu⟩

theorem chance_score (top : Bool) (m : ℝ) {v : ℝ} (hv : 0 < v) (n : ℕ)
    {f : ℝ → ℝ} (hf : Integrable (fun x => pdf m v x * f x)) :
    Integrable (fun x => pdf m v x * chance top m v x ^ n * f x) := by
  have hm := chance_measurable top m hv
  have hb : ∀ x, ‖chance top m v x ^ n‖ ≤ 1 := by
    intro x
    obtain ⟨h₀,h₁⟩ := chance_mem top m hv x
    rw [Real.norm_of_nonneg (pow_nonneg h₀ _)]
    exact pow_le_one₀ h₀ h₁
  have hp : Measurable (fun x => chance top m v x ^ n) := by fun_prop
  exact (hf.bdd_mul hp.aestronglyMeasurable ⟨1, hb⟩).congr
    (Filter.Eventually.of_forall fun x => by dsimp; ring)

private theorem chance_reflect (top : Bool) (m : ℝ) {v : ℝ} (hv : 0 < v) (x : ℝ) :
    chance top m v (2*m-x) = 1 - chance top m v x := by
  have e : cdf m v (2*m-x) = 1 - cdf m v x := by
    rw [← lower m hv, ← Partition.upper m hv, integral_Iic_eq_integral_Iio,
      ← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
      ← integral_sub_left_eq_self _ volume (2*m)]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun y => ?_
    have h : 2*m-y ∈ Iio (2*m-x) ↔ y ∈ Ioi x := by
      simp only [mem_Iio, mem_Ioi]
      constructor <;> intro <;> linarith
    simp only [indicator_apply, h]
    unfold pdf
    rw [show 2*m-y-m = -(y-m) by ring, neg_sq]
  cases top <;> simp [chance,e]

private theorem iid_pair (top : Bool) (m : ℝ) {v : ℝ} (hv : 0 < v)
    (f : ℝ → ℝ) (hi : Integrable (fun x => pdf m v x * f x)) :
    Selector.draws (pdf m v) (pdf m v) (rank top) f =
      some (∫ x, ((1:ℝ)+1) * pdf m v x * chance top m v x ^ 1 * f x) := by
  have hc := (chance_score top m hv 1 hi).const_mul ((1:ℝ)+1)
  simp only [pow_one, mul_assoc] at hc ⊢
  rw [← Convolution.partial_of_integrable hc]
  have add (x : ℝ) : ((1:ℝ)+1) * (pdf m v x * (chance top m v x * f x)) =
      (pdf m v x * chance top m v x + pdf m v x * chance top m v x) * f x := by ring
  simp_rw [add]
  cases top
  · refine Selector.integrateScore (integrable m hv) (integrable m hv)
      {z | z.1 < z.2} (measurableSet_lt measurable_fst measurable_snd)
      (fun x y h => min_eq_left (le_of_lt h))
      (fun x y h => min_eq_right (le_of_not_gt h)) ?_ ?_ f hi hi
    · exact fun x => Partition.upper m hv x
    · intro y
      simp only [mem_setOf_eq, not_lt]
      change (∫ x in Ici y, pdf m v x) = 1 - cdf m v y
      rw [integral_Ici_eq_integral_Ioi, Partition.upper m hv y]
  · refine Selector.integrateScore (integrable m hv) (integrable m hv)
      {z | z.2 < z.1} (measurableSet_lt measurable_snd measurable_fst)
      (fun x y h => max_eq_left (le_of_lt h))
      (fun x y h => max_eq_right (le_of_not_gt h)) ?_ ?_ f hi hi
    · intro x
      change (∫ y in Iio x, pdf m v y) = cdf m v x
      rw [← integral_Iic_eq_integral_Iio, lower m hv x]
    · intro y
      simp only [mem_setOf_eq, not_lt]
      exact lower m hv y

theorem pair_mean (top : Bool) (m : ℝ) {v : ℝ} (hv : 0 < v) :
    (∫ x, ((1:ℝ)+1) * pdf m v x * chance top m v x ^ 1 * x) =
      m + (if top then 1 else -1) * Real.sqrt (v / Real.pi) := by
  have e := iid_pair top m hv (fun x => x) (integrable_first m hv)
  rw [mean_draws top m m hv hv, sub_self] at e
  rw [← Option.some.inj e]
  cases top <;> simp [gainMean, positiveMean, centered_density (add_pos hv hv),
    show (v+v)/2 = v by ring]

private theorem pair_mass (top : Bool) (m : ℝ) {v : ℝ} (hv : 0 < v) :
    (∫ x, ((1:ℝ)+1) * pdf m v x * chance top m v x ^ 1) = 1 := by
  have e := iid_pair top m hv (fun _ => 1) ((integrable m hv).mul_const 1)
  unfold Selector.draws at e
  simp only [mul_one, Convolution.partial_of_integrable (integrable m hv),
    integral m hv, Value.mul_one_right] at e
  exact (Option.some.inj e).symm

private theorem translate (top : Bool) (m : ℝ) {v : ℝ} (hv : 0 < v) (a : ℝ) (n : ℕ)
    (mass : (∫ x, a * pdf m v x * chance top m v x ^ n) = 1) :
    (∫ x, a * pdf m v x * chance top m v x ^ n * x) =
      m + a * (∫ x, pdf m v x * chance top m v x ^ n * (x-m)) := by
  have hi := (chance_score top m hv n (f := id) (integrable_first m hv)).const_mul a
  have hc := (chance_score top m hv n (f := fun _ => 1) ((integrable m hv).mul_const 1)).const_mul a
  simp only [id_eq, mul_one, ← mul_assoc] at hi hc
  rw [← integral_const_mul]
  simp_rw [← mul_assoc, mul_sub]
  rw [integral_sub hi (hc.mul_const m), integral_mul_const, mass]
  ring

/-- Subtracting the centered integrands of consecutive powers of the
one-sided probability gives an odd function when the powers are 1 and 2.
The coefficient changes from two to three. -/
theorem third (top : Bool) (m : ℝ) {v : ℝ} (hv : 0 < v)
    (mass : (∫ x, ((2:ℝ)+1) * pdf m v x * chance top m v x ^ 2) = 1) :
    (∫ x, ((2:ℝ)+1) * pdf m v x * chance top m v x ^ 2 * x) =
      m + (if top then 1 else -1) * (3/2) * Real.sqrt (v / Real.pi) := by
  let d (n : ℕ) (x : ℝ) := pdf m v x * chance top m v x ^ n * (x-m)
  have hi (n : ℕ) : Integrable (d n) := by
    refine chance_score top m hv n (f := fun x => x-m) ?_
    simp_rw [mul_sub]
    exact (integrable_first m hv).sub ((integrable m hv).mul_const m)
  have hodd (x : ℝ) : d 2 (2*m-x) - d 1 (2*m-x) = -(d 2 x - d 1 x) := by
    have h : pdf m v (2*m-x) = pdf m v x := by
      unfold pdf
      rw [show 2*m-x-m = -(x-m) by ring, neg_sq]
    simp only [d, chance_reflect top m hv, h]
    ring
  have e : (∫ x, d 2 x) = ∫ x, d 1 x := by
    apply sub_eq_zero.mp
    rw [← integral_sub (hi 2) (hi 1)]
    apply eq_zero_of_neg_eq
    simpa only [hodd, integral_neg] using
      integral_sub_left_eq_self (fun x => d 2 x - d 1 x) volume (2*m)
  have pair := pair_mean top m hv
  rw [translate top m hv _ 1 (pair_mass top m hv)] at pair
  rw [translate top m hv _ 2 mass, e]
  linarith

end QSym.Distribution.Gaussian.Order
