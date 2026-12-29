import QSym.ExponentialVariance
import QSym.GaussianThird
import QSym.RawObservation

/-! Means for linearly scaled exponential variances. All the first
moments are recovered from one centered tail integral. Both open and
closed observations keep the support of the original marked rows. -/
noncomputable section
namespace QSym.Distribution.Gaussian.ExponentialVariance
open MeasureTheory Real Set Filter Topology

def excess (r d : ℝ) := (d + r⁻¹) * exp (-r*d) / 2
def centered (a v m x : ℝ) := marginal a v m x * (x-m)

private theorem positiveRay {r d : ℝ} (hr : 0 < r) (hd : 0 ≤ d) :
    IntegrableOn (fun u => r/2 * exp (-r*u) * u) (Ioi d) ∧
    (∫ u in Ioi d, r/2 * exp (-r*u) * u) = excess r d := by
  have lim : Tendsto (fun u => -excess r u) atTop (𝓝 0) := by
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1:ℝ) r hr
    simp only [rpow_one] at h
    have hz := tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hr))
    simpa only [Function.comp_def, id, add_mul, excess, zero_add, mul_zero, div_eq_mul_inv,
      zero_mul, neg_zero] using ((h.add (hz.const_mul r⁻¹)).div_const 2).neg
  have der (u : ℝ) (_ : u ∈ Ici d) : HasDerivAt (fun x => -excess r x)
      (r/2 * exp (-r*u) * u) u := by
    refine (((((hasDerivAt_id' u).add_const r⁻¹).mul
      ((hasDerivAt_id' u).const_mul (-r)).exp).div_const 2).neg).congr_deriv ?_
    field_simp
    ring
  have hi := integrableOn_Ioi_deriv_of_nonneg' (a := d) der
    (fun u hu => mul_nonneg (by positivity) (hd.trans (le_of_lt hu))) lim
  exact ⟨hi, by rw [integral_Ioi_of_hasDerivAt_of_tendsto' der hi lim]; ring⟩

private theorem ray (m : ℝ) {a v d ε : ℝ} (ha : 0 < a) (hv : 0 < v)
    (hd : 0 ≤ d) (he : |ε| = 1) {s : Set ℝ} (hs : (fun u => m+ε*u) '' Ioi d = s) :
    IntegrableOn (centered a v m) s ∧
      (∫ x in s, centered a v m x) = ε * excess (rate a v) d := by
  have der (u : ℝ) : HasDerivAt (fun t => m+ε*t) ε u := by
    simpa using (((hasDerivAt_id' u).const_mul ε).const_add m)
  have nz : ε ≠ 0 := abs_pos.mp (he.symm ▸ one_pos)
  have inj : InjOn (fun u => m+ε*u) (Ioi d) :=
    fun _ _ _ _ h => mul_left_cancel₀ nz (add_left_cancel h)
  rw [← hs, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun u _ => (der u).hasDerivWithinAt) inj,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun u _ => (der u).hasDerivWithinAt) inj]
  simp only [he, one_smul]
  let r := rate a v
  have hr : 0 < r := by unfold r rate; positivity
  have h : EqOn (fun u => centered a v m (m+ε*u)) (fun u => ε * (r/2 * exp (-r*u) * u)) (Ioi d) := by
    intro u hu
    have hut : 0 < u := hd.trans_lt hu
    dsimp only [centered, marginal, r]
    rw [add_sub_cancel_left, abs_mul, he, one_mul, abs_of_pos hut, neg_mul]
    ring
  obtain ⟨hi, heq⟩ := positiveRay hr hd
  exact ⟨IntegrableOn.congr_fun (hi.const_mul ε) h.symm measurableSet_Ioi,
    by rw [setIntegral_congr_fun measurableSet_Ioi h, integral_const_mul, heq]⟩

private theorem above (m b : ℝ) {a v : ℝ} (ha : 0 < a) (hv : 0 < v) (hb : m ≤ b) :
    IntegrableOn (centered a v m) (Ioi b) ∧
      (∫ x in Ioi b, centered a v m x) = excess (rate a v) (b-m) := by
  rw [← one_mul (excess _ _)]
  refine ray m ha hv (sub_nonneg.mpr hb) (by norm_num) ?_
  ext x
  simp only [mem_image, mem_Ioi, one_mul]
  constructor
  · rintro ⟨t, ht, rfl⟩; linarith
  · exact fun h => ⟨x-m, by linarith, by ring⟩

private theorem below (m b : ℝ) {a v : ℝ} (ha : 0 < a) (hv : 0 < v) (hb : b ≤ m) :
    IntegrableOn (centered a v m) (Iic b) ∧
      (∫ x in Iic b, centered a v m x) = -excess (rate a v) (m-b) := by
  rw [integrableOn_Iic_iff_integrableOn_Iio, integral_Iic_eq_integral_Iio, ← neg_one_mul]
  refine ray m ha hv (sub_nonneg.mpr hb) (by norm_num) ?_
  ext x
  simp only [mem_image, mem_Ioi, mem_Iio, neg_one_mul]
  constructor
  · rintro ⟨t, ht, rfl⟩; linarith
  · exact fun h => ⟨m-x, by linarith, by ring⟩

private theorem whole (m : ℝ) {a v : ℝ} (ha : 0 < a) (hv : 0 < v) :
    Integrable (centered a v m) ∧ (∫ x, centered a v m x) = 0 := by
  obtain ⟨i,hi⟩ := below m m ha hv le_rfl
  obtain ⟨j,hj⟩ := above m m ha hv le_rfl
  have h : Integrable (centered a v m) := by simpa using i.union j
  refine ⟨h, ?_⟩
  rw [← integral_add_compl measurableSet_Iic h, compl_Iic, hi, hj, neg_add_cancel]

private theorem sides (m b : ℝ) {a v : ℝ} (ha : 0 < a) (hv : 0 < v) :
    (∫ x in Iic b, centered a v m x) = -excess (rate a v) |b-m| ∧
    (∫ x in Ioi b, centered a v m x) = excess (rate a v) |b-m| := by
  have h := integral_add_compl (s := Iic b) measurableSet_Iic (whole m ha hv).1
  rw [compl_Iic, (whole m ha hv).2] at h
  rcases le_total m b with hb|hb
  · rw [abs_of_nonneg (sub_nonneg.mpr hb), (above m b ha hv hb).2]
    rw [(above m b ha hv hb).2] at h
    exact ⟨by linarith, rfl⟩
  rw [abs_of_nonpos (sub_nonpos.mpr hb), neg_sub, (below m b ha hv hb).2]
  rw [(below m b ha hv hb).2] at h
  exact ⟨rfl, by linarith⟩

/-- Pair the original support and evidence with its signed first
moment relative to the location. -/
structure Moments (m : ℝ) where
  cut : Cut m
  shift : ℝ → ℝ
  balance : ∀ {a v : ℝ}, 0 < a → 0 < v →
    (∫ x in cut.support, centered a v m x) = shift (rate a v)

namespace Moments

def full (m : ℝ) : Moments m :=
  ⟨ExponentialVariance.full m, fun _ => 0, fun ha hv => by
    simpa [ExponentialVariance.full] using (whole m ha hv).2⟩

def right (m b : ℝ) : Moments m :=
  ⟨ExponentialVariance.right m b, fun r => excess r |b-m|, fun ha hv => (sides m b ha hv).2⟩

def rightEq (m b : ℝ) : Moments m :=
  ⟨ExponentialVariance.rightEq m b, fun r => excess r |b-m|, fun ha hv => by
    simpa [ExponentialVariance.rightEq, integral_Ici_eq_integral_Ioi] using (sides m b ha hv).2⟩

def leftEq (m b : ℝ) : Moments m :=
  ⟨ExponentialVariance.leftEq m b, fun r => -excess r |b-m|, fun ha hv => (sides m b ha hv).1⟩

def left (m b : ℝ) : Moments m :=
  ⟨ExponentialVariance.left m b, fun r => -excess r |b-m|, fun ha hv => by
    simpa [ExponentialVariance.left, integral_Iic_eq_integral_Iio] using (sides m b ha hv).1⟩

variable {m a v : ℝ}

def raw (q : Moments m) (a v : ℝ) :=
  m * q.cut.evidence (rate a v) + q.shift (rate a v)

def average (q : Moments m) (a v : ℝ) :=
  m + q.shift (rate a v) / q.cut.evidence (rate a v)

/-- A total real score is tested on the successful points. Each
Gaussian row must integrate it before the change of order. -/
private theorem score (q : Moments m) (ha : 0 < a) (hv : 0 < v)
    (g : ℝ → ℝ) (hg : Measurable g)
    (rows : ∀ w : ℝ, 0 < w → Integrable (fun x => pdf m w x * g x))
    (hi : Integrable (fun x => marginal a v m x * g x)) :
    RawIntegral (bindValue (model a v m q.cut.support) (some some)) g
      (∫ x in q.cut.support, marginal a v m x * g x) := by
  have H := exponential m ha hv
  have norm : ∀ {x : ℝ}, x ≠ m →
      (∫ t in Ioi (0:ℝ), ‖prior a t * pdf m (v*t) x‖) = ‖marginal a v m x‖ := by
    intro x hx
    have hn (t : ℝ) : 0 ≤ prior a t * pdf m (v*t) x := by unfold prior pdf; positivity
    have hm : 0 ≤ marginal a v m x := by unfold marginal rate; positivity
    simp only [norm_of_nonneg (hn _), norm_of_nonneg hm, H.columns hx]
  have hs := q.cut.measurable
  have ht : Integrable (fun x => marginal a v m x * q.cut.support.indicator g x) := by
    simp_rw [← indicator_mul_right]
    exact hi.indicator hs
  obtain ⟨iw, _, he⟩ := H.swap (H.scored norm (hg.indicator hs) ht)
  have ieq : (∫ x, marginal a v m x * q.cut.support.indicator g x) =
      ∫ x in q.cut.support, marginal a v m x * g x := by
    simp_rw [← indicator_mul_right]
    exact integral_indicator hs
  rw [RawIntegral, MixtureObservation.bind_test, ← ieq, ← he]
  refine observed _ _ _ _ (fun y => integrate y (fun x => some (g x))) g
    (fun _ => rfl) (bad := 0) rfl ?_ iw
  intro t ht'
  simp_rw [← indicator_mul_right]
  exact (rows _ (mul_pos hv ht')).indicator hs

theorem rawMoment (q : Moments m) (ha : 0 < a) (hv : 0 < v) :
    RawIntegral (bindValue (model a v m q.cut.support) (some some)) (fun x => x) (q.raw a v) := by
  have h := (total m ha hv).1.mul_const m
  have k := (whole m ha hv).1
  have eq : (fun x => marginal a v m x * x) = fun x => marginal a v m x * m + centered a v m x := by
    funext x; unfold centered; ring
  have hi : Integrable (fun x => marginal a v m x * x) := eq.symm ▸ h.add k
  have t := q.score ha hv id measurable_id (fun _ => Order.integrable_first m) hi
  simp only [id] at t
  rw [eq, integral_add h.integrableOn k.integrableOn, integral_mul_const, q.cut.balance ha hv,
    q.balance ha hv, mul_comm _ m] at t
  exact t

theorem mean (q : Moments m) (ha : 0 < a) (hv : 0 < v) :
    ConditionalMean (bindValue (model a v m q.cut.support) (some some)) (fun x => x) (q.average a v) := by
  have hz : 0 < q.cut.evidence (rate a v) := q.cut.pos (by unfold rate; positivity)
  refine ⟨_, hz, ?_, ?_⟩
  · have h := q.score ha hv (fun _ => 1) measurable_const
      (fun _ hw => by simpa using integrable m hw) (by simpa using (total m ha hv).1)
    simp only [mul_one, q.cut.balance ha hv] at h
    exact h
  · have he : q.cut.evidence (rate a v) * q.average a v = q.raw a v := by
      unfold raw average
      field_simp
    rw [he]
    exact q.rawMoment ha hv
end Moments

theorem rawLaw {a v m : ℝ} (ha : 0 < a) (hv : 0 < v) (c : Cut m)
    {d : Option (D (D ℝ))} (h : NullRows.Agree NullRows.markers d (model a v m c.support)) :
    MarkedBoundedEq d (withFailure (Convolution.law (c.support.indicator (marginal a v m))) 0) :=
  fun f hf hb => (h.total f).trans ((exponential m ha hv).law c.measurable f hf hb)

#qsym_check_axioms rawLaw
#qsym_check_axioms Moments.rawMoment
#qsym_check_axioms Moments.mean
end QSym.Distribution.Gaussian.ExponentialVariance
