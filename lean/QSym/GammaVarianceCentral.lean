import QSym.GammaVarianceObserved

/-! Half-lines that retain the center or end there. Central cuts use
Gaussian half moments before integrating out the variance. More distant
cuts subtract the opposite tail, preserving the unbounded first moment. -/
noncomputable section
namespace QSym.Distribution.Gaussian.GammaVariance
open MeasureTheory Real Set
open ExponentialVariance (probe)
open scoped Classical

def centralOffset (a c v : ℝ) (n : ℕ) : ℝ :=
  c * ((n+1).factorial : ℝ) * √(v/(2*π)) / a^(n+2)

def retained (a c v m : ℝ) (n : ℕ) (s : Set ℝ) (z x : ℝ) :=
  if x ∈ s then marginal a c v m n x / z else 0

structure Kept (a c v m : ℝ) (n : ℕ) (s : Set ℝ) (z j y : ℝ) : Prop where
  positive : 0 < z
  mass : massValue (model a c v m n s) = some z
  success : massValue (bindValue (model a c v m n s) (some some)) = some z
  normalized : MarkedBoundedNormalized (model a c v m n s)
    (withFailure (Convolution.law (retained a c v m n s z)) 0)
  mean : ConditionalMean (bindValue (model a c v m n s) (some some)) (fun x => x) y
  raw : RawIntegral (bindValue (model a c v m n s) (some some)) (fun x => x) j

private theorem area (c m : ℝ) (n : ℕ) {a v : ℝ} (ha : 0 < a) (hv : 0 < v)
    {s : Set ℝ} (hs : MeasurableSet s) :
    Integrable (s.indicator (marginal a c v m n)) ∧
    massValue (model a c v m n s) = some (∫ x in s, marginal a c v m n x) := by
  obtain ⟨hi, he, hw⟩ := (mixing c m n ha hv).test hs (fun _ => 1)
    measurable_const ⟨‖(1:ℝ)‖, fun _ => le_rfl⟩
  simp only [probe, ← indicator_mul_right, mul_one, integral_indicator hs] at hi he hw
  exact ⟨hi, he.trans (congrArg some hw)⟩

private theorem kept (c m : ℝ) (n : ℕ) {a v : ℝ} (ha : 0 < a) (hv : 0 < v)
    {s : Set ℝ} (hs : MeasurableSet s) {z j y : ℝ} (hz : 0 < z)
    (hm : massValue (model a c v m n s) = some z)
    (hr : RawIntegral (bindValue (model a c v m n s) (some some)) (fun x => x) j)
    (hy : z*y = j) : Kept a c v m n s z j y := by
  obtain ⟨hi, he⟩ := area c m n ha hv hs
  have hsucc : massValue (bindValue (model a c v m n s) (some some)) = some z := by
    rw [massValue, MixtureObservation.bind_test, ← hm, he]
    have h := score c m n ha hv hs (g := fun _ => 1) measurable_const
      (fun _ hw => by simpa using integrable m hw) (by simpa using hi)
    simp only [mul_one, integral_indicator hs] at h
    exact h
  refine ⟨hz, hm, hsucc, (mixing c m n ha hv).normalized hs hz hm ?_,
    ⟨z, hz, hsucc, hy.symm ▸ hr⟩, hr⟩
  intro x
  simp only [retained, div_eq_mul_inv, mul_comm]

private theorem halfRight (m : ℝ) {w : ℝ} (hw : 0 < w) :
    (∫ x in Ioi m, pdf m w x) = 1/2 ∧
    (∫ x in Ioi m, pdf m w x * x) = m/2 + √(w/(2*π)) := by
  have h : (∫ x in Ioi m, pdf m w x) = 1/2 := by
    rw [Partition.upper m hw]
    norm_num [Partition.cdf, primitive, Functions.erfR]
  have q : (∫ x in Ioi m, pdf m w x * (x-m)) = √(w/(2*π)) := by
    rw [← integral_indicator measurableSet_Ioi,
      ← integral_add_left_eq_self _ m]
    have e : (fun x => (Ioi m).indicator (fun t => pdf m w t * (t-m)) (m+x)) =
        fun x => pdf 0 w x * max x 0 := by
      funext x
      by_cases hx : 0 < x
      · simp [indicator, hx, pdf, max_eq_left hx.le]
      · simp [indicator, hx, max_eq_right (not_lt.mp hx)]
    rw [e, Order.positive_mean 0 hw]
    simp [Order.positiveMean, pdf]
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, inv_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
    field_simp; ring
  refine ⟨h, ?_⟩
  simp_rw [mul_sub] at q
  rw [integral_sub (Order.integrable_first m hw).integrableOn
    ((integrable m hw).mul_const m).integrableOn, integral_mul_const, h] at q
  linarith

private theorem halfLeft (m : ℝ) {w : ℝ} (hw : 0 < w) :
    (∫ x in Iic m, pdf m w x) = 1/2 ∧
    (∫ x in Iic m, pdf m w x * x) = m/2 + -1 * √(w/(2*π)) := by
  obtain ⟨h, k⟩ := halfRight m hw
  have h0 := integral_add_compl (s := Iic m) measurableSet_Iic (integrable m hw)
  have h1 := integral_add_compl (s := Iic m) measurableSet_Iic (Order.integrable_first m hw)
  have hx := shift_mean m hw 0
  simp only [add_zero] at hx
  rw [Convolution.partial_of_integrable (Order.integrable_first m hw)] at hx
  rw [compl_Iic, h, integral m hw] at h0
  rw [compl_Iic, k, Option.some.inj hx] at h1
  constructor <;> linarith

private theorem halfOffset (c : ℝ) (n : ℕ) {a v : ℝ} (ha : 0 < a) (hv : 0 < v) :
    IntegrableOn (fun t => prior a c n t * √(v*t/(2*π))) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), prior a c n t * √(v*t/(2*π))) = centralOffset a c v n := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (by positivity : 0 < ((n+1:ℕ):ℝ)+1) ha
  rw [one_div, inv_rpow ha.le, mul_comm, ← div_eq_mul_inv, add_sub_cancel_right,
    Gamma_nat_eq_factorial, ← Nat.cast_succ, Real.rpow_natCast] at h
  have hi := integrableOn_rpow_mul_exp_neg_mul_rpow
    (by have := Nat.cast_nonneg (α := ℝ) (n+1); linarith : -1 < ((n+1:ℕ):ℝ)) (le_refl (1:ℝ)) ha
  simp only [rpow_one, neg_mul] at hi
  let k := c * √(v/(2*π))
  have e : EqOn (fun t : ℝ => prior a c n t * √(v*t/(2*π)))
      (fun t => k * (t^((n+1:ℕ):ℝ) * exp (-(a*t)))) (Ioi 0) := by
    intro t ht
    have ht' : 0 < t := ht
    simp only [prior, k, rpow_natCast, neg_mul, pow_succ]
    rw [show v*t/(2*π) = v/(2*π)*t by ring, sqrt_mul (by positivity)]
    rw [show c*t^n*√t*exp (-(a*t))*(√(v/(2*π))*√t) =
        c*t^n*exp (-(a*t))*√(v/(2*π))*(√t*√t) by ring, mul_self_sqrt ht'.le]
    ring
  refine ⟨IntegrableOn.congr_fun (hi.const_mul k) e.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul, h]
  unfold centralOffset k
  rw [show (n+1).succ = n+2 by rfl]
  ring

private theorem central (m ε : ℝ) (n : ℕ) {a c v : ℝ} (ha : 0 < a) (hc : 0 < c) (hv : 0 < v)
    {s : Set ℝ} (hs : MeasurableSet s)
    (rows : ∀ w, 0 < w → (∫ x in s, pdf m w x) = 1/2 ∧
      (∫ x in s, pdf m w x * x) = m/2 + ε * √(w/(2*π))) :
    Kept a c v m n s (mass a c n / 2) (mass a c n / 2 * m + ε * centralOffset a c v n)
      (m + ε * centralOffset a c v n / (mass a c n / 2)) := by
  have hz := half_pos (mass_pos n ha hc)
  refine kept c m n ha hv hs hz ?_ ?_ ?_
  · have e := ((mixing c m n ha hv).test hs (fun _ => 1) measurable_const
      ⟨‖(1:ℝ)‖, fun _ => le_rfl⟩).2.1
    simp only [probe, ← indicator_mul_right, mul_one, integral_indicator hs] at e
    refine e.trans (congrArg some ?_)
    rw [← prior_mass _ _ ha, ← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [(rows _ (mul_pos hv ht)).1]
    ring
  · obtain ⟨hi, ht⟩ := halfOffset c n ha hv
    have eq : EqOn (fun t => prior a c n t * ∫ x, pdf m (v*t) x * s.indicator (fun x => x) x)
        (fun t => prior a c n t * (m/2) + ε * (prior a c n t * √(v*t/(2*π)))) (Ioi 0) := by
      intro t ht'
      dsimp only
      simp_rw [← indicator_mul_right, integral_indicator hs, (rows _ (mul_pos hv ht')).2]
      ring
    have ik := (integrable_prior c n ha).mul_const (m/2)
    have il := hi.const_mul ε
    have iw := IntegrableOn.congr_fun (ik.add il) eq.symm measurableSet_Ioi
    rw [RawIntegral, MixtureObservation.bind_test]
    refine (ExponentialVariance.observed _ _ _ _ (fun y => integrate y some) _
      (fun _ => rfl) (bad := 0) rfl ?_ iw).trans (congrArg some ?_)
    · intro t h
      simp_rw [← indicator_mul_right]
      exact (Order.integrable_first m (mul_pos hv h)).indicator hs
    · rw [setIntegral_congr_fun measurableSet_Ioi eq, integral_add ik il, integral_mul_const,
        integral_const_mul, ht, prior_mass _ _ ha]
      ring
  · rw [mul_add, mul_div_cancel₀ _ hz.ne']

theorem centralLeft (m b : ℝ) (n : ℕ) {a c v : ℝ} (ha : 0 < a) (hc : 0 < c) (hv : 0 < v)
    (h : b = m) : Kept a c v m n (Iio b)
    (mass a c n / 2) (mass a c n / 2 * m + -1 * centralOffset a c v n)
    (m + -1 * centralOffset a c v n / (mass a c n / 2)) := by
  subst b
  apply central m (-1) n ha hc hv measurableSet_Iio
  intro w hw
  rw [← integral_Iic_eq_integral_Iio, ← integral_Iic_eq_integral_Iio]
  exact halfLeft m hw

theorem centralLeftEq (m b : ℝ) (n : ℕ) {a c v : ℝ} (ha : 0 < a) (hc : 0 < c) (hv : 0 < v)
    (h : b = m) : Kept a c v m n (Iic b)
    (mass a c n / 2) (mass a c n / 2 * m + -1 * centralOffset a c v n)
    (m + -1 * centralOffset a c v n / (mass a c n / 2)) := by
  subst b
  exact central m (-1) n ha hc hv measurableSet_Iic (fun _ => halfLeft m)

theorem centralRight (m b : ℝ) (n : ℕ) {a c v : ℝ} (ha : 0 < a) (hc : 0 < c) (hv : 0 < v)
    (h : b = m) : Kept a c v m n (Ioi b)
    (mass a c n / 2) (mass a c n / 2 * m + 1 * centralOffset a c v n)
    (m + 1 * centralOffset a c v n / (mass a c n / 2)) := by
  subst b
  apply central m 1 n ha hc hv measurableSet_Ioi
  intro w hw
  rw [one_mul]
  exact halfRight m hw

theorem centralRightEq (m b : ℝ) (n : ℕ) {a c v : ℝ} (ha : 0 < a) (hc : 0 < c) (hv : 0 < v)
    (h : b = m) : Kept a c v m n (Ici b)
    (mass a c n / 2) (mass a c n / 2 * m + 1 * centralOffset a c v n)
    (m + 1 * centralOffset a c v n / (mass a c n / 2)) := by
  subst b
  apply central m 1 n ha hc hv measurableSet_Ici
  intro w hw
  rw [one_mul, integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi]
  exact halfRight m hw

#qsym_check_axioms centralLeft
#qsym_check_axioms centralLeftEq
#qsym_check_axioms centralRight
#qsym_check_axioms centralRightEq

/-- Away from the center each tail carries an absolutely integrable
first moment. Between the tails the score is bounded. -/
theorem firstIntegrable (c m : ℝ) (n : ℕ) {a v : ℝ} (ha : 0 < a) (hv : 0 < v) :
    Integrable (fun x => marginal a c v m n x * x) := by
  let f := (Icc (m-1) (m+1)).indicator (fun x => x)
  have h : ∃ C, ∀ x, ‖f x‖ ≤ C := by
    refine ⟨|m|+1, fun x => ?_⟩
    by_cases hx : x ∈ Icc (m-1) (m+1)
    · rw [show f x = x from indicator_of_mem hx _, Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [hx.1, neg_le_abs m], by linarith [hx.2, le_abs_self m]⟩
    · simp [f, hx]; positivity
  have center := ((mixing c m n ha hv).pairing f (measurable_id.indicator measurableSet_Icc) h).2.1
  have left := (tailLeft c m (m-1) n ha hv (by linarith)).1
  have right := (tailRight c m (m+1) n ha hv (by linarith)).1
  refine ((left.add center).add right).congr (Filter.Eventually.of_forall fun x => ?_)
  by_cases l : x < m-1
  · have u : ¬ m+1 < x := by linarith
    simp [f, indicator, l, u, show ¬ m ≤ x + 1 by linarith]
  by_cases u : m+1 < x
  · simp [f, indicator, l, u, not_le.mpr u]
  simp [f, indicator, l, u, show m ≤ x + 1 by linarith, le_of_not_gt u]

private theorem firstOn (c m : ℝ) (n : ℕ) {a v : ℝ} (ha : 0 < a) (hv : 0 < v)
    {s : Set ℝ} (hs : MeasurableSet s) :
    RawIntegral (bindValue (model a c v m n s) (some some)) (fun x => x)
      (∫ x in s, marginal a c v m n x * x) := by
  have E : (fun x => s.indicator (marginal a c v m n) x * x) =
      s.indicator (fun x => marginal a c v m n x * x) := by
    funext x
    by_cases hx : x ∈ s <;> simp [hx]
  rw [RawIntegral, MixtureObservation.bind_test]
  have h := moment c m n ha hv hs (by rw [E]; exact (firstIntegrable c m n ha hv).indicator hs)
  rw [E, integral_indicator hs] at h
  exact h

private theorem balance (m : ℝ) (n : ℕ) {a c v : ℝ} (ha : 0 < a) (hc : 0 < c) (hv : 0 < v)
    {s : Set ℝ} (hs : MeasurableSet s) {z j : ℝ}
    (hm : massValue (model a c v m n s) = some z)
    (ht : Integrable (fun x => s.indicator (marginal a c v m n) x * x) ∧
      (∫ x, s.indicator (marginal a c v m n) x * x) = j)
    {u : Set ℝ} (hu : MeasurableSet u) (hu' : u ⊆ sᶜ)
    (he : massValue (model a c v m n u) = some (mass a c n / 2)) :
    Kept a c v m n sᶜ (mass a c n - z) (mass a c n * m - j)
      ((mass a c n * m - j) / (mass a c n - z)) := by
  obtain ⟨hi, hall⟩ := area c m n ha hv MeasurableSet.univ
  simp only [indicator_univ, setIntegral_univ] at hi hall
  have ht0 := Option.some.inj (hall.symm.trans (total c m n ha hv))
  have hs0 := Option.some.inj ((area c m n ha hv hs).2.symm.trans hm)
  have left := integral_add_compl hs hi
  rw [ht0,hs0] at left
  have complement : (∫ x in sᶜ, marginal a c v m n x) = mass a c n - z := by linarith
  have hz : 0 < mass a c n - z := by
    have hu0 := Option.some.inj ((area c m n ha hv hu).2.symm.trans he)
    have hpos := half_pos (mass_pos n ha hc)
    rw [← hu0, ← integral_indicator hu] at hpos
    rw [← complement, ← integral_indicator hs.compl]
    refine hpos.trans_le (integral_mono (area c m n ha hv hu).1 (area c m n ha hv hs.compl).1 ?_)
    intro x
    by_cases hx : x ∈ u
    · simp [hx,hu' hx]
    rw [indicator_of_not_mem hx]
    by_cases hx' : x ∈ sᶜ
    · rw [indicator_of_mem hx', marginal_eq c m n ha hv]
      exact mul_nonneg (mul_nonneg (prefactor_pos n ha hc hv).le (by positivity))
        (Special.besselK_nonneg _ _)
    rw [indicator_of_not_mem hx']
  refine kept c m n ha hv hs.compl hz ((area c m n ha hv hs.compl).2.trans
    (congrArg some complement)) ?_ (mul_div_cancel₀ _ hz.ne')
  have full := firstOn c m n ha hv MeasurableSet.univ
  rw [setIntegral_univ, RawIntegral] at full
  have w := rawMoment m n ha hc hv
  rw [RawIntegral] at w
  have hs1 : (∫ x in s, marginal a c v m n x * x) = j := by
    rw [← ht.2, ← integral_indicator hs]
    congr with x : 1
    by_cases hx : x ∈ s <;> simp [hx]
  have right := integral_add_compl hs (firstIntegrable c m n ha hv)
  rw [hs1,Option.some.inj (full.symm.trans w)] at right
  rw [← show (∫ x in sᶜ, marginal a c v m n x * x) = mass a c n*m-j by linarith]
  exact firstOn c m n ha hv hs.compl

theorem nearLeft (m b : ℝ) (n : ℕ) {a c v : ℝ} (ha : 0 < a) (hc : 0 < c) (hv : 0 < v)
    (h : m < b) : Kept a c v m n (Iio b)
    (mass a c n - tailEvidence a c v (b-m) n)
    (mass a c n * m - tailMoment a c v m (b-m) 1 n)
    ((mass a c n * m - tailMoment a c v m (b-m) 1 n) / (mass a c n - tailEvidence a c v (b-m) n)) := by
  have e : Iio m ⊆ (Ici b)ᶜ := by
    intro x hx
    simp only [mem_compl_iff, mem_Iio, mem_Ioi, mem_Iic, mem_Ici] at hx ⊢
    linarith
  have k := balance m n ha hc hv (measurableSet_Ici (a := b))
    (observedRightEq m b n ha hc hv h).mass (tailRightEq c m b n ha hv h)
    measurableSet_Iio e (centralLeft m m n ha hc hv rfl).mass
  rw [compl_Ici] at k
  exact k

theorem nearLeftEq (m b : ℝ) (n : ℕ) {a c v : ℝ} (ha : 0 < a) (hc : 0 < c) (hv : 0 < v)
    (h : m < b) : Kept a c v m n (Iic b)
    (mass a c n - tailEvidence a c v (b-m) n)
    (mass a c n * m - tailMoment a c v m (b-m) 1 n)
    ((mass a c n * m - tailMoment a c v m (b-m) 1 n) / (mass a c n - tailEvidence a c v (b-m) n)) := by
  have e : Iio m ⊆ (Ioi b)ᶜ := by
    intro x hx
    simp only [mem_compl_iff, mem_Iio, mem_Ioi, mem_Iic, mem_Ici] at hx ⊢
    linarith
  have k := balance m n ha hc hv (measurableSet_Ioi (a := b))
    (observedRight m b n ha hc hv h).mass (tailRight c m b n ha hv h)
    measurableSet_Iio e (centralLeft m m n ha hc hv rfl).mass
  rw [compl_Ioi] at k
  exact k

theorem nearRight (m b : ℝ) (n : ℕ) {a c v : ℝ} (ha : 0 < a) (hc : 0 < c) (hv : 0 < v)
    (h : b < m) : Kept a c v m n (Ioi b)
    (mass a c n - tailEvidence a c v (m-b) n)
    (mass a c n * m - tailMoment a c v m (m-b) (-1) n)
    ((mass a c n * m - tailMoment a c v m (m-b) (-1) n) / (mass a c n - tailEvidence a c v (m-b) n)) := by
  have e : Ioi m ⊆ (Iic b)ᶜ := by
    intro x hx
    simp only [mem_compl_iff, mem_Iio, mem_Ioi, mem_Iic, mem_Ici] at hx ⊢
    linarith
  have k := balance m n ha hc hv (measurableSet_Iic (a := b))
    (observedLeftEq m b n ha hc hv h).mass (tailLeftEq c m b n ha hv h)
    measurableSet_Ioi e (centralRight m m n ha hc hv rfl).mass
  rw [compl_Iic] at k
  exact k

theorem nearRightEq (m b : ℝ) (n : ℕ) {a c v : ℝ} (ha : 0 < a) (hc : 0 < c) (hv : 0 < v)
    (h : b < m) : Kept a c v m n (Ici b)
    (mass a c n - tailEvidence a c v (m-b) n)
    (mass a c n * m - tailMoment a c v m (m-b) (-1) n)
    ((mass a c n * m - tailMoment a c v m (m-b) (-1) n) / (mass a c n - tailEvidence a c v (m-b) n)) := by
  have e : Ioi m ⊆ (Iio b)ᶜ := by
    intro x hx
    simp only [mem_compl_iff, mem_Iio, mem_Ioi, mem_Iic, mem_Ici] at hx ⊢
    linarith
  have k := balance m n ha hc hv (measurableSet_Iio (a := b))
    (observedLeft m b n ha hc hv h).mass (tailLeft c m b n ha hv h)
    measurableSet_Ioi e (centralRight m m n ha hc hv rfl).mass
  rw [compl_Iio] at k
  exact k
#qsym_check_axioms nearLeft
#qsym_check_axioms nearLeftEq
#qsym_check_axioms nearRight
#qsym_check_axioms nearRightEq
end QSym.Distribution.Gaussian.GammaVariance
