import QSym.GammaVarianceTail
import QSym.GammaVarianceFull

/-! Normalize observed Gaussian variance mixtures on rays beyond the
center. The scale coefficient cancels in the density and the conditional
mean. Both masses are computed from the original source. -/
noncomputable section
namespace QSym.Distribution.Gaussian.GammaVariance
open MeasureTheory Real Set
open ExponentialVariance (rate probe)

def tailConstant (r d : ℝ) (n : ℕ) :=
  (2:ℝ)^n / r^(n+2) * Special.meijerGTail ((n:ℝ)+3/2) (1/2) ((r*d/2)^2)

def tailEvidence (a c v d : ℝ) (n : ℕ) :=
  prefactor a c v n * tailConstant (rate a v) d n

def tailMean (a v m d ε : ℝ) (n : ℕ) :=
  let r := rate a v
  m + ε * (d^(n+2) / r * Special.besselK ((n:ℝ)+2) (r*d)) / tailConstant r d n

open scoped Classical in
def posterior (a v m d : ℝ) (n : ℕ) (s : Set ℝ) (x : ℝ) :=
  if x ∈ s then |x-m|^(n+1) * Special.besselK ((n:ℝ)+1) (rate a v * |x-m|) /
    tailConstant (rate a v) d n else 0

structure Observed (a c v m d ε : ℝ) (n : ℕ) (s : Set ℝ) : Prop where
  positive : 0 < tailEvidence a c v d n
  mass : massValue (model a c v m n s) = some (tailEvidence a c v d n)
  success : massValue (bindValue (model a c v m n s) (some some)) = some (tailEvidence a c v d n)
  normalized : MarkedBoundedNormalized (model a c v m n s)
    (withFailure (Convolution.law (posterior a v m d n s)) 0)
  mean : ConditionalMean (bindValue (model a c v m n s) (some some))
    (fun x => x) (tailMean a v m d ε n)

theorem tailConstant_pos (n : ℕ) {r d : ℝ} (hr : 0 < r) (hd : 0 < d) :
    0 < tailConstant r d n := by
  obtain ⟨hi, h⟩ := Special.besselK_tail n hr hd
  let f := fun u : ℝ => u^(n+1) * Special.besselK ((n:ℝ)+1) (r*u)
  have pos (u : ℝ) (hu : u ∈ Ioi d) : 0 < f u :=
    mul_pos (pow_pos (hd.trans hu) _) (Special.besselK_pos _ (mul_pos hr (hd.trans hu)))
  have hs : Function.support f ∩ Ioi d = Ioi d :=
    inter_eq_right.mpr (fun u hu => (pos u hu).ne')
  have nn : ∀ᵐ u ∂volume.restrict (Ioi d), 0 ≤ f u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu using (pos u hu).le
  rw [tailConstant, ← h]
  refine (setIntegral_pos_iff_support_of_nonneg_ae nn hi).mpr ?_
  rw [hs, volume_Ioi]
  exact ENNReal.zero_lt_top

theorem prefactor_pos (n : ℕ) {a c v : ℝ} (ha : 0 < a) (hc : 0 < c) (hv : 0 < v) :
    0 < prefactor a c v n := by
  unfold prefactor
  positivity

private theorem radial_mass (c m : ℝ) (n : ℕ) {a v d ε : ℝ}
    (ha : 0 < a) (hv : 0 < v) (hd : 0 < d) (he : |ε| = 1) :
    (∫ u in Ioi d, marginal a c v m n (m+ε*u)) = tailEvidence a c v d n := by
  simpa only [tailEvidence, tailConstant, tailMoment, mul_one, one_mul, zero_mul, add_zero]
    using (affineTail c m 1 0 n ha hv hd he).2

private theorem left_mass (c m b : ℝ) (n : ℕ) {a v : ℝ} (ha : 0 < a) (hv : 0 < v) (h : b < m) :
    (∫ x in Iio b, marginal a c v m n x) = tailEvidence a c v (m-b) n := by
  rw [← radial_mass c m n ha hv (sub_pos.mpr h) (ε := -1) (by norm_num),
    ← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
    ← integral_sub_left_eq_self ((Iio b).indicator (marginal a c v m n)) volume m]
  congr with u : 1
  simp [indicator, show m-u < b ↔ m-b < u by constructor <;> intro <;> linarith, sub_eq_add_neg, add_comm b u]

private theorem right_mass (c m b : ℝ) (n : ℕ) {a v : ℝ} (ha : 0 < a) (hv : 0 < v) (h : m < b) :
    (∫ x in Ioi b, marginal a c v m n x) = tailEvidence a c v (b-m) n := by
  rw [← radial_mass c m n ha hv (sub_pos.mpr h) (ε := 1) (by norm_num),
    ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_left_eq_self ((Ioi b).indicator (marginal a c v m n)) m]
  congr with u : 1
  simp [indicator, show b < m+u ↔ b-m < u by constructor <;> intro <;> linarith]

/-- The unbounded observation is justified separately from the law on
bounded probes. Both use the same strictly positive normalizing factor. -/
private theorem observed (m d ε : ℝ) (n : ℕ) {a c v : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hv : 0 < v) (hd : 0 < d)
    {s : Set ℝ} (hs : MeasurableSet s)
    (he : (∫ x in s, marginal a c v m n x) = tailEvidence a c v d n)
    (ht : Integrable (fun x => s.indicator (marginal a c v m n) x * x) ∧
      (∫ x, s.indicator (marginal a c v m n) x * x) = tailMoment a c v m d ε n) :
    Observed a c v m d ε n s := by
  have hp := prefactor_pos n ha hc hv
  have hi := tailConstant_pos n (by unfold rate; positivity : 0 < rate a v) hd
  have hz : 0 < tailEvidence a c v d n := mul_pos hp hi
  have H := mixing c m n ha hv
  obtain ⟨int, eq, marginal_eqn⟩ := H.test hs (fun _ => 1)
    measurable_const ⟨‖(1:ℝ)‖, fun _ => le_rfl⟩
  simp only [probe, ← indicator_mul_right, mul_one, integral_indicator hs, he] at int eq marginal_eqn
  have hm : massValue (model a c v m n s) = some (tailEvidence a c v d n) :=
    eq.trans (congrArg some marginal_eqn)
  have hsucc : massValue (bindValue (model a c v m n s) (some some)) =
      some (tailEvidence a c v d n) := by
    rw [massValue, MixtureObservation.bind_test]
    have h := score c m n ha hv hs (g := fun _ => 1) measurable_const
      (fun _ hw => by simpa using integrable m hw) (by simpa using int)
    simp only [mul_one, integral_indicator hs, he] at h
    exact h
  refine ⟨hz, hm, hsucc, H.normalized hs hz hm ?_,
    ⟨tailEvidence a c v d n, hz, hsucc, ?_⟩⟩
  · intro x
    rw [posterior, marginal_eq c m n ha hv, tailEvidence]
    split
    · field_simp; ring
    · rfl
  · rw [MixtureObservation.bind_test]
    change ((model a c v m n s).bind fun d => integrate d (fun y => integrate y some)) = _
    rw [moment c m n ha hv hs ht.1, ht.2]
    congr 1
    change prefactor a c v n * (m * tailConstant (rate a v) d n +
      ε * (d^(n+2) / rate a v * Special.besselK ((n:ℝ)+2) (rate a v*d))) = _
    unfold tailEvidence tailMean
    dsimp only
    rw [mul_assoc _ (tailConstant _ _ _), mul_add (tailConstant _ _ _), mul_div_cancel₀ _ hi.ne', mul_comm m]

theorem observedLeft (m b : ℝ) (n : ℕ) {a c v : ℝ} (ha : 0 < a) (hc : 0 < c) (hv : 0 < v)
    (h : b < m) : Observed a c v m (m-b) (-1) n (Iio b) :=
  observed m _ _ n ha hc hv (sub_pos.mpr h) measurableSet_Iio
    (left_mass c m b n ha hv h) (tailLeft c m b n ha hv h)

theorem observedLeftEq (m b : ℝ) (n : ℕ) {a c v : ℝ} (ha : 0 < a) (hc : 0 < c) (hv : 0 < v)
    (h : b < m) : Observed a c v m (m-b) (-1) n (Iic b) :=
  observed m _ _ n ha hc hv (sub_pos.mpr h) measurableSet_Iic
    (by rw [integral_Iic_eq_integral_Iio]; exact left_mass c m b n ha hv h)
    (tailLeftEq c m b n ha hv h)

theorem observedRight (m b : ℝ) (n : ℕ) {a c v : ℝ} (ha : 0 < a) (hc : 0 < c) (hv : 0 < v)
    (h : m < b) : Observed a c v m (b-m) 1 n (Ioi b) :=
  observed m _ _ n ha hc hv (sub_pos.mpr h) measurableSet_Ioi
    (right_mass c m b n ha hv h) (tailRight c m b n ha hv h)

theorem observedRightEq (m b : ℝ) (n : ℕ) {a c v : ℝ} (ha : 0 < a) (hc : 0 < c) (hv : 0 < v)
    (h : m < b) : Observed a c v m (b-m) 1 n (Ici b) :=
  observed m _ _ n ha hc hv (sub_pos.mpr h) measurableSet_Ici
    (by rw [integral_Ici_eq_integral_Ioi]; exact right_mass c m b n ha hv h)
    (tailRightEq c m b n ha hv h)

#qsym_check_axioms tailConstant_pos
#qsym_check_axioms observedLeft
#qsym_check_axioms observedLeftEq
#qsym_check_axioms observedRight
#qsym_check_axioms observedRightEq
end QSym.Distribution.Gaussian.GammaVariance
