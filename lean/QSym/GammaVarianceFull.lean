import QSym.GammaVariance
import QSym.RawObservation

/-! When there is no terminal cut, any constant conditional expectation
passes through variance mixing. The scale mass multiplies the raw moment
and cancels on normalization. This includes arbitrary positive multiples
of the gamma weight. -/
noncomputable section
namespace QSym.Distribution.Gaussian
open MeasureTheory Real Set

/-- Integrate a score with the same expected value on every positive
variance row. The zero-scale observation still needs to be defined. -/
theorem ExponentialVariance.constantRow (p : ℝ → ℝ) (m : ℝ) {v : ℝ} (hv : 0 < v)
    (hp : IntegrableOn p (Ioi 0)) (f : D ℝ → Option ℝ) (g : ℝ → ℝ)
    (hf : ∀ x, f (.dirac x) = some (g x)) {bad : ℝ} (hb : f .zero = some bad)
    (z : ℝ) (rows : ∀ w : ℝ, 0 < w → Integrable (fun x => pdf m w x * g x))
    (hz : ∀ w : ℝ, 0 < w → (∫ x, pdf m w x * g x) = z) :
    ((modelFrom p v m univ).bind fun d => integrate d f) = some ((∫ t in Ioi 0, p t) * z) := by
  have eq : EqOn (fun t => p t * z)
      (fun t => p t * ∫ x, pdf m (v*t) x * univ.indicator g x) (Ioi 0) := by
    intro t ht
    simp [hz _ (mul_pos hv (mem_Ioi.mp ht))]
  have hi := IntegrableOn.congr_fun (hp.mul_const z) eq measurableSet_Ioi
  have ir (t : ℝ) (ht : 0 < t) :
      Integrable (fun x => pdf m (v*t) x * univ.indicator g x) := by
    simpa using rows (v*t) (mul_pos hv ht)
  rw [observed p v m univ f g hf hb ir hi, ← setIntegral_congr_fun measurableSet_Ioi eq,
    integral_mul_const]

namespace GammaVariance

def mass (a c : ℝ) (n : ℕ) : ℝ :=
  c * (Gamma ((n:ℝ)+3/2) / a^((n:ℝ)+3/2))

def density (a v m : ℝ) (n : ℕ) : ℝ → ℝ :=
  marginal a (a^((n:ℝ)+3/2) / Gamma ((n:ℝ)+3/2)) v m n

/-- The radical recurrence used for the displayed half-integer
normalizer, with one rational update per successive shape. -/
def normalizer (a : ℝ) : ℕ → ℝ
  | 0 => √a / √π * (2*a)
  | n+1 => normalizer a n * (2*a / (2*(n:ℝ)+3))

theorem normalizer_eq (n : ℕ) {a : ℝ} (ha : 0 < a) :
    normalizer a n = a^((n:ℝ)+3/2) / Gamma ((n:ℝ)+3/2) := by
  induction n with
  | zero =>
    rw [normalizer, Nat.cast_zero, zero_add, show (3:ℝ)/2 = 1/2+1 by norm_num,
      rpow_add ha, rpow_one, ← sqrt_eq_rpow, Gamma_add_one (by norm_num : (1:ℝ)/2 ≠ 0),
      Gamma_one_half_eq]
    ring
  | succ n ih =>
    rw [normalizer, ih, Nat.cast_succ, show (n:ℝ)+1+3/2 = n+3/2+1 by ring,
      rpow_add ha ((n:ℝ)+3/2) 1, rpow_one, Gamma_add_one (by positivity : (n:ℝ)+3/2 ≠ 0),
      show 2*(n:ℝ)+3 = 2*(n+3/2) by ring]
    simp only [div_eq_mul_inv, mul_inv]
    ring

theorem density_eq (m : ℝ) (n : ℕ) {a v : ℝ} (ha : 0 < a) :
    density a v m n = marginal a (normalizer a n) v m n := by
  rw [normalizer_eq n ha]
  rfl

theorem mass_one (n : ℕ) {a : ℝ} (ha : 0 < a) :
    mass a (normalizer a n) n = 1 := by
  rw [mass, normalizer_eq n ha]
  have hg : 0 < Gamma ((n:ℝ)+3/2) := Gamma_pos_of_pos (by positivity)
  have hr : 0 < a^((n:ℝ)+3/2) := rpow_pos_of_pos ha _
  field_simp

theorem mass_pos (n : ℕ) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) : 0 < mass a c n :=
  mul_pos hc (div_pos (Gamma_pos_of_pos (by positivity)) (rpow_pos_of_pos ha _))

theorem prior_mass (c : ℝ) (n : ℕ) {a : ℝ} (ha : 0 < a) :
    (∫ t in Ioi 0, prior a c n t) = mass a c n := by
  have hs : 0 < (n:ℝ) + 3/2 := by positivity
  have h := integral_rpow_mul_exp_neg_mul_Ioi hs ha
  rw [one_div, inv_rpow ha.le, mul_comm, ← div_eq_mul_inv] at h
  rw [mass, ← h, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [show (n:ℝ) + 3/2 - 1 = n + 1/2 by ring, rpow_add (mem_Ioi.mp ht), rpow_natCast, ← sqrt_eq_rpow]
  unfold prior
  rw [neg_mul]
  ring

theorem total (c m : ℝ) (n : ℕ) {a v : ℝ} (ha : 0 < a) (hv : 0 < v) :
    massValue (model a c v m n univ) = some (mass a c n) := by
  have h := ExponentialVariance.constantRow _ m hv (integrable_prior c n ha)
    (fun _ => some 1) (fun _ => 1) (fun _ => rfl) rfl 1
    (fun _ hw => by simpa using integrable m hw) (fun _ hw => by simp [integral m hw])
  rw [prior_mass _ _ ha, mul_one] at h
  exact h

theorem normalized (m : ℝ) (n : ℕ) {a c v : ℝ} (ha : 0 < a) (hc : 0 < c) (hv : 0 < v) :
    MarkedBoundedNormalized (model a c v m n univ) (withFailure (Convolution.law (density a v m n)) 0) := by
  refine (mixing c m n ha hv).normalized MeasurableSet.univ (mass_pos n ha hc) (total c m n ha hv) ?_
  intro x
  have hg : 0 < Gamma ((n:ℝ)+3/2) := Gamma_pos_of_pos (by positivity)
  have hr : 0 < a^((n:ℝ)+3/2) := rpow_pos_of_pos ha _
  rw [if_pos (mem_univ x)]
  unfold density marginal mass
  dsimp only
  field_simp
  ring

theorem success_mass (c m : ℝ) (n : ℕ) {a v : ℝ} (ha : 0 < a) (hv : 0 < v) :
    massValue (bindValue (model a c v m n univ) (some some)) = some (mass a c n) := by
  rw [massValue, MixtureObservation.bind_test]
  have h := ExponentialVariance.constantRow _ m hv (integrable_prior c n ha)
    (fun y => integrate y (fun _ => some 1)) (fun _ => 1) (fun _ => rfl) (bad := 0) rfl 1
    (fun _ hw => by simpa using integrable m hw) (fun _ hw => by simp [integral m hw])
  rw [prior_mass _ _ ha, mul_one] at h
  exact h

theorem rawMoment (m : ℝ) (n : ℕ) {a c v : ℝ} (ha : 0 < a) (_hc : 0 < c) (hv : 0 < v) :
    RawIntegral (bindValue (model a c v m n univ) (some some)) (fun x => x) (mass a c n * m) := by
  rw [RawIntegral, MixtureObservation.bind_test, ← prior_mass _ _ ha]
  refine ExponentialVariance.constantRow _ m hv (integrable_prior c n ha)
    (fun y => integrate y some) (fun x => x) (fun _ => rfl) (bad := 0) rfl m
    (fun _ => Order.integrable_first m) ?_
  intro w hw
  have h := shift_mean m hw 0
  simp only [add_zero] at h
  rw [Convolution.partial_of_integrable (Order.integrable_first m hw)] at h
  exact Option.some.inj h

theorem mean (m : ℝ) (n : ℕ) {a c v : ℝ} (ha : 0 < a) (hc : 0 < c) (hv : 0 < v) :
    ConditionalMean (bindValue (model a c v m n univ) (some some)) (fun x => x) m :=
  ⟨mass a c n, mass_pos n ha hc, success_mass c m n ha hv, rawMoment m n ha hc hv⟩

#qsym_check_axioms density_eq
#qsym_check_axioms mass_one
#qsym_check_axioms normalized
#qsym_check_axioms rawMoment
#qsym_check_axioms mean
end GammaVariance
end QSym.Distribution.Gaussian
