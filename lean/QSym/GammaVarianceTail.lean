import QSym.GammaVariance
import QSym.BesselTail

/-! Unnormalized observations of Gaussian variance mixtures away from
their location. Both orientations reduce to the same positive distance
integral. An affine score separates into mass and radial moments. -/
noncomputable section
namespace QSym.Distribution.Gaussian.GammaVariance
open MeasureTheory Real Set
open ExponentialVariance (rate)

def prefactor (a c v : ℝ) (n : ℕ) : ℝ :=
  2*c / √(2*π*v) / (√(2*v*a))^(n+1)

theorem marginal_eq (c m : ℝ) (n : ℕ) {a v : ℝ} (ha : 0 < a) (hv : 0 < v) (x : ℝ) :
    marginal a c v m n x = prefactor a c v n * |x-m|^(n+1) *
      Special.besselK ((n:ℝ)+1) (rate a v * |x-m|) := by
  have u : √((x-m)^2 / (2*v) / a) = |x-m| / √(2*v*a) := by
    rw [← div_mul_eq_div_div, sqrt_div (sq_nonneg _), sqrt_sq_eq_abs]
  have t : 2 * √(a * ((x-m)^2 / (2*v))) = rate a v * |x-m| := by
    unfold rate
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity), sq_abs]
    field_simp
    ring
  simp only [marginal, prefactor, t, u, div_pow]
  ring

def tailMoment (a c v m d ε : ℝ) (n : ℕ) : ℝ :=
  let r := rate a v
  prefactor a c v n * (m * (2^n / r^(n+2) *
    Special.meijerGTail ((n:ℝ)+3/2) (1/2) ((r*d/2)^2)) +
    ε * (d^(n+2) / r * Special.besselK ((n:ℝ)+2) (r*d)))

/-- An arbitrary affine function of the distance from the center.
The sign of the change of coordinates affects only the score. -/
theorem affineTail (c m p q : ℝ) (n : ℕ) {a v d ε : ℝ}
    (ha : 0 < a) (hv : 0 < v) (hd : 0 < d) (he : |ε| = 1) :
    IntegrableOn (fun u => marginal a c v m n (m+ε*u) * (p+q*u)) (Ioi d) ∧
    (∫ u in Ioi d, marginal a c v m n (m+ε*u) * (p+q*u)) = tailMoment a c v p d q n := by
  have hr : 0 < rate a v := by unfold rate; positivity
  obtain ⟨i, hi⟩ := Special.besselK_tail n hr hd
  obtain ⟨j, hj⟩ := Special.besselK_tail_moment n hr hd
  let F := fun u => u^(n+1) * Special.besselK ((n:ℝ)+1) (rate a v * u)
  let G := fun u => u^(n+2) * Special.besselK ((n:ℝ)+1) (rate a v * u)
  have e : EqOn (fun u => marginal a c v m n (m+ε*u) * (p+q*u))
      (fun u => prefactor a c v n * (p * F u + q * G u)) (Ioi d) := by
    intro u hu
    dsimp only [F,G]
    rw [marginal_eq c m n ha hv, add_sub_cancel_left, abs_mul, he, one_mul,
      abs_of_pos (hd.trans hu), pow_succ u (n+1)]
    ring
  refine ⟨IntegrableOn.congr_fun (((i.const_mul p).add (j.const_mul q)).const_mul (prefactor a c v n))
    e.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul,
    integral_add (i.const_mul p) (j.const_mul q), integral_const_mul, integral_const_mul]
  rw [hi,hj]
  rfl

private theorem ray (c m d ε : ℝ) (n : ℕ) {a v : ℝ}
    (ha : 0 < a) (hv : 0 < v) (hd : 0 < d) (he : |ε| = 1)
    {s : Set ℝ} (hs : (fun u => m+ε*u) '' Ioi d = s) :
    IntegrableOn (fun x => marginal a c v m n x * x) s ∧
    (∫ x in s, marginal a c v m n x * x) = tailMoment a c v m d ε n := by
  have der (u : ℝ) : HasDerivAt (fun t => m+ε*t) ε u := by
    simpa using (((hasDerivAt_id' u).const_mul ε).const_add m)
  have nz : ε ≠ 0 := abs_pos.mp (he.symm ▸ one_pos)
  have inj : InjOn (fun u => m+ε*u) (Ioi d) :=
    fun _ _ _ _ h => mul_left_cancel₀ nz (add_left_cancel h)
  obtain ⟨hi, ht⟩ := affineTail c m m ε n ha hv hd he
  rw [← hs, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun u _ => (der u).hasDerivWithinAt) inj,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun u _ => (der u).hasDerivWithinAt) inj]
  simp only [he, one_smul]
  exact ⟨hi, ht⟩

private theorem masked {s : Set ℝ} {w : ℝ → ℝ} {p : ℝ} (hs : MeasurableSet s)
    (h : IntegrableOn (fun x => w x * x) s ∧ (∫ x in s, w x * x) = p) :
    Integrable (fun x => s.indicator w x * x) ∧ (∫ x, s.indicator w x * x) = p := by
  have E : (fun x => s.indicator w x * x) = s.indicator (fun x => w x * x) := by
    funext x
    by_cases hx : x ∈ s <;> simp [hx]
  rw [E, integrable_indicator_iff hs, integral_indicator hs]
  exact h

private theorem leftRay (c m b : ℝ) (n : ℕ) {a v : ℝ} (ha : 0 < a) (hv : 0 < v) (h : b < m) :
    IntegrableOn (fun x => marginal a c v m n x * x) (Iio b) ∧
    (∫ x in Iio b, marginal a c v m n x * x) = tailMoment a c v m (m-b) (-1) n := by
  refine ray c m (m-b) (-1) n ha hv (sub_pos.mpr h) (by norm_num) ?_
  ext x
  simp only [mem_image, mem_Ioi, mem_Iio, neg_one_mul]
  constructor
  · rintro ⟨u,hu,rfl⟩
    linarith
  · intro hx
    exact ⟨m-x, by linarith, by ring⟩

private theorem rightRay (c m b : ℝ) (n : ℕ) {a v : ℝ} (ha : 0 < a) (hv : 0 < v) (h : m < b) :
    IntegrableOn (fun x => marginal a c v m n x * x) (Ioi b) ∧
    (∫ x in Ioi b, marginal a c v m n x * x) = tailMoment a c v m (b-m) 1 n := by
  refine ray c m (b-m) 1 n ha hv (sub_pos.mpr h) (by norm_num) ?_
  ext x
  simp only [mem_image, mem_Ioi, one_mul]
  constructor
  · rintro ⟨u,hu,rfl⟩
    linarith
  · intro hx
    exact ⟨x-m, by linarith, by ring⟩

theorem tailLeft (c m b : ℝ) (n : ℕ) {a v : ℝ} (ha : 0 < a) (hv : 0 < v) (h : b < m) :
    Integrable (fun x => (Iio b).indicator (marginal a c v m n) x * x) ∧
    (∫ x, (Iio b).indicator (marginal a c v m n) x * x) = tailMoment a c v m (m-b) (-1) n :=
  masked measurableSet_Iio (leftRay c m b n ha hv h)

theorem tailLeftEq (c m b : ℝ) (n : ℕ) {a v : ℝ} (ha : 0 < a) (hv : 0 < v) (h : b < m) :
    Integrable (fun x => (Iic b).indicator (marginal a c v m n) x * x) ∧
    (∫ x, (Iic b).indicator (marginal a c v m n) x * x) = tailMoment a c v m (m-b) (-1) n := by
  apply masked measurableSet_Iic
  rw [integrableOn_Iic_iff_integrableOn_Iio, integral_Iic_eq_integral_Iio]
  exact leftRay c m b n ha hv h

theorem tailRight (c m b : ℝ) (n : ℕ) {a v : ℝ} (ha : 0 < a) (hv : 0 < v) (h : m < b) :
    Integrable (fun x => (Ioi b).indicator (marginal a c v m n) x * x) ∧
    (∫ x, (Ioi b).indicator (marginal a c v m n) x * x) = tailMoment a c v m (b-m) 1 n :=
  masked measurableSet_Ioi (rightRay c m b n ha hv h)

theorem tailRightEq (c m b : ℝ) (n : ℕ) {a v : ℝ} (ha : 0 < a) (hv : 0 < v) (h : m < b) :
    Integrable (fun x => (Ici b).indicator (marginal a c v m n) x * x) ∧
    (∫ x, (Ici b).indicator (marginal a c v m n) x * x) = tailMoment a c v m (b-m) 1 n := by
  apply masked measurableSet_Ici
  rw [integrableOn_Ici_iff_integrableOn_Ioi, integral_Ici_eq_integral_Ioi]
  exact rightRay c m b n ha hv h

#qsym_check_axioms marginal_eq
#qsym_check_axioms affineTail
#qsym_check_axioms tailLeft
#qsym_check_axioms tailLeftEq
#qsym_check_axioms tailRight
#qsym_check_axioms tailRightEq
end QSym.Distribution.Gaussian.GammaVariance
