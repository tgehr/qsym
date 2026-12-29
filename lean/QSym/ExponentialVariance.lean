import QSym.GaussianPartition
import QSym.SpecialIntegrals
import QSym.ConditionalVariance
import QSym.CutData

/-! Eliminate a linearly scaled exponential variance. Integration is first
checked on each row, including the zero-variance and rejected rows. The
change of order then uses absolute integrability on the positive half-line.
The resulting Laplace density can be tested against any bounded measurable
function, including the indicator of a later observation. -/
noncomputable section
namespace QSym.Distribution.Gaussian.ExponentialVariance
open Set MeasureTheory Real Filter
open scoped Classical

def rate (a v : ℝ) := √(2*a/v)
def marginal (a v m x : ℝ) := rate a v / 2 * exp (-(rate a v * |x-m|))
def prior (a t : ℝ) := a * exp (-a*t)

private theorem mixing (m : ℝ) {a v x : ℝ} (ha : 0 < a) (hv : 0 < v) (hx : x ≠ m) :
    (∫ t in Ioi (0 : ℝ), prior a t * pdf m (v*t) x) = marginal a v m x := by
  let b := (x-m)^2 / (2*v)
  have hb : 0 < b := div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hx)) (by positivity)
  have h := (Special.laplace ha hb (p := 1) Nat.one_ne_zero 0).2
  simp [Special.order, Special.factor] at h
  have eq : 2 * (√a * √b) = rate a v * |x-m| := by
    rw [← sqrt_sq_eq_abs, rate, ← sqrt_mul ha.le, ← sqrt_mul (by positivity),
      ← sqrt_sq (show (0:ℝ) ≤ 2 by norm_num), ← sqrt_mul (by positivity)]
    unfold b
    congr 1
    field_simp
    ring
  have norm : a * (√(2 * π * v))⁻¹ * (√π / √a) = rate a v / 2 := by
    refine (sq_eq_sq₀ (by positivity) (by unfold rate; positivity)).mp ?_
    unfold rate
    rw [mul_pow, mul_pow, inv_pow, div_pow, div_pow, sq_sqrt (by positivity),
      sq_sqrt pi_pos.le, sq_sqrt ha.le, sq_sqrt (by positivity)]
    field_simp
    ring
  unfold marginal
  rw [← eq, ← norm, mul_assoc (a * _), ← h, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht' : 0 < t := ht
  dsimp only [pdf, prior]
  rw [show 2 * π * (v*t) = 2 * π * v * t by ring, sqrt_mul (by positivity)]
  have he : -(b/t) + -(a*t) = -a*t + -(2*(v*t))⁻¹*(x-m)^2 := by
    unfold b
    field_simp
    ring
  rw [he, exp_add]
  field_simp
  ring_nf; rw [sq_sqrt ht'.le]; ring

private theorem prior_integral {a : ℝ} (ha : 0 < a) :
    IntegrableOn (prior a) (Ioi 0) ∧ (∫ t in Ioi (0:ℝ), prior a t) = 1 := by
  refine ⟨(integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0).const_mul a, ?_⟩
  unfold prior
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos ha)]
  simp [ha.ne']

/-- The scale density and its integrated columns are the only analytic
inputs to the common change of order. A column need only be evaluated
away from the Gaussian location. The density can have arbitrary mass. -/
structure Mixing (m v : ℝ) (p d : ℝ → ℝ) : Prop where
  positive : 0 < v
  measurable : Measurable p
  integrablePrior : IntegrableOn p (Ioi 0)
  columns : ∀ {x : ℝ}, x ≠ m → (∫ t in Ioi (0 : ℝ), p t * pdf m (v*t) x) = d x

theorem exponential (m : ℝ) {a v : ℝ} (ha : 0 < a) (hv : 0 < v) :
    Mixing m v (prior a) (marginal a v m) :=
  ⟨hv, by unfold prior; fun_prop, (prior_integral ha).1, mixing m ha hv⟩

theorem Mixing.joint {m v : ℝ} {p d : ℝ → ℝ} (h : Mixing m v p d) :
    Integrable (Function.uncurry fun t x => p t * pdf m (v*t) x)
      ((volume.restrict (Ioi 0)).prod volume) := by
  have hm : Measurable (Function.uncurry fun t x => p t * pdf m (v*t) x) := by
    have hp := h.measurable
    unfold Function.uncurry pdf
    fun_prop
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact (integrable m (mul_pos h.positive ht)).const_mul (p t)
  · refine h.integrablePrior.norm.congr ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have pos (x : ℝ) : 0 ≤ pdf m (v*t) x := by unfold pdf; positivity
    simp only [Function.uncurry, norm_mul, norm_of_nonneg (pos _), integral_const_mul,
      integral m (mul_pos h.positive ht), mul_one]

theorem Mixing.swap {m v : ℝ} {p d : ℝ → ℝ} (h : Mixing m v p d)
    {g : ℝ → ℝ} (prod : Integrable (Function.uncurry fun t x => p t * (pdf m (v*t) x * g x))
      ((volume.restrict (Ioi 0)).prod volume)) :
    IntegrableOn (fun t => p t * ∫ x, pdf m (v*t) x * g x) (Ioi 0) ∧
    Integrable (fun x => d x * g x) ∧
    (∫ t in Ioi (0:ℝ), p t * ∫ x, pdf m (v*t) x * g x) =
      ∫ x, d x * g x := by
  have e : (fun x => ∫ t in Ioi (0:ℝ), p t * (pdf m (v*t) x * g x)) =ᵐ[volume]
      fun x => d x * g x := by
    filter_upwards [show ∀ᵐ x : ℝ, x ≠ m by simp [ae_iff, measure_singleton]] with x hx
    simp only [← mul_assoc, integral_mul_const, h.columns hx]
  simp_rw [← integral_const_mul]
  exact ⟨prod.integral_prod_left, prod.integral_prod_right.congr e,
    (integral_integral_swap prod).trans (integral_congr_ae e)⟩

theorem Mixing.pairing {m v : ℝ} {p d : ℝ → ℝ} (h : Mixing m v p d)
    (g : ℝ → ℝ) (hg : Measurable g) (gb : ∃ C, ∀ x, ‖g x‖ ≤ C) :
    IntegrableOn (fun t => p t * ∫ x, pdf m (v*t) x * g x) (Ioi 0) ∧
    Integrable (fun x => d x * g x) ∧
    (∫ t in Ioi (0:ℝ), p t * ∫ x, pdf m (v*t) x * g x) =
      ∫ x, d x * g x := by
  obtain ⟨C,hC⟩ := gb
  apply h.swap
  refine (h.joint.bdd_mul (hg.comp measurable_snd).aestronglyMeasurable ⟨C,fun z => hC z.2⟩).congr ?_
  exact Eventually.of_forall fun z => by dsimp [Function.uncurry]; ring

/-- Check absolute integrability from the integrated columns. This also
works for unbounded scores when bounded-test equality alone cannot be used. -/
theorem Mixing.scored {m v : ℝ} {p d : ℝ → ℝ} (h : Mixing m v p d)
    (columnNorm : ∀ {x : ℝ}, x ≠ m → (∫ t in Ioi (0:ℝ), ‖p t * pdf m (v*t) x‖) = ‖d x‖)
    {g : ℝ → ℝ} (hg : Measurable g) (hi : Integrable (fun x => d x * g x)) :
    Integrable (Function.uncurry fun t x => p t * (pdf m (v*t) x * g x))
      ((volume.restrict (Ioi 0)).prod volume) := by
  have hm : Measurable (Function.uncurry fun t x => p t * (pdf m (v*t) x * g x)) := by
    have hp := h.measurable
    unfold Function.uncurry pdf
    fun_prop
  refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · filter_upwards [h.joint.prod_left_ae] with x hx
    simpa only [Function.uncurry, mul_assoc] using hx.mul_const (g x)
  refine hi.norm.congr ?_
  filter_upwards [show ∀ᵐ x : ℝ, x ≠ m by simp [ae_iff, measure_singleton]] with x hx
  simp only [Function.uncurry, ← mul_assoc, norm_mul, integral_mul_const]
  rw [← columnNorm hx]
  simp only [norm_mul]

theorem pairing (m : ℝ) {a v : ℝ} (ha : 0 < a) (hv : 0 < v)
    (g : ℝ → ℝ) (hg : Measurable g) (gb : ∃ C, ∀ x, ‖g x‖ ≤ C) :
    IntegrableOn (fun t => prior a t * ∫ x, pdf m (v*t) x * g x) (Ioi 0) ∧
    Integrable (fun x => marginal a v m x * g x) ∧
    (∫ t in Ioi (0:ℝ), prior a t * ∫ x, pdf m (v*t) x * g x) =
      ∫ x, marginal a v m x * g x :=
  (exponential m ha hv).pairing g hg gb

def accept (s : Set ℝ) (x : ℝ) : D (D ℝ) :=
  if x ∈ s then .dirac (.dirac x) else .zero

def row (v m : ℝ) (s : Set ℝ) (t : ℝ) : D (D ℝ) :=
  if 0 < t then .integral (fun x => .scale (pdf m (v*t) x) (accept s x))
  else if t = 0 then accept s m else .dirac .zero

def modelFrom (p : ℝ → ℝ) (v m : ℝ) (s : Set ℝ) : Option (D (D ℝ)) :=
  some (.integral fun t => .scale (if 0 ≤ t then p t else 0) (row v m s t))

def model (a v m : ℝ) (s : Set ℝ) : Option (D (D ℝ)) :=
  modelFrom (prior a) v m s

def probe (s : Set ℝ) (f : D ℝ → ℝ) : ℝ → ℝ := s.indicator fun x => f (.dirac x)

/-- Evaluate the original marked rows before changing integration order.
Each tested row must exist, including the zero-scale and failed draws. -/
theorem observed (p : ℝ → ℝ) (v m : ℝ) (s : Set ℝ) (f : D ℝ → Option ℝ)
    (g : ℝ → ℝ) (hf : ∀ x, f (.dirac x) = some (g x)) {bad : ℝ} (hb : f .zero = some bad)
    (rows : ∀ t : ℝ, 0 < t → Integrable (fun x => pdf m (v*t) x * s.indicator g x))
    (hi : IntegrableOn (fun t => p t * ∫ x, pdf m (v*t) x * s.indicator g x) (Ioi 0)) :
    ((modelFrom p v m s).bind fun d => integrate d f) =
      some (∫ t in Ioi (0:ℝ), p t * ∫ x, pdf m (v*t) x * s.indicator g x) := by
  let u (t : ℝ) := p t * ∫ x, pdf m (v*t) x * s.indicator g x
  let w (t : ℝ) := if t = 0 then p 0 * s.indicator g m else (Ioi 0).indicator u t
  have ew : (Ioi 0).indicator u =ᵐ[volume] w := by
    filter_upwards [show ∀ᵐ t : ℝ, t ≠ 0 by simp [ae_iff, measure_singleton]] with t ht
    simp [w, ht]
  have iw : Integrable w := (hi.integrable_indicator measurableSet_Ioi).congr ew
  change partialIntegral volume (fun t =>
    integrate (.scale (if 0 ≤ t then p t else 0) (row v m s t)) f) =
    some (∫ t in Ioi 0, u t)
  rw [← integral_indicator measurableSet_Ioi, integral_congr_ae ew,
    ← Convolution.partial_of_integrable iw]
  apply congrArg (partialIntegral volume)
  funext t
  rcases lt_trichotomy t 0 with h|h|h
  · simp [row, not_lt.mpr h.le, h.ne, not_le.mpr h, integrate, hb, Value.mul, w]
  · subst t
    by_cases hm : m ∈ s <;> simp [row, integrate, Value.mul, w, accept, hf, hm]
  have ii := rows t h
  have q : integrate (.integral (fun x => .scale (pdf m (v*t) x) (accept s x)))
      f = some (∫ x, pdf m (v*t) x * s.indicator g x) := by
    rw [integrate, ← Convolution.partial_of_integrable ii]
    apply congrArg (partialIntegral volume)
    funext x
    by_cases hx : x ∈ s <;> simp [accept, hf, hx, integrate, Value.mul]
  simp [w, h, h.le, h.ne', row, integrate, q, u, Value.mul]

theorem Mixing.test {m v : ℝ} {p d : ℝ → ℝ} (hM : Mixing m v p d)
    {s : Set ℝ} (hs : MeasurableSet s) (f : D ℝ → ℝ)
    (hf : Measurable fun x => f (.dirac x)) (fb : ∃ C, ∀ x, ‖f (.dirac x)‖ ≤ C) :
    Integrable (fun x => d x * probe s f x) ∧
    ((modelFrom p v m s).bind fun d => integrate d (fun y => some (f y))) =
      some (∫ t in Ioi (0:ℝ), p t * ∫ x, pdf m (v*t) x * probe s f x) ∧
    (∫ t in Ioi (0:ℝ), p t * ∫ x, pdf m (v*t) x * probe s f x) =
      ∫ x, d x * probe s f x := by
  obtain ⟨C,hC⟩ := fb
  have gb : ∃ B, ∀ x, ‖probe s f x‖ ≤ B := by
    refine ⟨C, fun x => ?_⟩
    by_cases hx : x ∈ s
    · simpa [probe, hx] using hC x
    simpa [probe, hx] using (norm_nonneg _).trans (hC 0)
  have hg : Measurable (probe s f) := hf.indicator hs
  obtain ⟨hi,hj,e⟩ := hM.pairing _ hg gb
  refine ⟨hj, ?_, e⟩
  refine observed p v m s (fun y => some (f y)) (fun x => f (.dirac x)) (fun _ => rfl) rfl ?_ hi
  intro t ht
  change Integrable (fun x => pdf m (v*t) x * probe s f x)
  simp_rw [mul_comm _ (probe s f _)]
  exact (integrable m (mul_pos hM.positive ht)).bdd_mul hg.aestronglyMeasurable gb

theorem test (m : ℝ) {a v : ℝ} (ha : 0 < a) (hv : 0 < v)
    {s : Set ℝ} (hs : MeasurableSet s) (f : D ℝ → ℝ)
    (hf : Measurable fun x => f (.dirac x)) (fb : ∃ C, ∀ x, ‖f (.dirac x)‖ ≤ C) :
    Integrable (fun x => marginal a v m x * probe s f x) ∧
    ((model a v m s).bind fun d => integrate d (fun y => some (f y))) =
      some (∫ t in Ioi (0:ℝ), prior a t * ∫ x, pdf m (v*t) x * probe s f x) ∧
    (∫ t in Ioi (0:ℝ), prior a t * ∫ x, pdf m (v*t) x * probe s f x) =
      ∫ x, marginal a v m x * probe s f x :=
  (exponential m ha hv).test hs f hf fb

/-- With no normalization, an arbitrary measurable observation masks
the integrated columns. Zero and rejected scales stay checked rows. -/
theorem Mixing.law {m v : ℝ} {p d : ℝ → ℝ} (h : Mixing m v p d)
    {s : Set ℝ} (hs : MeasurableSet s) :
    MarkedBoundedEq (modelFrom p v m s) (withFailure (Convolution.law (s.indicator d)) 0) := by
  intro f hf fb
  obtain ⟨hi, htest, e⟩ := h.test hs f hf fb
  have eq : (fun x => s.indicator d x * f (.dirac x)) = fun x => d x * probe s f x := by
    funext x
    by_cases hx : x ∈ s <;> simp [probe, hx]
  rw [← eq] at hi
  rw [e] at htest
  change _ = Value.add (partialIntegral volume (fun x => some (s.indicator d x * f (.dirac x))))
    (some (0 * f .zero))
  rw [htest, Convolution.partial_of_integrable hi, eq]
  simp [Value.add]

#qsym_check_axioms Mixing.law

theorem total (m : ℝ) {a v : ℝ} (ha : 0 < a) (hv : 0 < v) :
    Integrable (marginal a v m) ∧ (∫ x, marginal a v m x) = 1 := by
  obtain ⟨_,hi,e⟩ := pairing m ha hv (fun _ => 1) measurable_const
    ⟨‖(1:ℝ)‖, fun _ => le_rfl⟩
  simp only [mul_one] at hi e
  refine ⟨hi, e.symm.trans ?_⟩
  rw [← (prior_integral ha).2]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp [integral m (mul_pos hv ht)]

/-- Tail in the direction away from the center, or its complement when
the cut crosses the center. The argument is the signed distance. -/
def tail (r d : ℝ) := if 0 ≤ d then exp (-r*d)/2 else 1-exp (r*d)/2

private theorem tail_pos {r : ℝ} (hr : 0 < r) (d : ℝ) : 0 < tail r d := by
  unfold tail
  split
  · positivity
  rename_i hd
  have h := exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hr.le (not_le.mp hd).le)
  linarith

private theorem tails (m c : ℝ) {a v : ℝ} (ha : 0 < a) (hv : 0 < v) :
    (∫ x in Iic c, marginal a v m x) = tail (rate a v) (m-c) ∧
    (∫ x in Ioi c, marginal a v m x) = tail (rate a v) (c-m) := by
  let r := rate a v
  have hr : 0 < r := by unfold r rate; positivity
  have h := integral_add_compl (s := Iic c) measurableSet_Iic (total m ha hv).1
  rw [compl_Iic, (total m ha hv).2] at h
  have eq (d : ℝ) : tail r d + tail r (-d) = 1 := by
    rcases lt_trichotomy d 0 with hd|hd|hd
    · simp [tail, not_le.mpr hd, hd.le]
    · subst d; norm_num [tail]
    · simp [tail, hd.le, not_le.mpr hd]
  have h' := eq (m-c)
  rw [neg_sub] at h'
  rcases le_total c m with hc|hc
  · have he : (∫ x in Iic c, marginal a v m x) =
        ∫ x in Iic c, r/2 * exp (-r*m) * exp (r*x) := by
      apply setIntegral_congr_fun measurableSet_Iic
      intro x hx
      dsimp only [marginal, r]
      rw [abs_of_nonpos (sub_nonpos.mpr (le_trans hx hc)), mul_assoc, ← exp_add]
      ring_nf
    rw [integral_const_mul, integral_exp_mul_Iic hr] at he
    have q : (∫ x in Iic c, marginal a v m x) = tail r (m-c) := by
      rw [he, tail, if_pos (sub_nonneg.mpr hc),
        show -r*(m-c) = -r*m + r*c by ring, exp_add]
      field_simp; ring
    exact ⟨q, by unfold r at *; linarith⟩
  have he : (∫ x in Ioi c, marginal a v m x) =
      ∫ x in Ioi c, r/2 * exp (r*m) * exp (-r*x) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp only [marginal, r]
    rw [abs_of_nonneg (sub_nonneg.mpr (le_trans hc (le_of_lt hx))), mul_assoc, ← exp_add]
    ring_nf
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hr)] at he
  have q : (∫ x in Ioi c, marginal a v m x) = tail r (c-m) := by
    rw [he, tail, if_pos (sub_nonneg.mpr hc),
      show -r*(c-m) = r*m + -r*c by ring, exp_add]
    field_simp; ring
  exact ⟨by unfold r at *; linarith, q⟩

structure Cut (m : ℝ) where
  support : Set ℝ
  measurable : MeasurableSet support
  evidence : ℝ → ℝ
  pos : ∀ {r : ℝ}, 0 < r → 0 < evidence r
  balance : ∀ {a v : ℝ}, 0 < a → 0 < v →
    (∫ x in support, marginal a v m x) = evidence (rate a v)

def full (m : ℝ) : Cut m :=
  ⟨univ, MeasurableSet.univ, fun _ => 1, fun _ => one_pos, fun ha hv => by
    simp [(total m ha hv).2]⟩

def right (m c : ℝ) : Cut m :=
  ⟨Ioi c, measurableSet_Ioi, fun r => tail r (c-m), fun hr => tail_pos hr _,
    fun ha hv => (tails m c ha hv).2⟩

def rightEq (m c : ℝ) : Cut m :=
  ⟨Ici c, measurableSet_Ici, fun r => tail r (c-m), fun hr => tail_pos hr _,
    fun ha hv => by rw [integral_Ici_eq_integral_Ioi, (tails m c ha hv).2]⟩

def leftEq (m c : ℝ) : Cut m :=
  ⟨Iic c, measurableSet_Iic, fun r => tail r (m-c), fun hr => tail_pos hr _,
    fun ha hv => (tails m c ha hv).1⟩

def left (m c : ℝ) : Cut m :=
  ⟨Iio c, measurableSet_Iio, fun r => tail r (m-c), fun hr => tail_pos hr _,
    fun ha hv => by rw [← integral_Iic_eq_integral_Iio, (tails m c ha hv).1]⟩

def posterior (a v : ℝ) {m : ℝ} (c : Cut m) (x : ℝ) : ℝ :=
  if x ∈ c.support then (c.evidence (rate a v))⁻¹ * marginal a v m x else 0

/-- Normalize an observed mixture after establishing the original
positive mass and the displayed form of the rescaled density. -/
theorem Mixing.normalized {m v : ℝ} {p d : ℝ → ℝ} (hM : Mixing m v p d)
    {s : Set ℝ} (hs : MeasurableSet s) {z : ℝ} (hz : 0 < z)
    (hm : massValue (modelFrom p v m s) = some z)
    {q : ℝ → ℝ} (hq : ∀ x, q x = if x ∈ s then z⁻¹ * d x else 0) :
    MarkedBoundedNormalized (modelFrom p v m s) (withFailure (Convolution.law q) 0) := by
  refine ⟨z, hz, hm, ?_⟩
  intro f hf fb
  obtain ⟨hi,h,e⟩ := hM.test hs f hf fb
  have eq : (fun x => q x * f (.dirac x)) =
      fun x => z⁻¹ * (d x * probe s f x) := by
    funext x
    by_cases hx : x ∈ s <;> simp [hq, probe, hx, mul_assoc]
  have ih := hi.const_mul z⁻¹
  rw [← eq] at ih
  rw [e] at h
  change Value.mul (some z⁻¹)
    ((modelFrom p v m s).bind fun d => integrate d (fun y => some (f y))) =
    Value.add (partialIntegral volume (fun x => some (q x * f (.dirac x))))
      (some (0 * f .zero))
  rw [h, Convolution.partial_of_integrable ih, eq, integral_const_mul]
  simp [Value.add, Value.mul]

theorem normalized {a v m : ℝ} (ha : 0 < a) (hv : 0 < v) (c : Cut m) :
    MarkedBoundedNormalized (model a v m c.support)
      (withFailure (Convolution.law (posterior a v c)) 0) := by
  refine (exponential m ha hv).normalized c.measurable (c.pos (by unfold rate; positivity)) ?_ (fun _ => rfl)
  have h := ((exponential m ha hv).test c.measurable (fun _ => 1) measurable_const
      ⟨‖(1:ℝ)‖, fun _ => le_rfl⟩).2
  unfold massValue
  rw [h.1, h.2]
  simp only [probe, ← indicator_mul_right, mul_one, integral_indicator c.measurable, c.balance ha hv]

#qsym_check_axioms normalized

/- The following lemmas connect evaluated syntax with the kernels above.
Pointwise checks precede the analytic step, including the atom at t = 0. -/
open ConditionalVariance (draw)
theorem masked (a t : ℝ) {p : Option Bool} {q : Option ℝ}
    (hp : p = some (decide (0 ≤ t))) (hq : q = some (a * exp (-a*t))) :
    Value.mask p q = some (if 0 ≤ t then prior a t else 0) := by
  subst p q
  by_cases h : 0 ≤ t <;> simp [h, Value.mask, prior]

theorem observe (s : Set ℝ) (x : ℝ) {p : Option Bool} (hp : p = some (decide (x ∈ s))) :
    Binding.conditionalValue p (some (.dirac (.dirac x))) (some .zero) = some (accept s x) := by
  subst p
  by_cases h : x ∈ s <;> simp [h, accept, Binding.conditionalValue]

theorem observeFull (x : ℝ) : some (.dirac (.dirac x)) = some (accept univ x) := by
  simp [accept]

theorem choose (m w : ℝ) {u : Option ℝ} {p q : Option Bool} {k : ℝ → Option ℝ}
    (hu : u = some m) (hp : p = some (decide (0 ≤ w))) (hq : q = some (decide (w = 0)))
    (hk : 0 < w → ∀ z, k z = some (pdf m w z)) :
    Binding.conditionalValue p
      (bindValue (Binding.conditionalValue q (diracValue u) (weightValue (some k) lebesgueValue))
        (some fun y => some (.dirac (.dirac y)))) (some (.dirac .zero)) = draw m w := by
  subst u
  exact ConditionalVariance.choose m w p q k hp hq hk

theorem step (t m : ℝ) {v : ℝ} (hv : 0 < v) (s : Set ℝ)
    {p : Option (D (D ℝ))} {k : D ℝ → ℝ → Option (D (D ℝ))}
    (hp : p = draw m (v*t)) (hk : ∀ y x, k y x = some (accept s x)) :
    bindValue p (some fun y =>
      Binding.conditionalValue (Value.not (Value.nonzero (massValue (some y))))
        (some (.dirac .zero)) (bindValue (some y) (some (k y)))) =
      some (row v m s t) := by
  subst p
  have good (x : ℝ) : Value.not (Value.nonzero (massValue (some (.dirac x)))) = some false := by
    simp [massValue, integrate, Value.not, Value.nonzero]
  have bad : Value.not (Value.nonzero (massValue (some (.zero : D ℝ)))) = some true := by
    simp [massValue, integrate, Value.not, Value.nonzero]
  rcases lt_trichotomy t 0 with h|h|h
  · simp [draw, not_le.mpr (mul_neg_of_pos_of_neg hv h), row, h.ne, not_lt.mpr h.le,
      bindValue, bind, bad, Binding.conditionalValue]
  · subst t
    simp [draw, row, bindValue, bind, good, Binding.conditionalValue, hk]
  have ht := mul_pos hv h
  simp [draw, ht.le, ht.ne', row, h, bindValue, bind, Convolution.law, scaleValue,
    good, Binding.conditionalValue, hk]

theorem readPrior (p : ℝ → ℝ) (v m : ℝ) (s : Set ℝ) {w : ℝ → Option ℝ} {k : ℝ → Option (D (D ℝ))}
    (hw : ∀ t, w t = some (if 0 ≤ t then p t else 0))
    (hk : ∀ t, k t = some (row v m s t)) :
    bindValue (weightValue (some w) lebesgueValue) (some k) = modelFrom p v m s := by
  rw [Convolution.weight_law (p := fun t => if 0 ≤ t then p t else 0) hw]
  simp [bindValue, bind, Convolution.law, scaleValue, hk, modelFrom]

theorem read (a v m : ℝ) (c : Cut m) {w : ℝ → Option ℝ} {k : ℝ → Option (D (D ℝ))}
    (hw : ∀ t, w t = some (if 0 ≤ t then prior a t else 0))
    (hk : ∀ t, k t = some (row v m c.support t)) :
    bindValue (weightValue (some w) lebesgueValue) (some k) = model a v m c.support :=
  readPrior (prior a) v m c.support hw hk

section
open NullRows
variable {β : Type} {a b : Option (D (D β))} {w : Option ℝ}

theorem dropEmpty (hw : w = some 0) (h : a = b) :
    Agree markers (addValue a (scaleValue w zeroValue)) b := fun f hf => by
  subst w b
  show (addValue a (scaleValue (some 0) (some .zero))).bind (fun d => integrate d f) = _
  rw [integrate_addValue, integrate_scaleValue]
  change Value.add _ (some (0 * 0)) = _
  rw [zero_mul, Value.add_zero_right]

theorem dropPoint {u : Option β} {x : β} (hw : w = some 0) (hu : u = some x) (h : a = b) :
    Agree markers (addValue a (scaleValue w (diracValue (diracValue u)))) b := fun f hf => by
  subst w u b
  have none : (scaleValue (some 0) (some (.dirac (.dirac x)))).bind (fun d => integrate d f) = some 0 := by
    rcases hf with ⟨g, rfl⟩ | ⟨g, rfl⟩ <;> exact congrArg some (zero_mul _)
  show (addValue a (scaleValue (some 0) (some (.dirac (.dirac x))))).bind
    (fun d => integrate d f) = _
  rw [integrate_addValue, none, Value.add_zero_right]
end

#qsym_check_axioms read
#qsym_check_axioms step
end QSym.Distribution.Gaussian.ExponentialVariance
