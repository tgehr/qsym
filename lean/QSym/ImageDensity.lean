import QSym.DistributionBranch
import QSym.GaussianConvolution
import QSym.MarkedSpline

/-! Terminal change of density. A transport preserves the integral of every
total test, including the case where that integral does not exist. It cannot
be used to change the presentation inside an arbitrary program. -/
noncomputable section
namespace QSym.Distribution.ImageDensity
open MeasureTheory Set Filter GraphFibre Convolution

def pair (p t : ℝ → ℝ) :=
  partialIntegral volume (fun x => some (p x * t x))

def Transport (p f q : ℝ → ℝ) : Prop :=
  ∀ t : ℝ → ℝ, pair p (fun x => t (f x)) = pair q t

variable {p q r f g : ℝ → ℝ}

theorem Transport.comp (h : Transport p f q) (k : Transport q g r) :
    Transport p (fun x => g (f x)) r := fun t => (h (fun y => t (g y))).trans (k t)

theorem Transport.mass (h : Transport p f q) :
    massValue (law p) = massValue (law q) := h (fun _ => 1)

theorem Transport.unit (h : Transport p f q) (hp : massValue (law p) = some 1) :
    massValue (law q) = some 1 := h.mass.symm.trans hp

private theorem pair_ae {t u : ℝ → ℝ} (h : ∀ᵐ x, p x * t x = q x * u x) :
    pair p t = pair q u := by
  classical
  unfold pair partialIntegral
  simp only [Value.Defined, Option.some.injEq, exists_eq', true_and, forall_const, Option.getD_some]
  rw [integrable_congr h, integral_congr_ae h]

/-- Restrict to the differentiable branch. Exceptional points may be
discarded only for total tests and a source absolutely continuous in x. -/
theorem branch {s u : Set ℝ} {d : ℝ → ℝ}
    (hs : MeasurableSet s) (hu : MeasurableSet u)
    (hi : InjOn f s) (hd : ∀ x ∈ s, HasDerivAt f (d x) x)
    (image : f '' s = u) (off : ∀ᵐ x, x ∉ s → p x = 0)
    (outside : ∀ y ∉ u, q y = 0)
    (jac : ∀ x ∈ s, |d x| * q (f x) = p x) :
    Transport p f q := by
  classical
  intro t
  have restrict : pair p (fun x => t (f x)) = pair (s.indicator p) (fun x => t (f x)) := by
    apply pair_ae
    filter_upwards [off] with x hx
    by_cases h : x ∈ s <;> simp [h, hx]
  rw [restrict]
  unfold pair
  symm
  rw [← branchIntegral_eq_full hu _ (by intro y hy; simp [outside y hy]),
      ← image, branchIntegral_image hs hi (fun x hx => (hd x hx).hasDerivWithinAt),
      ← branchIntegral_eq_full hs _ (by intro x hx; simp [hx])]
  apply branchIntegral_congr hs
  intro x hx
  simp [hx, smul_eq_mul, ← mul_assoc, jac x hx]

def exponential (k : ℝ) (p : ℝ → ℝ) (y : ℝ) :=
  if 0 < y then |k * y|⁻¹ * p (Real.log y / k) else 0

theorem exp_mul (p : ℝ → ℝ) (k : ℝ) (hk : k ≠ 0) :
    Transport p (fun x => Real.exp (k*x)) (exponential k p) := by
  refine branch (d := fun x => Real.exp (k*x)*k) MeasurableSet.univ measurableSet_Ioi
    (fun x _ y _ h => mul_left_cancel₀ hk (Real.exp_injective h))
    (fun x _ => (hasDerivAt_id' x |>.const_mul k |>.exp).congr_deriv (by simp)) ?_
    (Eventually.of_forall (by simp)) (by intro y hy; exact if_neg hy) ?_
  · ext y
    constructor
    · rintro ⟨x, _, rfl⟩
      exact Real.exp_pos _
    · intro hy
      refine ⟨Real.log y / k, mem_univ _, ?_⟩
      dsimp only
      rw [mul_div_cancel₀ _ hk, Real.exp_log hy]
  · intro x _
    dsimp only
    rw [exponential, if_pos (Real.exp_pos _), Real.log_exp, mul_div_cancel_left₀ _ hk,
      mul_comm _ k, ← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr (mul_ne_zero hk (Real.exp_pos _).ne')), one_mul]

theorem exp (p : ℝ → ℝ) : Transport p Real.exp (exponential 1 p) := by
  simpa using exp_mul p 1 one_ne_zero

def logarithm (p : ℝ → ℝ) (y : ℝ) := Real.exp y * p (Real.exp y)

theorem log (p : ℝ → ℝ) (hp : ∀ x < 0, p x = 0) :
    Transport p Real.log (logarithm p) := by
  refine branch (d := fun x => x⁻¹) measurableSet_Ioi MeasurableSet.univ
    Real.strictMonoOn_log.injOn (fun x hx => Real.hasDerivAt_log (ne_of_gt hx)) ?_ ?_
    (by simp) ?_
  · exact Set.eq_univ_of_forall (fun y => ⟨Real.exp y, Real.exp_pos y, Real.log_exp _⟩)
  · filter_upwards [show ∀ᵐ x : ℝ, x ≠ 0 from by simp [ae_iff]] with x hx h
    exact hp x (lt_of_le_of_ne (not_lt.mp h) hx)
  · intro x hx
    have hx' : 0 < x := hx
    rw [logarithm, Real.exp_log hx', abs_of_pos (inv_pos.mpr hx'), ← mul_assoc, inv_mul_cancel₀ hx'.ne', one_mul]

theorem reflect (p : ℝ → ℝ) : Transport p (fun x => -x) (fun y => p (-y)) := by
  refine branch (d := fun _ => -1) MeasurableSet.univ MeasurableSet.univ
    (fun _ _ _ _ h => neg_injective h) (fun x _ => (hasDerivAt_id' x).neg) ?_
    (Eventually.of_forall (by simp)) (by simp) (by simp)
  exact Set.eq_univ_of_forall (fun x => ⟨-x, mem_univ _, neg_neg _⟩)

theorem weights {w : ℝ → Option ℝ} (h : ∀ x, w x = some (p x)) :
    TotalEq (weightValue (some w) lebesgueValue) (law p) := by
  rw [weight_law h]
  exact fun _ => rfl

theorem map {s : Option (D ℝ)} {k : ℝ → Option (D ℝ)}
    (hs : TotalEq s (law p)) (h : Transport p f q)
    (hk : ∀ x, k x = some (.dirac (f x))) :
    TotalEq (realBindValue s (some k)) (law q) := by
  intro t
  rw [realBind_total]
  have step : ((bindValue s (some k)).bind fun a => integrate a (fun y => some (t y))) =
      (s.bind fun a => integrate a (fun x => some (t (f x)))) := by
    cases s with
    | none => rfl
    | some a =>
      change ((bind a k).bind _) = _
      rw [integrate_bind]
      simp_rw [hk]
      rfl
  exact step.trans ((hs (fun x => t (f x))).trans (h t))

/-- All rows must have a defined marker, including off the support.
The successful payload may differ on a Lebesgue-null set. -/
theorem checkedAt (z : ℝ) {s : Option (D ℝ)} {k : ℝ → Option (D (D ℝ))}
    (hs : TotalEq s (law p)) (h : Transport p f q)
    (hk : ∀ x, ∃ v, k x = some (.dirac v))
    (good : ∀ x, x ≠ z → p x ≠ 0 → k x = some (.dirac (.dirac (f x)))) :
    MarkedBoundedEq (bindValue s (some k)) (withFailure (law q) 0) := by
  intro t _ _
  rw [Marks.with_failure_zero]
  choose v hv using hk
  have step : ((bindValue s (some k)).bind fun a => integrate a (fun y => some (t y))) =
      (s.bind fun a => integrate a (fun x => some (t (v x)))) := by
    cases s with
    | none => rfl
    | some a =>
      change ((bind a k).bind _) = _
      rw [integrate_bind]
      simp_rw [hv]
      rfl
  refine step.trans ((hs (fun x => t (v x))).trans (Eq.trans ?_ (h (fun y => t (.dirac y)))))
  apply pair_ae (p := p) (q := p) (t := fun x => t (v x))
  filter_upwards [show ∀ᵐ x : ℝ, x ≠ z from by simp [ae_iff]] with x hx
  by_cases hp : p x = 0
  · simp [hp]
  · have he := (hv x).symm.trans (good x hx hp)
    simp only [Option.some.injEq, Presentation.dirac.injEq] at he
    rw [he]


theorem checked {s : Option (D ℝ)} {k : ℝ → Option (D (D ℝ))}
    (hs : TotalEq s (law p)) (h : Transport p f q)
    (hk : ∀ x, ∃ v, k x = some (.dirac v))
    (good : ∀ x, x ≠ 0 → p x ≠ 0 → k x = some (.dirac (.dirac (f x)))) :
    MarkedBoundedEq (bindValue s (some k)) (withFailure (law q) 0) :=
  checkedAt 0 hs h hk good

theorem uniform_negative {a b : ℝ} (ha : 0 ≤ a) (x : ℝ) (hx : x < 0) :
    Uniform.pdf a b x = 0 :=
  indicator_of_not_mem (fun h : x ∈ Icc a b => not_le.mpr hx (ha.trans h.1)) _

theorem uniform_positive {a b x : ℝ} (ha : 0 ≤ a) (hx : x ≠ 0)
    (h : Uniform.pdf a b x ≠ 0) : 0 < x :=
  lt_of_le_of_ne (le_of_not_gt (fun hn => h (uniform_negative ha x hn))) (Ne.symm hx)

open scoped QSym.Readable

macro "qsym_image_box " r:term:max : tactic => `(tactic| (
  intro x
  by_cases l : (0 : ℝ) ≤ x <;> by_cases u : x ≤ ($r : ℝ) <;>
    simp (disch := positivity) [Functions.castQR, Functions.castZQ, Functions.castNZ,
      Functions.logR, Functions.expR, Function1.apply, Value.le, Value.and, Value.mask,
      Value.inv, Value.mul, l, u, Uniform.pdf, Set.indicator, Real.exp_neg] <;>
    norm_num at u ⊢ <;> (try simp_all [Value.mask]) <;>
    rw [mul_comm] at u <;> first | (simp [u]; exact mul_comm _ _) | simp [not_le.mpr u]
))

macro "qsym_image_eval" : tactic => `(tactic| (
  simp (disch := positivity) [Functions.castQR, Functions.castZQ, Functions.castNZ,
    Function1.apply, Function2.apply, Functions.expR, Functions.logR, Functions.powerR,
    Real.rpow_def_of_pos, Value.mul, Value.abs, Value.lt, Binding.conditionalValue,
    Binding.definedValue, Binding.guardValue, zeroValue] <;> try ring
))

macro "qsym_image_point" : tactic => `(tactic| (
  intro x
  try intro _ _
  qsym_image_eval
))

macro "qsym_image_rows" : tactic => `(tactic| (
  intro x
  qsym_image_eval
))

macro "qsym_image_log_rows" : tactic => `(tactic| (
  intro x
  by_cases h : 0 < x <;>
    norm_num [Functions.castQR, Functions.castZQ, Functions.castNZ, Function1.apply,
      Functions.logR, Value.lt, h, Binding.conditionalValue, zeroValue]
))

macro "qsym_image_log_value" : tactic => `(tactic| (
  intro x hn hp
  have h := uniform_positive (by norm_num) hn hp
  norm_num [Functions.castQR, Functions.castZQ, Functions.castNZ, Function1.apply,
    Functions.logR, Value.lt, h, Binding.conditionalValue, zeroValue]
))
/-- Folding an even density uses two half-lines. Multiplication by two
is reversible, so non-integrability of a test is preserved as well. -/
def folded (p : ℝ → ℝ) (y : ℝ) := if 0 < y then 2 * p y else 0

theorem fold (p : ℝ → ℝ) (even : ∀ x, p (-x) = p x) :
    Transport p abs (folded p) := by
  intro t
  let pos := fun x => if (0:ℝ) < x then p x else 0
  have first : pair p (fun x => t |x|) =
      Value.add (pair (fun x => pos (-x)) (fun x => t (-x))) (pair pos t) := by
    let g := fun x => some (p x * t |x|)
    have l : branchIntegral (Iio 0) g = pair (fun x => pos (-x)) (fun x => t (-x)) := by
      refine Eq.trans (branchIntegral_congr measurableSet_Iio (g := g)
        (k := fun x => some (pos (-x) * t (-x))) ?_) (branchIntegral_eq_full measurableSet_Iio _ ?_)
      · intro x hx
        have hn : x < 0 := hx
        simp [g, pos, even, hn, abs_of_neg hn]
      · intro x hx
        simp [pos, not_lt.mp (show ¬ x < 0 from hx)]
    have r : branchIntegral (Ici 0) g = pair pos t := by
      have restrict := branchIntegral_congr (s := Ici 0) measurableSet_Ici (g := g)
        (k := fun x => some (((Ici 0).indicator p) x * t x)) (by
          intro x hx
          simp [g, hx, abs_of_nonneg (show 0 ≤ x from hx)])
      rw [restrict, branchIntegral_eq_full measurableSet_Ici _ (by intro x hx; simp [hx])]
      apply pair_ae (p := (Ici 0).indicator p) (t := t)
      filter_upwards [show ∀ᵐ x : ℝ, x ≠ 0 from by simp [ae_iff]] with x hx
      simp [pos, indicator, le_iff_lt_or_eq, Ne.symm hx]
    rw [← l, ← r, ← branchIntegral_union (s := Iio 0) (r := Ici 0)
      (Disjoint.aedisjoint (Set.disjoint_left.mpr (fun x hl hr => (not_lt_of_ge (show (0 : ℝ) ≤ x from hr)) (show x < 0 from hl)))) measurableSet_Ici.nullMeasurableSet,
      Iio_union_Ici, branchIntegral_univ]
    rfl
  have neg := reflect (fun x => pos (-x)) t
  simp only [neg_neg] at neg
  rw [first, neg]
  have two : pair (folded p) t = Value.mul (some 2) (pair pos t) := by
    unfold pair
    rw [← partialIntegral_scale_nonzero volume 2 (by norm_num)]
    apply congrArg (partialIntegral volume)
    funext x
    by_cases hx : 0 < x <;> simp [pos, folded, hx, Value.mul, mul_assoc]
  rw [two]
  cases pair pos t <;> simp [Value.add, Value.mul, two_mul]

def squared (c : ℝ) (p : ℝ → ℝ) (y : ℝ) :=
  if 0 < y then (Real.sqrt (c*y))⁻¹ * p (Real.sqrt (y/c)) else 0

theorem square (p : ℝ → ℝ) (even : ∀ x, p (-x) = p x) (c : ℝ) (hc : 0 < c) :
    Transport p (fun x => c*x^2) (squared c p) := by
  have step : Transport (folded p) (fun x => c*x^2) (squared c p) := by
    have root (x : ℝ) (hx : x ∈ Ioi (0:ℝ)) : Real.sqrt (c*x^2/c) = x := by
      rw [mul_div_cancel_left₀ _ hc.ne', Real.sqrt_sq (le_of_lt hx)]
    refine branch (s := Ioi 0) (u := Ioi 0) (d := fun x => c*(2*x))
      measurableSet_Ioi measurableSet_Ioi ?_ ?_ ?_ ?_ (fun _ hy => if_neg hy) ?_
    · intro x hx y hy e
      dsimp only at e
      rw [← root x hx, e, root y hy]
    · intro x _
      simpa using (((hasDerivAt_id' x).pow 2).const_mul c)
    · ext y
      constructor
      · rintro ⟨x,hx,rfl⟩
        have : 0 < x := hx
        exact mul_pos hc (pow_pos this _)
      · intro hy
        have h : 0 < y / c := div_pos hy hc
        refine ⟨Real.sqrt (y/c), Real.sqrt_pos.mpr h, ?_⟩
        dsimp only
        rw [Real.sq_sqrt h.le, mul_div_cancel₀ _ hc.ne']
    · exact Eventually.of_forall (fun x hx => if_neg hx)
    · intro x hx
      have h : 0 < x := hx
      dsimp only
      rw [squared, if_pos (mul_pos hc (pow_pos h _)), root x hx,
        show c * (c*x^2) = (c*x)^2 by ring, Real.sqrt_sq (by positivity),
        folded, if_pos h, abs_of_pos (by positivity)]
      field_simp
      ring
  simpa only [sq_abs] using (fold p even).comp step

theorem gaussian_even (v : ℝ) (x : ℝ) :
    Gaussian.pdf 0 v (-x) = Gaussian.pdf 0 v x := by simp [Gaussian.pdf]

/-- A normalized monomial times a decaying exponential. The value at the
origin is specified by the actual input mask. -/
def erlang (n : ℕ) (b : ℝ) (closed : Bool) : ℝ → ℝ :=
  (if closed then Ici 0 else Ioi 0).indicator
    (fun x => b / (n.factorial : ℝ) * (Real.exp (-(b*x)) * (b*x)^n))

theorem erlang_mass (n : ℕ) {b : ℝ} (closed : Bool) (hb : 0 < b) :
    massValue (law (erlang n b closed)) = some 1 := by
  have g : (∫ x : ℝ in Ioi 0, Real.exp (-x) * x^n) = (n.factorial : ℝ) := by
    simpa only [add_sub_cancel_right, Real.rpow_natCast] using
      (Real.Gamma_eq_integral (show 0 < (n : ℝ) + 1 by positivity)).symm.trans
        (Real.Gamma_nat_eq_factorial n)
  have m : (∫ x, erlang n b closed x) = 1 := by
    unfold erlang
    cases closed
    case' false => rw [if_neg (by decide), integral_indicator measurableSet_Ioi]
    case' true => rw [if_pos rfl, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
    all_goals
      rw [integral_const_mul,
        integral_comp_mul_left_Ioi (fun x => Real.exp (-x) * x^n) 0 hb,
        mul_zero, smul_eq_mul, g]
      have hf : (n.factorial : ℝ) ≠ 0 := by positivity
      field_simp
  have hi : Integrable (erlang n b closed) := by
    by_contra h
    exact zero_ne_one ((integral_undef h).symm.trans m)
  change partialIntegral volume (fun x => some (erlang n b closed x * 1)) = some 1
  simp only [mul_one]
  rw [partial_of_integrable hi, m]

macro "qsym_erlang_weight" : tactic => `(tactic| (
  intro x
  by_cases h : 0 ≤ x <;> by_cases u : 0 < x <;>
    norm_num [erlang, Set.indicator, Nat.factorial, Functions.castQR, Functions.castZQ,
      Functions.castNZ, Function1.apply, Functions.expR, Value.mul, Value.le, Value.lt,
      Value.mask, h, u] <;> ring_nf
))

/-- Remove neutral outer branches only after checking their value on
every total probe. Zero scaling alone cannot establish that obligation. -/
theorem marked_add {s z t : Option (D (D ℝ))}
    (hz : ∀ f : D ℝ → ℝ, (z.bind fun d => integrate d (fun x => some (f x))) = some 0)
    (h : MarkedBoundedEq s t) : MarkedBoundedEq (addValue s z) t := by
  intro f hf hb
  rw [integrate_addValue, hz, Value.add_zero_right]
  exact h f hf hb

theorem marked_one {s t : Option (D (D ℝ))} (h : MarkedBoundedEq s t) :
    MarkedBoundedEq (scaleValue (some 1) s) t := by
  intro f hf hb
  rw [integrate_scaleValue, Value.mul_one_left]
  exact h f hf hb

macro "qsym_image_neutral" : tactic => `(tactic| (
  try simp only [Rat.cast_one, Rat.cast_zero, Int.cast_zero, Int.cast_one, zeroValue, Option.map_some]
  repeat' first
    | refine marked_add (by
        intro f
        norm_num [integrate_scaleValue, integrate, Value.mul, Functions.castQR,
          Functions.castZQ, Functions.castNZ, Function1.apply]) ?_
    | apply marked_one
))

#qsym_check_axioms erlang_mass
#qsym_check_axioms marked_add
#qsym_check_axioms marked_one

/-- A checked continuation need only be defined on legal markers. The
failure marker is legal even if its probability is zero. The equality is
for total tests on these rows, so it can be used under another such bind. -/
def Through {α : Type} (valid : α → Prop) (point : ℝ → α) (s : Option (D α)) (p : ℝ → ℝ) :=
  ∀ t : α → Option ℝ, (∀ x, valid x → ∃ r, t x = some r) →
    (s.bind fun d => integrate d t) = pair p (fun x => (t (point x)).getD 0)

def marker (d : D ℝ) : Prop := d = .zero ∨ ∃ y, d = .dirac y

theorem start {s : Option (D ℝ)} (h : TotalEq s (law p)) : Through (fun _ => True) id s p := by
  intro t ht
  choose v hv using fun x => ht x trivial
  rw [show t = (fun x => some (v x)) from funext hv]
  exact h v

theorem next {α : Type} {valid : α → Prop} {point : ℝ → α}
    {s : Option (D α)} {k : α → Option (D (D ℝ))}
    (hs : Through valid point s p) (h : Transport p f q)
    (hk : ∀ x, valid x → ∃ d, k x = some (.dirac d) ∧ marker d)
    (good : ∀ x, x ≠ 0 → p x ≠ 0 → k (point x) = some (.dirac (.dirac (f x)))) :
    Through marker .dirac (bindValue s (some k)) q := by
  intro t ht
  let v (x : α) := (k x).bind fun d => integrate d t
  have live : ∀ x, valid x → ∃ r, v x = some r := by
    intro x hx
    obtain ⟨d,hd,ok⟩ := hk x hx
    unfold v
    rw [hd]
    exact ht d ok
  have step : ((bindValue s (some k)).bind fun d => integrate d t) =
      (s.bind fun d => integrate d v) := by
    cases s with
    | none => rfl
    | some d => exact integrate_bind d k t
  rw [step, hs v live]
  refine Eq.trans ?_ (h (fun x => (t (.dirac x)).getD 0))
  apply pair_ae
  filter_upwards [show ∀ᵐ x : ℝ, x ≠ 0 from by simp [ae_iff]] with x hx
  by_cases hp : p x = 0
  · simp [hp]
  · unfold v
    rw [good x hx hp]
    rfl

theorem finish {s : Option (D (D ℝ))} (h : Through marker .dirac s p) :
    MarkedBoundedEq s (withFailure (law p) 0) := by
  intro f _ _
  rw [Marks.with_failure_zero]
  exact h (fun x => some (f x)) fun _ _ => ⟨_,rfl⟩

theorem log_negative (p : ℝ → ℝ) (hp : ∀ x < 1, p x = 0) :
    ∀ y < 0, logarithm p y = 0 := by
  intro y hy
  simp [logarithm, hp _ (Real.exp_lt_one_iff.mpr hy)]

theorem uniform_below_one {l h : ℝ} (hl : 1 ≤ l) (x : ℝ) (hx : x < 1) :
    Uniform.pdf l h x = 0 :=
  indicator_of_not_mem (fun hu : x ∈ Icc l h => not_le.mpr hx (hl.trans hu.1)) _

theorem positive_input {p : ℝ → ℝ} (h : ∀ x < 0, p x = 0)
    {x : ℝ} (hn : x ≠ 0) (hp : p x ≠ 0) : 0 < x :=
  lt_of_le_of_ne (le_of_not_gt fun hx => hp (h x hx)) hn.symm

macro "qsym_image_marker" : tactic => `(tactic| (
  norm_num [Functions.castQR, Functions.castZQ, Functions.castNZ, Function1.apply,
    Functions.logR, Value.lt, Binding.conditionalValue, Value.nonzero, Value.not,
    zeroValue, massValue, integrate, bindValue, Distribution.bind, marker] <;>
    split_ifs <;> simp [marker]
))

macro "qsym_image_next " h:term:max : tactic => `(tactic| (
  intro x hn hp
  have hx := positive_input $h hn hp
  norm_num [Functions.castQR, Functions.castZQ, Functions.castNZ, Function1.apply,
    Functions.logR, Value.lt, Binding.conditionalValue, Value.nonzero, Value.not,
    zeroValue, massValue, integrate, bindValue, Distribution.bind, id, hx]
))

theorem erlang_negative (n : ℕ) (b : ℝ) (closed : Bool) :
    ∀ x < 0, erlang n b closed x = 0 := by
  intro x hx
  cases closed <;> simp [erlang, Set.indicator, not_le.mpr hx, not_lt.mpr hx.le]

-- An earlier check may be inlined into the enclosing continuation. Its
-- payload needs to be total on *every* input, including a rejected one.
macro "qsym_image_inline_eval" : tactic => `(tactic| (
  norm_num [Functions.castQR, Functions.castZQ, Functions.castNZ, Function1.apply,
    Functions.logR, Value.lt, Binding.conditionalValue, Value.nonzero, Value.not,
    Binding.guardValue, Binding.definedValue, zeroValue, massValue,
    integrate, bindValue, Distribution.bind, *] <;> split_ifs <;> simp_all
))

macro "qsym_image_inline_rows" : tactic => `(tactic| (
  intro x
  by_cases h : 0 < x <;> qsym_image_inline_eval
))

macro "qsym_image_inline_point" : tactic => `(tactic| (
  intro x hn hp
  have h₁ : 1 < x :=
    lt_of_le_of_ne (le_of_not_gt fun h => hp (uniform_below_one (by norm_num) _ h)) hn.symm
  have h : 0 < x := zero_lt_one.trans h₁
  have h' : 0 < Real.log x := Real.log_pos h₁
  qsym_image_inline_eval
))

macro "qsym_image_mapped" : tactic => `(tactic| (
  intro x
  simp (disch := positivity) [Functions.castQR, Functions.castZQ, Functions.castNZ,
    Function1.apply, Function2.apply, Functions.expR, Functions.powerR,
    Real.rpow_def_of_pos, Value.mul, Binding.definedValue, Binding.guardValue,
    GraphFibre.realBindValue, GraphFibre.realBind] <;> ring_nf
))

#qsym_check_axioms start
#qsym_check_axioms next
#qsym_check_axioms finish
#qsym_check_axioms log_negative

#qsym_check_axioms fold
#qsym_check_axioms square
#qsym_check_axioms map
#qsym_check_axioms checked
#qsym_check_axioms exp_mul
#qsym_check_axioms log

end QSym.Distribution.ImageDensity
