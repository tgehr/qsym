import QSym.DistributionErrorIntegral
import QSym.DistributionBounds

/-! The error function in front of its own Gaussian.

The square of the error function has the derivative
`2·erf(u)·2/√π·exp(-u²)·u'`. So at a phase `u = k₀ + k₁·x` the product
`erf(u)·exp(c - u²)` has the antiderivative `√π/(4·k₁)·exp(c)·erf(u)²`, and
with the complement of the error function the same negated. The exponent is
read as a quadratic `e₀ + e₁·x + e₂·x²` of its own: it is `c - u²` where
`e₂ = -k₁²` and `e₁ = -2·k₁·k₀`, and then `c` is its value at the vertex,
`e₀ - e₁²/(4·e₂)`. The curvature `e₂` is a negative number, so the slope
`k₁` is one of the two roots of `-e₂` and cannot vanish.

The integrand is a bounded function times a Gaussian, so it is integrable
beyond every bound, and its integral there is the difference of the
antiderivative and its limit. The function tends to `1` and `-1` at the two
ends of its argument and its complement to `0` and `2`; which end of the
axis is which end of the argument is the sign of the slope, `k₁/√(-e₂)`. -/

noncomputable section
namespace QSym.Distribution.StepSource
open MeasureTheory Set Filter Topology

/-- The error function is odd. -/
theorem erf_neg (x : ℝ) : Functions.erfR.value (-x) = -Functions.erfR.value x := by
  have h : ∫ t in (0 : ℝ)..-x, Real.exp (-t ^ 2) = -∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2) := by
    have hc := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := x)
      fun t : ℝ => Real.exp (-t ^ 2)
    simp only [neg_sq, neg_zero] at hc
    rw [intervalIntegral.integral_symm, hc]
  show 2 / √Real.pi * ∫ t in (0 : ℝ)..-x, Real.exp (-t ^ 2) =
    -(2 / √Real.pi * ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2))
  rw [h]
  ring

theorem erf_tendsto_atTop : Tendsto Functions.erfR.value atTop (𝓝 1) := by
  have h := erfc_tendsto_atTop.const_sub 1
  rw [sub_zero] at h
  refine h.congr fun x => ?_
  show 1 - (1 - Functions.erfR.value x) = Functions.erfR.value x
  ring

theorem erf_tendsto_atBot : Tendsto Functions.erfR.value atBot (𝓝 (-1)) := by
  have h := (erf_tendsto_atTop.comp tendsto_neg_atBot_atTop).neg
  refine h.congr fun x => ?_
  show -Functions.erfR.value (-x) = Functions.erfR.value x
  rw [erf_neg, neg_neg]

theorem erfc_tendsto_atBot : Tendsto Functions.erfcR.value atBot (𝓝 2) := by
  have h := erf_tendsto_atBot.const_sub 1
  have e : (1 : ℝ) - -1 = 2 := by norm_num
  rw [e] at h
  exact h

private theorem erf_monotone : Monotone Functions.erfR.value :=
  monotone_of_deriv_nonneg (fun x => (erf_hasDerivAt x).differentiableAt) fun x => by
    rw [(erf_hasDerivAt x).deriv]
    positivity

theorem erf_abs_le (x : ℝ) : |Functions.erfR.value x| ≤ 1 :=
  abs_le.2 ⟨erf_monotone.le_of_tendsto erf_tendsto_atBot x,
    erf_monotone.ge_of_tendsto erf_tendsto_atTop x⟩

theorem erfc_abs_le (x : ℝ) : |Functions.erfcR.value x| ≤ 2 := by
  have h := abs_le.1 (erf_abs_le x)
  show |1 - Functions.erfR.value x| ≤ 2
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

/-- The error function, or its complement. -/
def errValue (complement : Bool) : ℝ → ℝ :=
  if complement then Functions.erfcR.value else Functions.erfR.value

def errApply (complement : Bool) : Option ℝ → Option ℝ :=
  if complement then Functions.erfcR.apply else Functions.erfR.apply

/-- The sign of its derivative. -/
def errSign (complement : Bool) : ℝ := if complement then -1 else 1

theorem errApply_some (complement : Bool) (y : ℝ) :
    errApply complement (some y) = some (errValue complement y) := by
  cases complement
  · exact erf_apply y
  · exact erfc_apply y

theorem errApply_none (complement : Bool) : errApply complement none = none := by
  cases complement <;> rfl

theorem errValue_hasDerivAt (complement : Bool) (y : ℝ) :
    HasDerivAt (errValue complement)
      (errSign complement * (2 / √Real.pi * Real.exp (-y ^ 2))) y := by
  cases complement
  · simpa [errValue, errSign] using erf_hasDerivAt y
  · simpa [errValue, errSign] using erfc_hasDerivAt y

theorem errValue_continuous (complement : Bool) : Continuous (errValue complement) :=
  continuous_iff_continuousAt.2 fun y => (errValue_hasDerivAt complement y).continuousAt

theorem errValue_abs_le (complement : Bool) (y : ℝ) : |errValue complement y| ≤ 2 := by
  cases complement
  · exact (erf_abs_le y).trans one_le_two
  · exact erfc_abs_le y

theorem errSign_sq (complement : Bool) : errSign complement * errSign complement = 1 := by
  cases complement <;> simp [errSign]

/-- The limit of the function at the upper end of the axis, with `s` the sign
of the slope of the phase, and at the lower end: `c₀ + c₁·s`. -/
def errEnd (complement up : Bool) (s : ℝ) : ℝ :=
  (if complement then 1 else 0) + (if complement = up then -1 else 1) * s

theorem errValue_phase_tendsto (complement up : Bool) (k0 : ℝ) {k1 : ℝ} (hk : k1 ≠ 0) :
    Tendsto (fun x : ℝ => errValue complement (k0 + k1 * x)) (if up then atTop else atBot)
      (𝓝 (errEnd complement up (k1 / |k1|))) := by
  have top : Tendsto (errValue complement) atTop (𝓝 (if complement then 0 else 1)) := by
    cases complement
    · exact erf_tendsto_atTop
    · exact erfc_tendsto_atTop
  have bot : Tendsto (errValue complement) atBot (𝓝 (if complement then 2 else -1)) := by
    cases complement
    · exact erf_tendsto_atBot
    · exact erfc_tendsto_atBot
  rcases lt_or_gt_of_ne hk with hneg | hpos
  · have hs : k1 / |k1| = -1 := by
      rw [abs_of_neg hneg, div_neg, div_self hk]
    rw [hs]
    cases up
    · have hu : Tendsto (fun x : ℝ => k0 + k1 * x) atBot atTop :=
        tendsto_atTop_add_const_left _ k0 (tendsto_id.const_mul_atBot_of_neg hneg)
      have hv : errEnd complement false (-1) = if complement then 0 else 1 := by
        cases complement <;> norm_num [errEnd]
      rw [hv]
      exact top.comp hu
    · have hu : Tendsto (fun x : ℝ => k0 + k1 * x) atTop atBot :=
        tendsto_atBot_add_const_left _ k0 (tendsto_id.const_mul_atTop_of_neg hneg)
      have hv : errEnd complement true (-1) = if complement then 2 else -1 := by
        cases complement <;> norm_num [errEnd]
      rw [hv]
      exact bot.comp hu
  · have hs : k1 / |k1| = 1 := by
      rw [abs_of_pos hpos, div_self hk]
    rw [hs]
    cases up
    · have hu : Tendsto (fun x : ℝ => k0 + k1 * x) atBot atBot :=
        tendsto_atBot_add_const_left _ k0 (tendsto_id.const_mul_atBot hpos)
      have hv : errEnd complement false 1 = if complement then 2 else -1 := by
        cases complement <;> norm_num [errEnd]
      rw [hv]
      exact bot.comp hu
    · have hu : Tendsto (fun x : ℝ => k0 + k1 * x) atTop atTop :=
        tendsto_atTop_add_const_left _ k0 (tendsto_id.const_mul_atTop hpos)
      have hv : errEnd complement true 1 = if complement then 0 else 1 := by
        cases complement <;> norm_num [errEnd]
      rw [hv]
      exact top.comp hu

/-- The checks of the rational coefficients: the curvature is negative, `σ`
is its negation, `γ` is `1/(4·σ)`, and `quarter` a quarter of the sign of the
derivative. -/
def errGaussCheck (complement : Bool) (q2 σ γ quarter : ℚ) : Bool :=
  decide (q2 < 0) && decide (σ = -q2) && decide (γ * (4 * σ) = 1) &&
    decide (quarter * 4 = if complement then -1 else 1)

/-- The literals of a limit: `c₀ + c₁·s`. -/
def errEndCheck (complement up : Bool) (c0 c1 : ℚ) : Bool :=
  decide (c0 = if complement then 1 else 0) && decide (c1 = if complement = up then -1 else 1)

/-- The square of the slope of the phase is the negated curvature. -/
def SlopeSquare (k1 : Option ℝ) (σ : ℚ) : Prop := ∀ b : ℝ, k1 = some b → b * b = σ

theorem SlopeSquare.of_refines {k1 s : Option ℝ} {σ : ℚ}
    (h : Value.Refines (Value.mul k1 k1) s) (hs : s = some (Numeric.denote (s := .real) σ)) :
    SlopeSquare k1 σ := fun b hb => by
  subst hb hs
  have := h (b * b) rfl
  have e : (σ : ℝ) = b * b := by simpa [Numeric.denote] using this
  exact e.symm

/-- The linear coefficient of the exponent is that of the negated square of
the phase. -/
def SameVertex (e1 k1 k0 : Option ℝ) : Prop :=
  ∀ β b c : ℝ, e1 = some β → k1 = some b → k0 = some c → β + 2 * (b * c) = 0

theorem SameVertex.of_refines {e1 k1 k0 z : Option ℝ}
    (h : Value.Refines (Value.add e1 (Value.add (Value.mul k1 k0) (Value.mul k1 k0))) z)
    (hz : z = some (Numeric.denote (s := .real) (0 : ℚ))) : SameVertex e1 k1 k0 :=
  fun β b c h1 hb hc => by
    subst h1 hb hc hz
    have := h (β + (b * c + b * c)) rfl
    have e : (0 : ℝ) = β + (b * c + b * c) := by simpa [Numeric.denote] using this
    linarith

/-- Without a linear coefficient in the exponent and without a constant in
the phase. -/
theorem SameVertex.central {e1 k1 k0 : Option ℝ}
    (h1 : e1 = some (Numeric.denote (s := .real) (0 : ℚ)))
    (h0 : k0 = some (Numeric.denote (s := .real) (0 : ℚ))) : SameVertex e1 k1 k0 :=
  fun β b c hβ _ hc => by
    rw [h1] at hβ
    rw [h0] at hc
    have e1' : β = 0 := by simpa [Numeric.denote] using (Option.some.inj hβ).symm
    have e0' : c = 0 := by simpa [Numeric.denote] using (Option.some.inj hc).symm
    rw [e1', e0']
    ring

/-- What the checks say of real coefficients: the slope does not vanish, the
exponential of the quadratic is that of the value at the vertex times the
bell of the phase, and the root of the negated curvature is the absolute
value of the slope. -/
private theorem err_facts {complement : Bool} {q2 σ γ quarter : ℚ}
    (hc : errGaussCheck complement q2 σ γ quarter = true) {κ0 κ1 β : ℝ}
    (hs : κ1 * κ1 = σ) (hw : β + 2 * (κ1 * κ0) = 0) (α : ℝ) :
    (q2 : ℝ) < 0 ∧ κ1 ≠ 0 ∧ √(σ : ℝ) = |κ1| ∧ (quarter : ℝ) * 4 = errSign complement ∧
      ∀ x : ℝ, Real.exp (α + γ * (β * β)) * Real.exp (-(κ0 + κ1 * x) ^ 2) =
        Real.exp (α + β * x + q2 * x ^ 2) := by
  simp only [errGaussCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hq, hσ⟩, hγ⟩, hquarter⟩ := hc
  have hqR : (q2 : ℝ) < 0 := by exact_mod_cast hq
  have hσR : (σ : ℝ) = -q2 := by exact_mod_cast hσ
  have hγR : (γ : ℝ) * (4 * σ) = 1 := by exact_mod_cast hγ
  have hpos : (0 : ℝ) < σ := by linarith
  have hk : κ1 ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hs
    linarith
  refine ⟨hqR, hk, ?_, ?_, fun x => ?_⟩
  · rw [← hs, Real.sqrt_mul_self_eq_abs]
  · cases complement
    · have h : quarter * 4 = 1 := by simpa using hquarter
      have hR : (quarter : ℝ) * 4 = 1 := by exact_mod_cast h
      simpa [errSign] using hR
    · have h : quarter * 4 = -1 := by simpa using hquarter
      have hR : (quarter : ℝ) * 4 = -1 := by exact_mod_cast h
      simpa [errSign] using hR
  · rw [← Real.exp_add]
    congr 1
    have hβ : β = -(2 * (κ1 * κ0)) := by linarith
    have hvertex : (γ : ℝ) * (β * β) = κ0 * κ0 := by
      rw [hβ]
      linear_combination (κ0 * κ0) * hγR + (4 * γ * (κ0 * κ0)) * hs
    rw [hvertex, hβ]
    have hq' : (q2 : ℝ) = -(κ1 * κ1) := by linarith
    rw [hq']
    ring

/-- The antiderivative: the constant times the square of the function at the
phase. -/
private theorem errSquare_hasDerivAt {complement : Bool} {κ0 κ1 α β X κ : ℝ} {q : ℝ}
    (hk : κ1 ≠ 0) (hκ : κ * 4 = errSign complement)
    (hX : ∀ x : ℝ, X * Real.exp (-(κ0 + κ1 * x) ^ 2) = Real.exp (α + β * x + q * x ^ 2)) (x : ℝ) :
    HasDerivAt (fun t : ℝ => κ * √Real.pi * κ1⁻¹ * X *
        (errValue complement (κ0 + κ1 * t) * errValue complement (κ0 + κ1 * t)))
      (errValue complement (κ0 + κ1 * x) * Real.exp (α + β * x + q * x ^ 2)) x := by
  have hu : HasDerivAt (fun t : ℝ => κ0 + κ1 * t) κ1 x := by
    simpa using ((hasDerivAt_id x).const_mul κ1).const_add κ0
  have he : HasDerivAt (fun t : ℝ => errValue complement (κ0 + κ1 * t))
      (errSign complement * (2 / √Real.pi * Real.exp (-(κ0 + κ1 * x) ^ 2)) * κ1) x :=
    (errValue_hasDerivAt complement (κ0 + κ1 * x)).comp x hu
  have hF := (he.mul he).const_mul (κ * √Real.pi * κ1⁻¹ * X)
  refine hF.congr_deriv ?_
  have hP : √Real.pi * (√Real.pi)⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hi : κ1⁻¹ * κ1 = 1 := inv_mul_cancel₀ hk
  have hs := errSign_sq complement
  have hx := hX x
  rw [div_eq_mul_inv]
  generalize errValue complement (κ0 + κ1 * x) = e at *
  generalize Real.exp (-(κ0 + κ1 * x) ^ 2) = Y at *
  generalize Real.exp (α + β * x + q * x ^ 2) = Z at *
  generalize errSign complement = s at *
  generalize √Real.pi = P at *
  generalize κ1⁻¹ = i at *
  linear_combination (e * s * P * P⁻¹ * i * κ1 * X * Y) * hκ +
    (e * P * P⁻¹ * i * κ1 * X * Y) * hs + (e * i * κ1 * X * Y) * hP + (e * X * Y) * hi + e * hx

/-- The integrand is a bounded function times a Gaussian. -/
private theorem err_integrable (complement : Bool) (κ0 κ1 α β : ℝ) {q : ℝ} (hq : q < 0) :
    Integrable fun x : ℝ => errValue complement (κ0 + κ1 * x) * Real.exp (α + β * x + q * x ^ 2) := by
  have hc : Continuous fun x : ℝ => errValue complement (κ0 + κ1 * x) :=
    (errValue_continuous complement).comp (by fun_prop)
  exact (gaussian_integrable α β q hq).bdd_mul hc.aestronglyMeasurable
    ⟨2, fun x => by rw [Real.norm_eq_abs]; exact errValue_abs_le complement _⟩

private theorem err_continuous (complement : Bool) (κ0 κ1 α β q : ℝ) :
    Continuous fun x : ℝ => errValue complement (κ0 + κ1 * x) * Real.exp (α + β * x + q * x ^ 2) :=
  ((errValue_continuous complement).comp (by fun_prop)).mul
    (Real.continuous_exp.comp (by fun_prop))

/-- A product of factors that do not mention the axis, of the function at a
phase and of the exponential of an exponent, in any order: the scale of the
factors, and which of the two others are there. -/
structure ErrShape (err : Option ℝ → Option ℝ) (φ E : ℝ → Option ℝ) (v : ℝ → Option ℝ)
    (S : Option (Option ℝ)) (he hx : Bool) : Prop where
  equation : ∀ x, v x = scaleBy S (Value.mul (if he then err (φ x) else some 1)
    (if hx then Functions.expR.apply (E x) else some 1))

theorem ErrShape.error (err : Option ℝ → Option ℝ) (φ E : ℝ → Option ℝ) :
    ErrShape err φ E (fun x => err (φ x)) none true false :=
  ⟨fun x => by simp [scaleBy, Value.mul_one_right]⟩

theorem ErrShape.exponential (err : Option ℝ → Option ℝ) (φ E : ℝ → Option ℝ) :
    ErrShape err φ E (fun x => Functions.expR.apply (E x)) none false true :=
  ⟨fun x => by simp [scaleBy, Value.mul_one_left]⟩

theorem ErrShape.factor (err : Option ℝ → Option ℝ) (φ E : ℝ → Option ℝ) (c : Option ℝ) :
    ErrShape err φ E (fun _ => c) (some c) false false :=
  ⟨fun _ => by cases c <;> simp [scaleBy, Value.mul]⟩

theorem ErrShape.mul {err : Option ℝ → Option ℝ} {φ E v w : ℝ → Option ℝ}
    {S T : Option (Option ℝ)} {a b a' b' : Bool} (hv : ErrShape err φ E v S a b)
    (hw : ErrShape err φ E w T a' b') (ha : (a && a') = false) (hb : (b && b') = false) :
    ErrShape err φ E (fun x => Value.mul (v x) (w x)) (joinScale S T) (a || a') (b || b') := by
  refine ⟨fun x => ?_⟩
  show Value.mul (v x) (w x) = _
  rw [hv.equation, hw.equation]
  generalize err (φ x) = A
  generalize Functions.expR.apply (E x) = B
  cases a <;> cases a' <;> first | (simp at ha; done) | skip
  all_goals cases b <;> cases b' <;> first | (simp at hb; done) | skip
  all_goals
    rcases S with _ | _ | s <;> rcases T with _ | _ | t <;> cases A <;> cases B <;>
      simp [scaleBy, joinScale, Value.mul, mul_comm, mul_left_comm]

/-- The value below the mask: undefined everywhere where the scale or a
coefficient is, and the function times the exponential under the scale
otherwise. -/
private theorem errShape_value {complement : Bool} {φ E v : ℝ → Option ℝ}
    {S : Option (Option ℝ)} {k0 k1 e0 e1 e2 : Option ℝ} {q2 : ℚ}
    (hv : ErrShape (errApply complement) φ E v S true true)
    (hφ : Quadratic φ (some k0) (some k1) none) (hE : Quadratic E (some e0) (some e1) (some e2))
    (h2 : e2 = some (Numeric.denote (s := .real) q2)) :
    ((S = some none ∨ k0 = none ∨ k1 = none ∨ e0 = none ∨ e1 = none) → ∀ x, v x = none) ∧
      ∀ κ0 κ1 α β : ℝ, k0 = some κ0 → k1 = some κ1 → e0 = some α → e1 = some β →
        ∀ x, v x = scaleBy S (some (errValue complement (κ0 + κ1 * x) *
          Real.exp (α + β * x + q2 * x ^ 2))) := by
  have hvx : ∀ x, v x = scaleBy S (Value.mul (errApply complement (φ x))
      (Functions.expR.apply (E x))) := fun x => hv.equation x
  have hnone : scaleBy S none = none := by
    rcases S with _ | _ | s <;> rfl
  refine ⟨fun hm x => ?_, fun κ0 κ1 α β h0 h1 h3 h4 x => ?_⟩
  · rw [hvx]
    rcases hm with rfl | rfl | rfl | hm
    · rfl
    · have : φ x = none := by rw [hφ.equation]; simp [coefValue, Value.add]
      rw [this, errApply_none]
      exact hnone
    · have : φ x = none := by rw [hφ.equation]; cases k0 <;> simp [coefValue, Value.add, Value.mul]
      rw [this, errApply_none]
      exact hnone
    · have : E x = none := hE.missing (hm.elim Or.inl fun h => Or.inr (Or.inl h)) x
      rw [this]
      cases errApply complement (φ x) <;> exact hnone
  · subst h0 h1 h3 h4 h2
    have hφx : φ x = some (κ0 + κ1 * x) := by
      rw [hφ.equation]
      simp [coefValue, Value.add, Value.mul]
    have hEx : E x = some (α + β * x + q2 * x ^ 2) := by
      rw [hE.equation]
      simp [coefValue, Value.add, Value.mul, Numeric.denote]
      ring
    rw [hvx, hφx, hEx, errApply_some]
    simp [Value.mul, Function1.apply, Functions.expR]

/-- The constant in front of the square of the function:
`q·√π·k₁⁻¹·exp(e₀ + g·(e₁·e₁))`. -/
noncomputable def errConstant (e0 e1 k1 q g pi : Option ℝ) : Option ℝ :=
  Value.mul (Value.mul (Value.mul q (Functions.sqrtR.apply pi)) (Value.inv k1))
    (Functions.expR.apply (Value.add e0 (Value.mul g (Value.mul e1 e1))))

/-- The square of the function at the phase of a bound. -/
noncomputable def errSquare (complement : Bool) (k0 k1 o : Option ℝ) : Option ℝ :=
  Value.mul (errApply complement (Value.add k0 (Value.mul k1 o)))
    (errApply complement (Value.add k0 (Value.mul k1 o)))

/-- The square of the limit of the function at an end of the axis:
`o₁ + o₂·(k₁·√s⁻¹)`, squared. -/
noncomputable def errEndSquare (k1 s o1 o2 : Option ℝ) : Option ℝ :=
  Value.mul (Value.add o1 (Value.mul o2 (Value.mul k1 (Value.inv (Functions.sqrtR.apply s)))))
    (Value.add o1 (Value.mul o2 (Value.mul k1 (Value.inv (Functions.sqrtR.apply s)))))

private theorem errConstant_missing {e0 e1 k1 : Option ℝ} (q g pi : Option ℝ)
    (h : k1 = none ∨ e0 = none ∨ e1 = none) : errConstant e0 e1 k1 q g pi = none := by
  rw [errConstant]
  rcases h with rfl | rfl | rfl
  · cases Value.mul q (Functions.sqrtR.apply pi) <;> rfl
  · cases Value.mul (Value.mul q (Functions.sqrtR.apply pi)) (Value.inv k1) <;> rfl
  · have : Functions.expR.apply (Value.add e0 (Value.mul g (Value.mul none none))) = none := by
      cases e0 <;> cases g <;> rfl
    rw [this]
    cases Value.mul (Value.mul q (Functions.sqrtR.apply pi)) (Value.inv k1) <;> rfl

private theorem errSquare_missing (complement : Bool) {k0 k1 o : Option ℝ}
    (h : k0 = none ∨ k1 = none ∨ o = none) : errSquare complement k0 k1 o = none := by
  have : Value.add k0 (Value.mul k1 o) = none := by
    rcases h with rfl | rfl | rfl
    · rfl
    · cases k0 <;> rfl
    · cases k0 <;> cases k1 <;> rfl
  rw [errSquare, this, errApply_none]
  rfl

/-- The literals of the constant and of a limit, at real coefficients. -/
private theorem err_literals {complement : Bool} {q2 σ γ quarter : ℚ}
    (hc : errGaussCheck complement q2 σ γ quarter = true) {κ0 κ1 β : ℝ}
    (hs : κ1 * κ1 = σ) (hw : β + 2 * (κ1 * κ0) = 0) (α : ℝ) {q g pi : Option ℝ}
    (hq : q = some (Numeric.denote (s := .real) quarter))
    (hg : g = some (Numeric.denote (s := .real) γ)) (hpi : pi = some Functions.pi) :
    errConstant (some α) (some β) (some κ1) q g pi =
      some ((quarter : ℝ) * √Real.pi * κ1⁻¹ * Real.exp (α + γ * (β * β))) := by
  obtain ⟨_, hk, _, _, _⟩ := err_facts hc hs hw α
  rw [errConstant, hq, hg, hpi]
  simp [Value.mul, Value.add, Value.inv, hk, Function1.apply, Functions.expR, Functions.sqrtR,
    Functions.pi, Numeric.denote, Real.pi_pos.le]

private theorem errSquare_some (complement : Bool) (κ0 κ1 t : ℝ) :
    errSquare complement (some κ0) (some κ1) (some t) =
      some (errValue complement (κ0 + κ1 * t) * errValue complement (κ0 + κ1 * t)) := by
  rw [errSquare]
  show Value.mul (errApply complement (some (κ0 + κ1 * t))) (errApply complement (some (κ0 + κ1 * t))) = _
  rw [errApply_some]
  rfl

private theorem errEndSquare_some {complement up : Bool} {q2 σ γ quarter c0 c1 : ℚ}
    (hc : errGaussCheck complement q2 σ γ quarter = true)
    (hl : errEndCheck complement up c0 c1 = true) {κ0 κ1 β : ℝ}
    (hs : κ1 * κ1 = σ) (hw : β + 2 * (κ1 * κ0) = 0) {s o1 o2 : Option ℝ}
    (hsig : s = some (Numeric.denote (s := .real) σ))
    (ho1 : o1 = some (Numeric.denote (s := .real) c0))
    (ho2 : o2 = some (Numeric.denote (s := .real) c1)) :
    errEndSquare (some κ1) s o1 o2 = some (errEnd complement up (κ1 / |κ1|) *
      errEnd complement up (κ1 / |κ1|)) := by
  obtain ⟨hq, hk, hroot, _, _⟩ := err_facts hc hs hw 0
  simp only [errEndCheck, Bool.and_eq_true, decide_eq_true_eq] at hl
  obtain ⟨h0, h1⟩ := hl
  have hpos : (0 : ℝ) ≤ σ := by rw [← hs]; exact mul_self_nonneg κ1
  have habs : |κ1| ≠ 0 := abs_ne_zero.2 hk
  have hsqrt : Functions.sqrtR.apply s = some |κ1| := by
    rw [hsig]
    simp [Function1.apply, Functions.sqrtR, Numeric.denote, hpos, hroot]
  have h0R : (c0 : ℝ) = if complement then 1 else 0 := by
    rw [h0]; cases complement <;> simp
  have h1R : (c1 : ℝ) = if complement = up then -1 else 1 := by
    rw [h1]; cases complement <;> cases up <;> simp
  rw [errEndSquare, hsqrt, ho1, ho2]
  simp [Value.inv, Value.mul, Value.add, habs, Numeric.denote, errEnd, h0R, h1R,
    div_eq_mul_inv]

/-- Between two bounds: the difference of the antiderivative. -/
theorem IntervalTerms.errorGaussian (complement : Bool) {a b m : Option ℝ} {v : ℝ → Option ℝ}
    {S : Option (Option ℝ)} {φ E : ℝ → Option ℝ} {k0 k1 e0 e1 e2 : Option ℝ}
    (q2 σ γ quarter : ℚ) (hv : ErrShape (errApply complement) φ E v S true true)
    (hφ : Quadratic φ (some k0) (some k1) none) (hE : Quadratic E (some e0) (some e1) (some e2))
    (h2 : e2 = some (Numeric.denote (s := .real) q2))
    (hc : errGaussCheck complement q2 σ γ quarter = true) (hs : SlopeSquare k1 σ)
    (hw : SameVertex e1 k1 k0) {q g pi : Option ℝ}
    (hq : q = some (Numeric.denote (s := .real) quarter))
    (hg : g = some (Numeric.denote (s := .real) γ)) (hpi : pi = some Functions.pi) :
    IntervalTerms a b m v (scaleBy S (Value.add
      (Value.mul (errConstant e0 e1 k1 q g pi) (errSquare complement k0 k1 b))
      (Value.mul m (Value.mul (errConstant e0 e1 k1 q g pi) (errSquare complement k0 k1 a))))) := by
  obtain ⟨hmiss, hval⟩ := errShape_value hv hφ hE h2
  have hnone : scaleBy S none = none := by
    rcases S with _ | _ | s <;> rfl
  by_cases hu : S = some none ∨ k0 = none ∨ k1 = none ∨ e0 = none ∨ e1 = none
  · have hout : scaleBy S (Value.add
        (Value.mul (errConstant e0 e1 k1 q g pi) (errSquare complement k0 k1 b))
        (Value.mul m (Value.mul (errConstant e0 e1 k1 q g pi) (errSquare complement k0 k1 a)))) =
        none := by
      rcases hu with rfl | h0 | hu
      · rfl
      · rw [errSquare_missing complement (o := b) (Or.inl h0)]
        cases errConstant e0 e1 k1 q g pi <;> exact hnone
      · rw [errConstant_missing q g pi hu]
        exact hnone
    rw [hout]
    exact IntervalTerms.undefined (hmiss hu)
  simp only [not_or] at hu
  obtain ⟨_, h0, h1, h3, h4⟩ := hu
  obtain ⟨κ0, rfl⟩ := Option.ne_none_iff_exists'.1 h0
  obtain ⟨κ1, rfl⟩ := Option.ne_none_iff_exists'.1 h1
  obtain ⟨α, rfl⟩ := Option.ne_none_iff_exists'.1 h3
  obtain ⟨β, rfl⟩ := Option.ne_none_iff_exists'.1 h4
  have hs' := hs κ1 rfl
  have hw' := hw β κ1 κ0 rfl rfl rfl
  obtain ⟨_, hk, _, hκ, hX⟩ := err_facts hc hs' hw' α
  have hK := err_literals hc hs' hw' α hq hg hpi
  have hG : ∀ t, Value.mul (errConstant (some α) (some β) (some κ1) q g pi)
      (errSquare complement (some κ0) (some κ1) (some t)) =
      some ((quarter : ℝ) * √Real.pi * κ1⁻¹ * Real.exp (α + γ * (β * β)) *
        (errValue complement (κ0 + κ1 * t) * errValue complement (κ0 + κ1 * t))) := fun t => by
    rw [hK, errSquare_some]
    rfl
  rcases S with _ | c
  · exact .primitive (G := fun o => Value.mul (errConstant (some α) (some β) (some κ1) q g pi)
      (errSquare complement (some κ0) (some κ1) o)) (hval κ0 κ1 α β rfl rfl rfl rfl) hG
      (err_continuous complement κ0 κ1 α β q2) (errSquare_hasDerivAt hk hκ hX)
  · exact .scaledPrimitive (G := fun o => Value.mul (errConstant (some α) (some β) (some κ1) q g pi)
      (errSquare complement (some κ0) (some κ1) o)) (hval κ0 κ1 α β rfl rfl rfl rfl) hG
      (err_continuous complement κ0 κ1 α β q2) (errSquare_hasDerivAt hk hκ hX)

/-- The antiderivative tends to the constant times the square of the limit of
the function, at either end of the axis. -/
private theorem errSquare_tendsto (complement up : Bool) (κ0 : ℝ) {κ1 : ℝ} (hk : κ1 ≠ 0) (K : ℝ) :
    Tendsto (fun t : ℝ => K *
        (errValue complement (κ0 + κ1 * t) * errValue complement (κ0 + κ1 * t)))
      (if up then atTop else atBot)
      (𝓝 (K * (errEnd complement up (κ1 / |κ1|) * errEnd complement up (κ1 / |κ1|)))) := by
  have h := errValue_phase_tendsto complement up κ0 hk
  exact (h.mul h).const_mul K

/-- Above a bound: the limit of the antiderivative at the upper end of the
axis less its value at the bound. -/
theorem HalfLineTerms.errorGaussian (complement : Bool) {a m : Option ℝ} {v : ℝ → Option ℝ}
    {S : Option (Option ℝ)} {φ E : ℝ → Option ℝ} {k0 k1 e0 e1 e2 : Option ℝ}
    (q2 σ γ quarter c0 c1 : ℚ) (hv : ErrShape (errApply complement) φ E v S true true)
    (hφ : Quadratic φ (some k0) (some k1) none) (hE : Quadratic E (some e0) (some e1) (some e2))
    (h2 : e2 = some (Numeric.denote (s := .real) q2))
    (hc : errGaussCheck complement q2 σ γ quarter = true)
    (hl : errEndCheck complement true c0 c1 = true) (hs : SlopeSquare k1 σ)
    (hw : SameVertex e1 k1 k0) {q g pi s o1 o2 u : Option ℝ}
    (hq : q = some (Numeric.denote (s := .real) quarter))
    (hg : g = some (Numeric.denote (s := .real) γ)) (hpi : pi = some Functions.pi)
    (hsig : s = some (Numeric.denote (s := .real) σ))
    (ho1 : o1 = some (Numeric.denote (s := .real) c0))
    (ho2 : o2 = some (Numeric.denote (s := .real) c1))
    (hu : u = some (Numeric.denote (s := .real) (-1 : ℚ))) :
    HalfLineTerms a m v (scaleBy S (Value.mul (errConstant e0 e1 k1 q g pi)
      (Value.add (errEndSquare k1 s o1 o2) (Value.mul u (errSquare complement k0 k1 a))))) := by
  obtain ⟨hmiss, hval⟩ := errShape_value hv hφ hE h2
  have hnone : scaleBy S none = none := by
    rcases S with _ | _ | s' <;> rfl
  have hU : u = some (-1 : ℝ) := by rw [hu]; simp [Numeric.denote]
  by_cases hund : S = some none ∨ k0 = none ∨ k1 = none ∨ e0 = none ∨ e1 = none
  · have hout : scaleBy S (Value.mul (errConstant e0 e1 k1 q g pi)
        (Value.add (errEndSquare k1 s o1 o2) (Value.mul u (errSquare complement k0 k1 a)))) =
        none := by
      rcases hund with rfl | h0 | hund
      · rfl
      · rw [errSquare_missing complement (o := a) (Or.inl h0), hU]
        have : Value.add (errEndSquare k1 s o1 o2) (Value.mul (some (-1 : ℝ)) none) = none := by
          cases errEndSquare k1 s o1 o2 <;> rfl
        rw [this]
        cases errConstant e0 e1 k1 q g pi <;> exact hnone
      · rw [errConstant_missing q g pi hund]
        exact hnone
    rw [hout]
    exact HalfLineTerms.undefined (hmiss hund)
  simp only [not_or] at hund
  obtain ⟨_, h0, h1, h3, h4⟩ := hund
  obtain ⟨κ0, rfl⟩ := Option.ne_none_iff_exists'.1 h0
  obtain ⟨κ1, rfl⟩ := Option.ne_none_iff_exists'.1 h1
  obtain ⟨α, rfl⟩ := Option.ne_none_iff_exists'.1 h3
  obtain ⟨β, rfl⟩ := Option.ne_none_iff_exists'.1 h4
  have hs' := hs κ1 rfl
  have hw' := hw β κ1 κ0 rfl rfl rfl
  obtain ⟨hq2, hk, _, hκ, hX⟩ := err_facts hc hs' hw' α
  have hK := err_literals hc hs' hw' α hq hg hpi
  have hL := errEndSquare_some hc hl hs' hw' hsig ho1 ho2
  have hint := err_integrable complement κ0 κ1 α β hq2
  have hI : ∀ l : ℝ, ∫ x in Ioi l, errValue complement (κ0 + κ1 * x) *
        Real.exp (α + β * x + q2 * x ^ 2) =
      (quarter : ℝ) * √Real.pi * κ1⁻¹ * Real.exp (α + γ * (β * β)) *
          (errEnd complement true (κ1 / |κ1|) * errEnd complement true (κ1 / |κ1|)) -
        (quarter : ℝ) * √Real.pi * κ1⁻¹ * Real.exp (α + γ * (β * β)) *
          (errValue complement (κ0 + κ1 * l) * errValue complement (κ0 + κ1 * l)) := fun l =>
    integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => errSquare_hasDerivAt hk hκ hX x)
      hint.integrableOn (errSquare_tendsto complement true κ0 hk _)
  have h0' : a = none → Value.mul (errConstant (some α) (some β) (some κ1) q g pi)
      (Value.add (errEndSquare (some κ1) s o1 o2)
        (Value.mul u (errSquare complement (some κ0) (some κ1) a))) = none := fun ha => by
    rw [errSquare_missing complement (Or.inr (Or.inr ha)), hU, hL, hK]
    rfl
  have ho : ∀ l, a = some l → Value.mul (errConstant (some α) (some β) (some κ1) q g pi)
      (Value.add (errEndSquare (some κ1) s o1 o2)
        (Value.mul u (errSquare complement (some κ0) (some κ1) a))) =
      some (∫ x in Ioi l, errValue complement (κ0 + κ1 * x) *
        Real.exp (α + β * x + q2 * x ^ 2)) := fun l ha => by
    rw [ha, errSquare_some, hU, hL, hK, hI l]
    simp only [Value.mul, Value.add, Option.some.injEq]
    ring
  rcases S with _ | c
  · exact .value (hval κ0 κ1 α β rfl rfl rfl rfl) (fun _ => hint.integrableOn) h0' ho
  · exact .scaledValue (hval κ0 κ1 α β rfl rfl rfl rfl) (fun _ => hint.integrableOn) h0' ho

/-- Below a bound: the value of the antiderivative at the bound less its
limit at the lower end of the axis. -/
theorem UpperTerms.errorGaussian (complement : Bool) {b : Option ℝ} {v : ℝ → Option ℝ}
    {S : Option (Option ℝ)} {φ E : ℝ → Option ℝ} {k0 k1 e0 e1 e2 : Option ℝ}
    (q2 σ γ quarter c0 c1 : ℚ) (hv : ErrShape (errApply complement) φ E v S true true)
    (hφ : Quadratic φ (some k0) (some k1) none) (hE : Quadratic E (some e0) (some e1) (some e2))
    (h2 : e2 = some (Numeric.denote (s := .real) q2))
    (hc : errGaussCheck complement q2 σ γ quarter = true)
    (hl : errEndCheck complement false c0 c1 = true) (hs : SlopeSquare k1 σ)
    (hw : SameVertex e1 k1 k0) {q g pi s o1 o2 u : Option ℝ}
    (hq : q = some (Numeric.denote (s := .real) quarter))
    (hg : g = some (Numeric.denote (s := .real) γ)) (hpi : pi = some Functions.pi)
    (hsig : s = some (Numeric.denote (s := .real) σ))
    (ho1 : o1 = some (Numeric.denote (s := .real) c0))
    (ho2 : o2 = some (Numeric.denote (s := .real) c1))
    (hu : u = some (Numeric.denote (s := .real) (-1 : ℚ))) :
    UpperTerms b v (scaleBy S (Value.mul (errConstant e0 e1 k1 q g pi)
      (Value.add (errSquare complement k0 k1 b) (Value.mul u (errEndSquare k1 s o1 o2))))) := by
  obtain ⟨hmiss, hval⟩ := errShape_value hv hφ hE h2
  have hnone : scaleBy S none = none := by
    rcases S with _ | _ | s' <;> rfl
  have hU : u = some (-1 : ℝ) := by rw [hu]; simp [Numeric.denote]
  by_cases hund : S = some none ∨ k0 = none ∨ k1 = none ∨ e0 = none ∨ e1 = none
  · have hout : scaleBy S (Value.mul (errConstant e0 e1 k1 q g pi)
        (Value.add (errSquare complement k0 k1 b) (Value.mul u (errEndSquare k1 s o1 o2)))) =
        none := by
      rcases hund with rfl | h0 | hund
      · rfl
      · rw [errSquare_missing complement (o := b) (Or.inl h0)]
        have : Value.add none (Value.mul u (errEndSquare k1 s o1 o2)) = none := rfl
        rw [this]
        cases errConstant e0 e1 k1 q g pi <;> exact hnone
      · rw [errConstant_missing q g pi hund]
        exact hnone
    rw [hout]
    exact UpperTerms.undefined (hmiss hund)
  simp only [not_or] at hund
  obtain ⟨_, h0, h1, h3, h4⟩ := hund
  obtain ⟨κ0, rfl⟩ := Option.ne_none_iff_exists'.1 h0
  obtain ⟨κ1, rfl⟩ := Option.ne_none_iff_exists'.1 h1
  obtain ⟨α, rfl⟩ := Option.ne_none_iff_exists'.1 h3
  obtain ⟨β, rfl⟩ := Option.ne_none_iff_exists'.1 h4
  have hs' := hs κ1 rfl
  have hw' := hw β κ1 κ0 rfl rfl rfl
  obtain ⟨hq2, hk, _, hκ, hX⟩ := err_facts hc hs' hw' α
  have hK := err_literals hc hs' hw' α hq hg hpi
  have hL := errEndSquare_some hc hl hs' hw' hsig ho1 ho2
  have hint := err_integrable complement κ0 κ1 α β hq2
  have hI : ∀ r : ℝ, ∫ x in Iic r, errValue complement (κ0 + κ1 * x) *
        Real.exp (α + β * x + q2 * x ^ 2) =
      (quarter : ℝ) * √Real.pi * κ1⁻¹ * Real.exp (α + γ * (β * β)) *
          (errValue complement (κ0 + κ1 * r) * errValue complement (κ0 + κ1 * r)) -
        (quarter : ℝ) * √Real.pi * κ1⁻¹ * Real.exp (α + γ * (β * β)) *
          (errEnd complement false (κ1 / |κ1|) * errEnd complement false (κ1 / |κ1|)) := fun r =>
    integral_Iic_of_hasDerivAt_of_tendsto' (fun x _ => errSquare_hasDerivAt hk hκ hX x)
      hint.integrableOn (errSquare_tendsto complement false κ0 hk _)
  have h0' : b = none → Value.mul (errConstant (some α) (some β) (some κ1) q g pi)
      (Value.add (errSquare complement (some κ0) (some κ1) b)
        (Value.mul u (errEndSquare (some κ1) s o1 o2))) = none := fun hb => by
    rw [errSquare_missing complement (Or.inr (Or.inr hb)), hK]
    rfl
  have ho : ∀ r, b = some r → Value.mul (errConstant (some α) (some β) (some κ1) q g pi)
      (Value.add (errSquare complement (some κ0) (some κ1) b)
        (Value.mul u (errEndSquare (some κ1) s o1 o2))) =
      some (∫ x in Iic r, errValue complement (κ0 + κ1 * x) *
        Real.exp (α + β * x + q2 * x ^ 2)) := fun r hb => by
    rw [hb, errSquare_some, hU, hL, hK, hI r]
    simp only [Value.mul, Value.add, Option.some.injEq]
    ring
  rcases S with _ | c
  · exact .value (hval κ0 κ1 α β rfl rfl rfl rfl) (fun _ => hint.integrableOn) h0' ho
  · exact .scaledValue (hval κ0 κ1 α β rfl rfl rfl rfl) (fun _ => hint.integrableOn) h0' ho

/-- The whole line, as an observation that adds to others: the difference of
the limits of the antiderivative at the two ends of the axis. The result does
not mention the constant of the phase and comes after it. -/
theorem error_gaussian_piece (complement : Bool) {v : ℝ → Option ℝ}
    {S : Option (Option ℝ)} {φ E : ℝ → Option ℝ} {k0 k1 e0 e1 e2 : Option ℝ}
    (q2 σ γ quarter c0 c1 d0 d1 : ℚ) (hv : ErrShape (errApply complement) φ E v S true true)
    (hφ : Quadratic φ (some k0) (some k1) none) (hE : Quadratic E (some e0) (some e1) (some e2))
    (h2 : e2 = some (Numeric.denote (s := .real) q2))
    (hc : errGaussCheck complement q2 σ γ quarter = true)
    (hlt : errEndCheck complement true c0 c1 = true)
    (hlb : errEndCheck complement false d0 d1 = true) (hs : SlopeSquare k1 σ)
    (hw : SameVertex e1 k1 k0) {q g pi s o1 o2 p1 p2 u : Option ℝ}
    (hq : q = some (Numeric.denote (s := .real) quarter))
    (hg : g = some (Numeric.denote (s := .real) γ)) (hpi : pi = some Functions.pi)
    (hsig : s = some (Numeric.denote (s := .real) σ))
    (ho1 : o1 = some (Numeric.denote (s := .real) c0))
    (ho2 : o2 = some (Numeric.denote (s := .real) c1))
    (hp1 : p1 = some (Numeric.denote (s := .real) d0))
    (hp2 : p2 = some (Numeric.denote (s := .real) d1))
    (hu : u = some (Numeric.denote (s := .real) (-1 : ℚ))) :
    Piece v (scaleBy S (after [k0] (Value.mul (errConstant e0 e1 k1 q g pi)
      (Value.add (errEndSquare k1 s o1 o2) (Value.mul u (errEndSquare k1 s p1 p2)))))) := by
  obtain ⟨hmiss, hval⟩ := errShape_value hv hφ hE h2
  have hnone : scaleBy S none = none := by
    rcases S with _ | _ | s' <;> rfl
  have hU : u = some (-1 : ℝ) := by rw [hu]; simp [Numeric.denote]
  by_cases hund : S = some none ∨ k0 = none ∨ k1 = none ∨ e0 = none ∨ e1 = none
  · refine Or.inr ⟨⟨0, hmiss hund 0⟩, ?_⟩
    rcases hund with rfl | rfl | hund
    · rfl
    · exact hnone
    · rw [errConstant_missing q g pi hund]
      have : after [k0] (Value.mul none
          (Value.add (errEndSquare k1 s o1 o2) (Value.mul u (errEndSquare k1 s p1 p2)))) = none := by
        cases k0 <;> rfl
      rw [this]
      exact hnone
  simp only [not_or] at hund
  obtain ⟨hS, h0, h1, h3, h4⟩ := hund
  obtain ⟨κ0, rfl⟩ := Option.ne_none_iff_exists'.1 h0
  obtain ⟨κ1, rfl⟩ := Option.ne_none_iff_exists'.1 h1
  obtain ⟨α, rfl⟩ := Option.ne_none_iff_exists'.1 h3
  obtain ⟨β, rfl⟩ := Option.ne_none_iff_exists'.1 h4
  have hs' := hs κ1 rfl
  have hw' := hw β κ1 κ0 rfl rfl rfl
  obtain ⟨hq2, hk, _, hκ, hX⟩ := err_facts hc hs' hw' α
  have hK := err_literals hc hs' hw' α hq hg hpi
  have hLt := errEndSquare_some hc hlt hs' hw' hsig ho1 ho2
  have hLb := errEndSquare_some hc hlb hs' hw' hsig hp1 hp2
  have hint := err_integrable complement κ0 κ1 α β hq2
  have hI : ∫ x, errValue complement (κ0 + κ1 * x) * Real.exp (α + β * x + q2 * x ^ 2) =
      (quarter : ℝ) * √Real.pi * κ1⁻¹ * Real.exp (α + γ * (β * β)) *
          (errEnd complement true (κ1 / |κ1|) * errEnd complement true (κ1 / |κ1|)) -
        (quarter : ℝ) * √Real.pi * κ1⁻¹ * Real.exp (α + γ * (β * β)) *
          (errEnd complement false (κ1 / |κ1|) * errEnd complement false (κ1 / |κ1|)) :=
    integral_of_hasDerivAt_of_tendsto (fun x => errSquare_hasDerivAt hk hκ hX x) hint
      (errSquare_tendsto complement false κ0 hk _) (errSquare_tendsto complement true κ0 hk _)
  have hout : after [some κ0] (Value.mul (errConstant (some α) (some β) (some κ1) q g pi)
      (Value.add (errEndSquare (some κ1) s o1 o2) (Value.mul u (errEndSquare (some κ1) s p1 p2)))) =
      some (∫ x, errValue complement (κ0 + κ1 * x) * Real.exp (α + β * x + q2 * x ^ 2)) := by
    have hafter : ∀ y : Option ℝ, after [some κ0] y = y := fun _ => rfl
    rw [hafter, hU, hLt, hLb, hK, hI]
    simp only [Value.mul, Value.add, Option.some.injEq]
    ring
  have hvx := hval κ0 κ1 α β rfl rfl rfl rfl
  rcases S with _ | _ | c
  · refine Or.inl ⟨fun x => ⟨_, hvx x⟩, ?_, ?_⟩
    · have he : (fun x => (v x).getD 0) = fun x : ℝ => errValue complement (κ0 + κ1 * x) *
          Real.exp (α + β * x + q2 * x ^ 2) := funext fun x => by rw [hvx x]; rfl
      rw [he]
      exact hint
    · have he : (fun x => (v x).getD 0) = fun x : ℝ => errValue complement (κ0 + κ1 * x) *
          Real.exp (α + β * x + q2 * x ^ 2) := funext fun x => by rw [hvx x]; rfl
      rw [he]
      exact hout
  · exact absurd rfl hS
  · have he : (fun x => (v x).getD 0) = fun x : ℝ => c * (errValue complement (κ0 + κ1 * x) *
        Real.exp (α + β * x + q2 * x ^ 2)) := funext fun x => by rw [hvx x]; rfl
    refine Or.inl ⟨fun x => ⟨_, hvx x⟩, ?_, ?_⟩
    · rw [he]
      exact hint.const_mul c
    · rw [he, integral_const_mul]
      show Value.mul (some c) _ = _
      rw [hout]
      rfl

end QSym.Distribution.StepSource

namespace QSym.Distribution.DensityProgram
open MeasureTheory

/-- The mass of such a weight on the whole line. -/
theorem presentation_mass_error_gaussian (complement : Bool) {v : ℝ → Option ℝ}
    {S : Option (Option ℝ)} {φ E : ℝ → Option ℝ} {k0 k1 e0 e1 e2 : Option ℝ}
    (q2 σ γ quarter c0 c1 d0 d1 : ℚ)
    (hv : StepSource.ErrShape (StepSource.errApply complement) φ E v S true true)
    (hφ : StepSource.Quadratic φ (some k0) (some k1) none)
    (hE : StepSource.Quadratic E (some e0) (some e1) (some e2))
    (h2 : e2 = some (Numeric.denote (s := .real) q2))
    (hc : StepSource.errGaussCheck complement q2 σ γ quarter = true)
    (hlt : StepSource.errEndCheck complement true c0 c1 = true)
    (hlb : StepSource.errEndCheck complement false d0 d1 = true)
    (hs : StepSource.SlopeSquare k1 σ) (hw : StepSource.SameVertex e1 k1 k0)
    {q g pi s o1 o2 p1 p2 u : Option ℝ}
    (hq : q = some (Numeric.denote (s := .real) quarter))
    (hg : g = some (Numeric.denote (s := .real) γ)) (hpi : pi = some Functions.pi)
    (hsig : s = some (Numeric.denote (s := .real) σ))
    (ho1 : o1 = some (Numeric.denote (s := .real) c0))
    (ho2 : o2 = some (Numeric.denote (s := .real) c1))
    (hp1 : p1 = some (Numeric.denote (s := .real) d0))
    (hp2 : p2 = some (Numeric.denote (s := .real) d1))
    (hu : u = some (Numeric.denote (s := .real) (-1 : ℚ))) :
    massValue (DensityProgram.weight v .lebesgue).presentation =
      StepSource.scaleBy S (StepSource.after [k0]
        (Value.mul (StepSource.errConstant e0 e1 k1 q g pi)
          (Value.add (StepSource.errEndSquare k1 s o1 o2)
            (Value.mul u (StepSource.errEndSquare k1 s p1 p2))))) := by
  rw [mass_weight]
  exact (StepSource.error_gaussian_piece complement q2 σ γ quarter c0 c1 d0 d1 hv hφ hE h2 hc
    hlt hlb hs hw hq hg hpi hsig ho1 ho2 hp1 hp2 hu).integral

end QSym.Distribution.DensityProgram
