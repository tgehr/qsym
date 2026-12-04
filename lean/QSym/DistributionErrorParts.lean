import QSym.DistributionErrorGaussian

/-! A polynomial in front of the error function, by parts.

With `Q` an antiderivative of the polynomial `P` and `u = k₀ + k₁·x` the
product `Q·erf(u)` has the derivative `P·erf(u) + 2/√π·k₁·Q·exp(-u²)`, and
with the complement of the error function the second summand is negated. So
the integral of `P·erf(u)` between two bounds is the difference of `Q·erf(u)`
there less `2/√π·k₁` times the integral of `Q·exp(-u²)`: a polynomial in
front of a Gaussian, which is a term of its own with its own evidence. Its
exponent is written out as a quadratic, `-k₀² - 2·k₁·k₀·x - σ·x²`: with the
number `σ` for the square of the slope where the simplifier finds one, and
with the term `k₁·k₁` otherwise. -/

noncomputable section
namespace QSym.Distribution.StepSource
open MeasureTheory Set

/-- A product of factors that do not mention the axis, of polynomials in the
axis and of the function at a phase, in any order: the scale of the first,
the product of the second, and whether the third is there. -/
structure ErrPoly (err : Option ℝ → Option ℝ) (φ v : ℝ → Option ℝ)
    (S : Option (Option ℝ)) (p : List ℚ) (he : Bool) : Prop where
  equation : ∀ x, v x = scaleBy S (Value.mul (some (polyEval p x))
    (if he then err (φ x) else some 1))

theorem ErrPoly.error (err : Option ℝ → Option ℝ) (φ : ℝ → Option ℝ) :
    ErrPoly err φ (fun x => err (φ x)) none [1] true :=
  ⟨fun x => by cases err (φ x) <;> simp [scaleBy, Value.mul, polyEval]⟩

theorem ErrPoly.polynomial (err : Option ℝ → Option ℝ) (φ : ℝ → Option ℝ) {w : ℝ → Option ℝ}
    {p : List ℚ} (h : PolynomialOn (fun _ => True) w p) : ErrPoly err φ w none p false :=
  ⟨fun x => by rw [h.equation x trivial]; simp [scaleBy, Value.mul]⟩

theorem ErrPoly.factor (err : Option ℝ → Option ℝ) (φ : ℝ → Option ℝ) (c : Option ℝ) :
    ErrPoly err φ (fun _ => c) (some c) [1] false :=
  ⟨fun _ => by cases c <;> simp [scaleBy, Value.mul, polyEval]⟩

theorem ErrPoly.mul {err : Option ℝ → Option ℝ} {φ v w : ℝ → Option ℝ}
    {S T : Option (Option ℝ)} {p q : List ℚ} {a a' : Bool} (hv : ErrPoly err φ v S p a)
    (hw : ErrPoly err φ w T q a') (ha : (a && a') = false) :
    ErrPoly err φ (fun x => Value.mul (v x) (w x)) (joinScale S T) (polyMul p q) (a || a') := by
  refine ⟨fun x => ?_⟩
  show Value.mul (v x) (w x) = _
  rw [hv.equation, hw.equation, polyEval_mul]
  generalize err (φ x) = A
  generalize polyEval p x = P
  generalize polyEval q x = Q
  cases a <;> cases a' <;> first | (simp at ha; done) | skip
  all_goals
    rcases S with _ | _ | s <;> rcases T with _ | _ | t <;> cases A <;>
      simp [scaleBy, joinScale, Value.mul, mul_comm, mul_left_comm, mul_assoc]

/-- The checks of the rational data: the derivative of the second polynomial
is the first, and the number in front of the integral of the Gaussian is
twice the negated sign of the derivative of the function. -/
def partsCheck (complement : Bool) (Q p : List ℚ) (two : ℚ) : Bool :=
  polyZero (polyAdd (polyDerivative Q) (polyScale (-1) p)) &&
    decide (two = if complement then 2 else -2)

/-- The curvature of the exponent that is written out is the negated square
of the slope. -/
def SlopeCurvature (k1 s : Option ℝ) : Prop := ∀ κ : ℝ, k1 = some κ → s = some (-(κ * κ))

/-- With the number that the square of the slope is. -/
theorem SlopeCurvature.of_square {k1 s : Option ℝ} {σ : ℚ} (hs : SlopeSquare k1 σ)
    (hsg : s = some (Numeric.denote (s := .real) (-σ))) : SlopeCurvature k1 s := fun κ hκ => by
  have h := hs κ hκ
  rw [hsg]
  simp only [Numeric.denote, Option.some.injEq]
  push_cast
  linarith

/-- With the square of the slope as a term, under the literal minus one. -/
theorem SlopeCurvature.of_term {k1 u : Option ℝ}
    (hu : u = some (Numeric.denote (s := .real) (-1 : ℚ))) :
    SlopeCurvature k1 (Value.mul u (Value.mul k1 k1)) := fun κ hκ => by
  subst hκ hu
  simp [Value.mul, Numeric.denote]

/-- The exponent of the Gaussian of a phase, written out:
`-k₀² - 2·k₁·k₀·x - σ·x²`, and `-σ·x²` where the phase has no constant. -/
def errExponent (central : Bool) (k0 k1 u t s x : Option ℝ) : Option ℝ :=
  if central then Value.mul s (Value.mul x x)
  else Value.add (Value.mul u (Value.mul k0 k0))
    (Value.add (Value.mul (Value.mul t (Value.mul k1 k0)) x) (Value.mul s (Value.mul x x)))

/-- By parts, at real coefficients. -/
private theorem errParts_integral (complement : Bool) {p Q : List ℚ}
    (hz : polyZero (polyAdd (polyDerivative Q) (polyScale (-1) p)) = true) (κ0 κ1 l u : ℝ) :
    ∫ x in l..u, polyEval p x * errValue complement (κ0 + κ1 * x) =
      polyEval Q u * errValue complement (κ0 + κ1 * u) -
        polyEval Q l * errValue complement (κ0 + κ1 * l) -
        errSign complement * (2 / √Real.pi) * κ1 *
          ∫ x in l..u, polyEval Q x * Real.exp (-(κ0 + κ1 * x) ^ 2) := by
  have hP : ∀ x, polyEval (polyDerivative Q) x = polyEval p x := fun x => by
    have h := polyEval_zero hz x
    rw [polyEval_add, polyEval_scale] at h
    push_cast at h
    linarith
  have hw : ∀ x, HasDerivAt (fun t : ℝ => errValue complement (κ0 + κ1 * t))
      (errSign complement * (2 / √Real.pi * Real.exp (-(κ0 + κ1 * x) ^ 2)) * κ1) x := fun x => by
    have hu : HasDerivAt (fun t : ℝ => κ0 + κ1 * t) κ1 x := by
      simpa using ((hasDerivAt_id x).const_mul κ1).const_add κ0
    exact (errValue_hasDerivAt complement (κ0 + κ1 * x)).comp x hu
  have hF : ∀ x, HasDerivAt (fun t : ℝ => polyEval Q t * errValue complement (κ0 + κ1 * t))
      (polyEval p x * errValue complement (κ0 + κ1 * x) +
        errSign complement * (2 / √Real.pi) * κ1 *
          (polyEval Q x * Real.exp (-(κ0 + κ1 * x) ^ 2))) x := fun x => by
    have h := (polyEval_hasDerivAt Q x).mul (hw x)
    rw [hP] at h
    refine h.congr_deriv ?_
    ring
  have hc1 : Continuous fun x : ℝ => polyEval p x * errValue complement (κ0 + κ1 * x) :=
    (polyEval_continuous p).mul ((errValue_continuous complement).comp (by fun_prop))
  have hc2 : Continuous fun x : ℝ => errSign complement * (2 / √Real.pi) * κ1 *
      (polyEval Q x * Real.exp (-(κ0 + κ1 * x) ^ 2)) :=
    continuous_const.mul ((polyEval_continuous Q).mul (Real.continuous_exp.comp (by fun_prop)))
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := l) (b := u)
    (fun x _ => hF x) ((hc1.add hc2).intervalIntegrable _ _)
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at hint
  linarith

/-- The factor in front of the integral of the Gaussian. -/
private theorem errParts_factor {complement : Bool} {two : ℚ}
    (htwo : two = if complement then 2 else -2) {c pi : Option ℝ}
    (hc : c = some (Numeric.denote (s := .real) two)) (hpi : pi = some Functions.pi) (κ1 : ℝ) :
    Value.mul (Value.mul c (Value.inv (Functions.sqrtR.apply pi))) (some κ1) =
      some (-(errSign complement * (2 / √Real.pi) * κ1)) := by
  subst hc hpi htwo
  have hne : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  cases complement <;>
    simp [Value.mul, Value.inv, Function1.apply, Functions.sqrtR, Functions.pi, Numeric.denote,
      errSign, hne, Real.pi_pos.le, div_eq_mul_inv]

/-- Between two bounds: the difference of the antiderivative of the
polynomial times the function, and the factor times the integral of that
antiderivative in front of the Gaussian of the phase. That integral is a
term with its own evidence; its value is the product of the polynomial and
of the exponential of the exponent written out. The scale is in front of
both. -/
theorem IntervalTerms.errorParts (complement central : Bool) {a b m : Option ℝ}
    {v J : ℝ → Option ℝ} {S : Option (Option ℝ)} {Φ QG : Option ℝ → Option ℝ}
    {k0 k1 out₂ : Option ℝ} {p Q : List ℚ} (two : ℚ)
    (hv : ErrPoly (errApply complement) (fun x => Φ (some x)) v S p true)
    (hφ : Quadratic (fun x => Φ (some x)) (some k0) (some k1) none)
    (hQ : PolynomialOn (fun _ => True) (fun x => QG (some x)) Q)
    (hd : partsCheck complement Q p two = true)
    (h0 : central = true → k0 = some (Numeric.denote (s := .real) (0 : ℚ)))
    {u t s c pi : Option ℝ}
    (hu : u = some (Numeric.denote (s := .real) (-1 : ℚ)))
    (ht : t = some (Numeric.denote (s := .real) (-2 : ℚ))) (hsq : SlopeCurvature k1 s)
    (hc : c = some (Numeric.denote (s := .real) two)) (hpi : pi = some Functions.pi)
    (hJx : ∀ x, J x = Value.mul (QG (some x))
      (Functions.expR.apply (errExponent central k0 k1 u t s (some x))))
    (hJ : IntervalTerms a b m J out₂) :
    IntervalTerms a b m v (scaleBy S (Value.add
      (Value.add (Value.mul (QG b) (errApply complement (Φ b)))
        (Value.mul m (Value.mul (QG a) (errApply complement (Φ a)))))
      (Value.mul (Value.mul (Value.mul c (Value.inv (Functions.sqrtR.apply pi))) k1) out₂))) := by
  simp only [partsCheck, Bool.and_eq_true, decide_eq_true_eq] at hd
  obtain ⟨hz, htwo⟩ := hd
  have core : IntervalTerms a b m
      (fun x => Value.mul (some (polyEval p x)) (errApply complement (Φ (some x))))
      (Value.add
        (Value.add (Value.mul (QG b) (errApply complement (Φ b)))
          (Value.mul m (Value.mul (QG a) (errApply complement (Φ a)))))
        (Value.mul (Value.mul (Value.mul c (Value.inv (Functions.sqrtR.apply pi))) k1) out₂)) := by
    by_cases hund : k0 = none ∨ k1 = none
    · have hφn : ∀ x, Φ (some x) = none := fun x => by
        refine (hφ.equation x).trans ?_
        rcases hund with rfl | rfl
        · simp [coefValue, Value.add]
        · cases k0 <;> simp [coefValue, Value.add, Value.mul]
      refine .missing (fun x => ?_) (fun l u _ hb _ => ?_)
      · show Value.mul (some (polyEval p x)) (errApply complement (Φ (some x))) = none
        rw [hφn, errApply_none]
        rfl
      · subst hb
        rw [hφn, errApply_none]
        cases QG (some u) <;> rfl
    · simp only [not_or] at hund
      obtain ⟨h0', h1'⟩ := hund
      obtain ⟨κ0, rfl⟩ := Option.ne_none_iff_exists'.1 h0'
      obtain ⟨κ1, rfl⟩ := Option.ne_none_iff_exists'.1 h1'
      have hΦ : ∀ y, Φ (some y) = some (κ0 + κ1 * y) := fun y =>
        (hφ.equation y).trans (by simp [coefValue, Value.add, Value.mul])
      have hQG : ∀ y, QG (some y) = some (polyEval Q y) := fun y => hQ.equation y trivial
      have hE : ∀ x : ℝ, errExponent central (some κ0) (some κ1) u t s (some x) =
          some (-(κ0 + κ1 * x) ^ 2) := fun x => by
        rw [hsq κ1 rfl]
        subst hu ht
        cases central
        · simp only [errExponent, Bool.false_eq_true, if_false, Value.add, Value.mul,
            Numeric.denote, Option.some.injEq]
          push_cast
          ring
        · have hk0 : κ0 = 0 := by
            have h := Option.some.inj (h0 rfl)
            simpa [Numeric.denote] using h
          subst hk0
          simp only [errExponent, if_true, Value.mul, Option.some.injEq]
          ring
      have hJv : ∀ x, J x = some (polyEval Q x * Real.exp (-(κ0 + κ1 * x) ^ 2)) := fun x => by
        rw [hJx, hQG, hE]
        simp [Value.mul, Function1.apply, Functions.expR]
      refine .value (g := fun x => polyEval p x * errValue complement (κ0 + κ1 * x))
        (fun x => ?_) ?_ (fun l r ha hb hm => ?_)
      · show Value.mul (some (polyEval p x)) (errApply complement (Φ (some x))) = _
        rw [hΦ, errApply_some]
        rfl
      · exact (polyEval_continuous p).mul ((errValue_continuous complement).comp (by fun_prop))
      · rcases hJ.sound hm ha hb with ⟨g₂, _, hg₂, ho₂⟩ | ⟨hn, _⟩
        · have hg : g₂ = fun x => polyEval Q x * Real.exp (-(κ0 + κ1 * x) ^ 2) :=
            funext fun x => Option.some.inj ((hg₂ x).symm.trans (hJv x))
          subst ha hb hm
          rw [hQG, hQG, hΦ, hΦ, errApply_some, errApply_some,
            errParts_factor htwo hc hpi κ1, ho₂, hg, errParts_integral complement hz κ0 κ1 l r]
          simp only [Value.mul, Value.add, Option.some.injEq]
          ring
        · exact absurd ((hn 0).symm.trans (hJv 0)) (by simp)
  have hv' : v = fun x => scaleBy S
      (Value.mul (some (polyEval p x)) (errApply complement (Φ (some x)))) :=
    funext fun x => hv.equation x
  rw [hv']
  rcases S with _ | cS
  · exact core
  · exact .factor cS core

end QSym.Distribution.StepSource
