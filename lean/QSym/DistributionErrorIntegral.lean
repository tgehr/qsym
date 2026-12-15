import QSym.DistributionTrigonometricIntegral
import QSym.DistributionGaussianInterval

/-!
The error function and its complement between two bounds. Both have an
antiderivative in the terms of the frontend, `u·erf(u) + exp(-u²)/√π` and
`u·erfc(u) - exp(-u²)/√π`, so they are primitives at an affine phase as the
sine and the cosine are. These antiderivatives have one again, which gives
the integral behind a factor of degree one in the axis, by parts.
-/

noncomputable section
namespace QSym.Distribution.StepSource
open MeasureTheory Set

/-- `exp(-u²)/√π`, as the frontend writes it. -/
def errorBell (v : Option ℝ) : Option ℝ :=
  Value.mul (Functions.expR.apply (Value.mul (some ((-1:ℤ):ℝ)) (Value.mul v v)))
    (Value.inv (Functions.sqrtR.apply (some Functions.pi)))

private theorem errorBell_apply (x : ℝ) :
    errorBell (some x) = some (Real.exp (-(x * x)) * (√Real.pi)⁻¹) := by
  have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  simp [errorBell, Value.mul, Value.inv, Function1.apply, Functions.expR, Functions.sqrtR,
    Functions.pi, Real.pi_pos.le, hpi]

private theorem errorBell_deriv (x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.exp (-(y * y)) * (√Real.pi)⁻¹)
      (-(x * (2 / √Real.pi * Real.exp (-x ^ 2)))) x := by
  have h := (((hasDerivAt_id x).mul (hasDerivAt_id x)).neg.exp).mul_const (√Real.pi)⁻¹
  convert h using 1
  simp only [id]
  ring_nf

/-- The polynomial in front of the function in an antiderivative of its
antiderivative, `u²/2 + 1/4`, and the one in front of the bell, `u/2`. -/
def errorSquare (v : Option ℝ) : Option ℝ :=
  Value.add (Value.mul (Value.mul v v) (Value.inv (some ((2:ℤ):ℝ)))) (Value.inv (some ((4:ℤ):ℝ)))

def errorHalf (v : Option ℝ) : Option ℝ := Value.mul v (Value.inv (some ((2:ℤ):ℝ)))

private theorem errorSquare_apply (x : ℝ) : errorSquare (some x) = some (x * x * 2⁻¹ + 4⁻¹) := by
  simp [errorSquare, Value.add, Value.mul, Value.inv]

private theorem errorHalf_apply (x : ℝ) : errorHalf (some x) = some (x * 2⁻¹) := by
  simp [errorHalf, Value.mul, Value.inv]

/-- A factor that does not mention the axis around the second of two
factors: `f·(v·c)` is `(f·v)·c`, and `f·(c·v)` is `c·(f·v)`. It stands in
front of the result either way, as it does for a factor of the whole. -/
theorem IntervalTerms.insideRight {a b m : Option ℝ} {f v : ℝ → Option ℝ} {out : Option ℝ}
    (c : Option ℝ) (h : IntervalTerms a b m (fun x => Value.mul (f x) (v x)) out) :
    IntervalTerms a b m (fun x => Value.mul (f x) (Value.mul (v x) c)) (Value.mul c out) := by
  have e : (fun x => Value.mul (f x) (Value.mul (v x) c)) =
      fun x => Value.mul (Value.mul (f x) (v x)) c := funext fun x => by
    cases f x <;> cases v x <;> cases c <;> simp [Value.mul, mul_assoc]
  rw [e]
  exact IntervalTerms.factorRight c h

theorem IntervalTerms.insideLeft {a b m : Option ℝ} {f v : ℝ → Option ℝ} {out : Option ℝ}
    (c : Option ℝ) (h : IntervalTerms a b m (fun x => Value.mul (f x) (v x)) out) :
    IntervalTerms a b m (fun x => Value.mul (f x) (Value.mul c (v x))) (Value.mul c out) := by
  have e : (fun x => Value.mul (f x) (Value.mul c (v x))) =
      fun x => Value.mul c (Value.mul (f x) (v x)) := funext fun x => by
    cases f x <;> cases v x <;> cases c <;> simp [Value.mul, mul_left_comm]
  rw [e]
  exact IntervalTerms.factor c h

namespace HasPrimitive

/-- The error function: `u·erf(u) + exp(-u²)/√π`. -/
theorem erf : HasPrimitive Functions.erfR.apply
    (fun v => Value.add (Value.mul v (Functions.erfR.apply v)) (errorBell v)) := by
  refine ⟨Functions.erfR.value,
    fun x => x * Functions.erfR.value x + Real.exp (-(x * x)) * (√Real.pi)⁻¹, erf_apply,
    fun x => ?_, continuous_iff_continuousAt.2 fun x => (erf_hasDerivAt x).continuousAt,
    fun x => ?_⟩
  · show Value.add (Value.mul (some x) (Functions.erfR.apply (some x))) (errorBell (some x)) = _
    rw [erf_apply, errorBell_apply]; rfl
  · have h := ((hasDerivAt_id x).mul (erf_hasDerivAt x)).add (errorBell_deriv x)
    convert h using 1
    simp only [id]
    ring

/-- Its complement: `u·erfc(u) - exp(-u²)/√π`. -/
theorem erfc : HasPrimitive Functions.erfcR.apply
    (fun v => Value.add (Value.mul v (Functions.erfcR.apply v))
      (Value.mul (some ((-1:ℤ):ℝ)) (errorBell v))) := by
  refine ⟨Functions.erfcR.value,
    fun x => x * Functions.erfcR.value x + (-1) * (Real.exp (-(x * x)) * (√Real.pi)⁻¹), erfc_apply,
    fun x => ?_, continuous_iff_continuousAt.2 fun x => (erfc_hasDerivAt x).continuousAt,
    fun x => ?_⟩
  · show Value.add (Value.mul (some x) (Functions.erfcR.apply (some x)))
      (Value.mul (some ((-1:ℤ):ℝ)) (errorBell (some x))) = _
    rw [erfc_apply, errorBell_apply]; simp [Value.add, Value.mul]
  · have h := ((hasDerivAt_id x).mul (erfc_hasDerivAt x)).add ((errorBell_deriv x).const_mul (-1))
    convert h using 1
    simp only [id]
    ring

/-- The antiderivative of that of the error function:
`(u²/2+1/4)·erf(u) + u/2·exp(-u²)/√π`. -/
theorem erfSecond : HasPrimitive
    (fun v => Value.add (Value.mul v (Functions.erfR.apply v)) (errorBell v))
    (fun v => Value.add (Value.mul (errorSquare v) (Functions.erfR.apply v))
      (Value.mul (errorHalf v) (errorBell v))) := by
  have hc : Continuous fun x : ℝ =>
      x * Functions.erfR.value x + Real.exp (-(x * x)) * (√Real.pi)⁻¹ := by
    have he : Continuous Functions.erfR.value :=
      continuous_iff_continuousAt.2 fun x => (erf_hasDerivAt x).continuousAt
    fun_prop
  refine ⟨fun x => x * Functions.erfR.value x + Real.exp (-(x * x)) * (√Real.pi)⁻¹,
    fun x => (x * x * 2⁻¹ + 4⁻¹) * Functions.erfR.value x +
      x * 2⁻¹ * (Real.exp (-(x * x)) * (√Real.pi)⁻¹), fun x => ?_, fun x => ?_, hc, fun x => ?_⟩
  · show Value.add (Value.mul (some x) (Functions.erfR.apply (some x))) (errorBell (some x)) = _
    rw [erf_apply, errorBell_apply]; rfl
  · show Value.add (Value.mul (errorSquare (some x)) (Functions.erfR.apply (some x)))
      (Value.mul (errorHalf (some x)) (errorBell (some x))) = _
    rw [erf_apply, errorBell_apply, errorSquare_apply, errorHalf_apply]; rfl
  · have hq : HasDerivAt (fun y : ℝ => y * y * 2⁻¹ + 4⁻¹) x x := by
      have h := (((hasDerivAt_id x).mul (hasDerivAt_id x)).mul_const (2⁻¹ : ℝ)).add_const (4⁻¹ : ℝ)
      convert h using 1
      simp only [id]; ring
    have hh : HasDerivAt (fun y : ℝ => y * 2⁻¹) (2⁻¹ : ℝ) x := by
      simpa using (hasDerivAt_id x).mul_const (2⁻¹ : ℝ)
    have h := (hq.mul (erf_hasDerivAt x)).add (hh.mul (errorBell_deriv x))
    convert h using 1
    have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
    have hx : -x ^ 2 = -(x * x) := by ring
    rw [hx]
    field_simp
    ring

/-- The same of the complement: `(u²/2+1/4)·erfc(u) - u/2·exp(-u²)/√π`. -/
theorem erfcSecond : HasPrimitive
    (fun v => Value.add (Value.mul v (Functions.erfcR.apply v))
      (Value.mul (some ((-1:ℤ):ℝ)) (errorBell v)))
    (fun v => Value.add (Value.mul (errorSquare v) (Functions.erfcR.apply v))
      (Value.mul (some ((-1:ℤ):ℝ)) (Value.mul (errorHalf v) (errorBell v)))) := by
  have hc : Continuous fun x : ℝ =>
      x * Functions.erfcR.value x + (-1) * (Real.exp (-(x * x)) * (√Real.pi)⁻¹) := by
    have he : Continuous Functions.erfcR.value :=
      continuous_iff_continuousAt.2 fun x => (erfc_hasDerivAt x).continuousAt
    fun_prop
  refine ⟨fun x => x * Functions.erfcR.value x + (-1) * (Real.exp (-(x * x)) * (√Real.pi)⁻¹),
    fun x => (x * x * 2⁻¹ + 4⁻¹) * Functions.erfcR.value x +
      (-1) * (x * 2⁻¹ * (Real.exp (-(x * x)) * (√Real.pi)⁻¹)), fun x => ?_, fun x => ?_, hc,
    fun x => ?_⟩
  · show Value.add (Value.mul (some x) (Functions.erfcR.apply (some x)))
      (Value.mul (some ((-1:ℤ):ℝ)) (errorBell (some x))) = _
    rw [erfc_apply, errorBell_apply]; simp [Value.add, Value.mul]
  · show Value.add (Value.mul (errorSquare (some x)) (Functions.erfcR.apply (some x)))
      (Value.mul (some ((-1:ℤ):ℝ)) (Value.mul (errorHalf (some x)) (errorBell (some x)))) = _
    rw [erfc_apply, errorBell_apply, errorSquare_apply, errorHalf_apply]; simp [Value.add, Value.mul]
  · have hq : HasDerivAt (fun y : ℝ => y * y * 2⁻¹ + 4⁻¹) x x := by
      have h := (((hasDerivAt_id x).mul (hasDerivAt_id x)).mul_const (2⁻¹ : ℝ)).add_const (4⁻¹ : ℝ)
      convert h using 1
      simp only [id]; ring
    have hh : HasDerivAt (fun y : ℝ => y * 2⁻¹) (2⁻¹ : ℝ) x := by
      simpa using (hasDerivAt_id x).mul_const (2⁻¹ : ℝ)
    have h := (hq.mul (erfc_hasDerivAt x)).add ((hh.mul (errorBell_deriv x)).const_mul (-1))
    convert h using 1
    have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
    have hx : -x ^ 2 = -(x * x) := by ring
    rw [hx]
    field_simp
    ring

end HasPrimitive

namespace HasPrimitive

/-- A function of degree one in the axis times a function with an
antiderivative that has one too, at an affine phase: by parts, once. The
coefficients of both are partial; at a slope of zero the phase is constant. -/
theorem linear {w P₁ P₂} (h₁ : HasPrimitive w P₁) (h₂ : HasPrimitive P₁ P₂)
    (hw : w none = none) (hP₁ : P₁ none = none) (hP₂ : P₂ none = none)
    (phase F : Option ℝ → Option ℝ) {C A c0 c1 l u m : Option ℝ}
    (hf : Quadratic (fun x => phase (some x)) (some C) (some A) none)
    (hF : Quadratic (fun x => F (some x)) (some c0) (some c1) none) :
    IntervalTerms l u m (fun x => Value.mul (F (some x)) (w (phase (some x))))
      (Binding.conditionalValue (Value.nonzero A)
        (Value.mul (Value.inv A) (Value.add
          (Value.add (Value.mul (F u) (P₁ (phase u))) (Value.mul m (Value.mul (F l) (P₁ (phase l)))))
          (Value.mul m (Value.mul c1 (Value.mul (Value.inv A)
            (Value.add (P₂ (phase u)) (Value.mul m (P₂ (phase l)))))))))
        (Value.mul (w C) (Value.add (Value.mul c0 (Value.add u (Value.mul m l)))
          (Value.mul (Value.mul c1 (Value.inv (some ((2:ℤ):ℝ))))
            (Value.add (Value.mul u u) (Value.mul m (Value.mul l l))))))) := by
  have eqn (x : ℝ) : phase (some x) = Value.add C (Value.mul A (some x)) := by
    rw [hf.equation]
    cases C <;> cases A <;> simp [coefValue, Value.mul, Value.add]
  have eqF (x : ℝ) : F (some x) = Value.add c0 (Value.mul c1 (some x)) := by
    rw [hF.equation]
    cases c0 <;> cases c1 <;> simp [coefValue, Value.mul, Value.add]
  have right (y : Option ℝ) : Value.mul y none = none := by cases y <;> rfl
  rcases A with _ | a
  · apply IntervalTerms.undefined
    intro x
    rw [eqn]
    cases C <;> simp [Value.add, Value.mul, hw, right]
  rcases C with _ | c
  · have src (x : ℝ) : Value.mul (F (some x)) (w (phase (some x))) = none := by
      rw [eqn]; simp [Value.add, hw, right]
    apply IntervalTerms.missing src
    intro i j hi hj hm
    subst hi hj hm
    by_cases ha : a = 0 <;>
      simp [Value.nonzero, Value.inv, ha, Binding.conditionalValue, eqn, Value.add, Value.mul, hw,
        hP₁, hP₂, right]
  rcases c0 with _ | k0
  · have src (x : ℝ) : Value.mul (F (some x)) (w (phase (some x))) = none := by
      rw [eqF]; rfl
    apply IntervalTerms.missing src
    intro i j hi hj hm
    subst hi hj hm
    by_cases ha : a = 0 <;>
      simp [Value.nonzero, Value.inv, ha, Binding.conditionalValue, eqF, Value.add, Value.mul, right]
  rcases c1 with _ | k1
  · have src (x : ℝ) : Value.mul (F (some x)) (w (phase (some x))) = none := by
      rw [eqF]; rfl
    apply IntervalTerms.missing src
    intro i j hi hj hm
    subst hi hj hm
    by_cases ha : a = 0 <;>
      simp [Value.nonzero, Value.inv, ha, Binding.conditionalValue, eqF, Value.add, Value.mul, right]
  obtain ⟨g, H₁, src, out₁, cont, deriv₁⟩ := h₁
  obtain ⟨g₂, H₂, src₂, out₂, _, deriv₂⟩ := h₂
  have same (y : ℝ) : g₂ y = H₁ y := by
    have h := (src₂ y).symm.trans (out₁ y)
    exact Option.some.inj h
  have point (x : ℝ) : Value.mul (F (some x)) (w (phase (some x))) =
      some ((k0 + k1 * x) * g (c + a * x)) := by
    rw [eqn, eqF]
    simp only [Value.add, Value.mul]
    rw [src]
  have contF : Continuous fun x : ℝ => (k0 + k1 * x) * g (c + a * x) :=
    (continuous_const.add (continuous_const.mul continuous_id)).mul
      (cont.comp (continuous_const.add (continuous_const.mul continuous_id)))
  apply IntervalTerms.value point contF
  intro i j hi hj hm
  subst hi hj hm
  by_cases ha : a = 0
  · subst a
    have d (x : ℝ) : HasDerivAt (fun z : ℝ => (k0 * z + k1 * 2⁻¹ * (z * z)) * g c)
        ((k0 + k1 * x) * g (c + 0 * x)) x := by
      have p : HasDerivAt (fun z : ℝ => k0 * z + k1 * 2⁻¹ * (z * z)) (k0 + k1 * x) x := by
        have h := ((hasDerivAt_id x).const_mul k0).add
          (((hasDerivAt_id x).mul (hasDerivAt_id x)).const_mul (k1 * 2⁻¹))
        convert h using 1
        simp only [id]; ring
      convert p.mul_const (g c) using 1
      simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x) (contF.intervalIntegrable _ _)]
    simp [Value.nonzero, Binding.conditionalValue, Value.add, Value.mul, Value.inv, src]
    ring
  · have d (x : ℝ) : HasDerivAt
        (fun z : ℝ => a⁻¹ * ((k0 + k1 * z) * H₁ (c + a * z)) - k1 * (a⁻¹ * (a⁻¹ * H₂ (c + a * z))))
        ((k0 + k1 * x) * g (c + a * x)) x := by
      have p : HasDerivAt (fun z : ℝ => c + a * z) a x := by
        simpa using (((hasDerivAt_id x).const_mul a).const_add c)
      have q : HasDerivAt (fun z : ℝ => k0 + k1 * z) k1 x := by
        simpa using (((hasDerivAt_id x).const_mul k1).const_add k0)
      have e₁ := (deriv₁ (c + a * x)).comp x p
      have e₂ := (deriv₂ (c + a * x)).comp x p
      rw [same] at e₂
      have h := ((q.mul e₁).const_mul a⁻¹).sub ((e₂.const_mul a⁻¹).const_mul a⁻¹ |>.const_mul k1)
      convert h using 1
      simp only [Function.comp]
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x) (contF.intervalIntegrable _ _)]
    simp [Value.nonzero, Value.inv, ha, Binding.conditionalValue, eqn, eqF, Value.add, Value.mul, out₁, out₂]
    ring


/-- Consecutive primitives of the error function. Given consecutive
primitives f and g, the next one is (x g(x) + f(x)/2) / (n+2). These are
ordinary expressions, so each stage of a repeated integral can use
`parameters` even for missing coefficients and zero slopes. -/
def errorPair : ℕ → (Option ℝ → Option ℝ) × (Option ℝ → Option ℝ)
  | 0 => (Functions.erfR.apply, fun v => Value.add (Value.mul v (Functions.erfR.apply v)) (errorBell v))
  | n+1 =>
      let p := errorPair n
      (p.2, fun v => Value.mul (Value.inv (some (((n+2 : ℕ) : ℤ) : ℝ)))
        (Value.add (Value.mul v (p.2 v)) (Value.mul (Value.inv (some ((2:ℤ):ℝ))) (p.1 v))))

private theorem errorDerivatives (n : ℕ) :
    ∃ f g : ℝ → ℝ, (∀ x, (errorPair n).1 (some x) = some (f x)) ∧
      (∀ x, (errorPair n).2 (some x) = some (g x)) ∧
      (∀ x, HasDerivAt f (2 * (((n:ℝ)+1) * g x - x * f x)) x) ∧
      ∀ x, HasDerivAt g (f x) x := by
  induction n with
  | zero =>
    obtain ⟨f,g,hf,hg,_,d⟩ := erf
    refine ⟨f,g,hf,hg,?_,d⟩
    intro x
    have hf' : f = Functions.erfR.value := funext fun y =>
      Option.some.inj ((hf y).symm.trans (erf_apply y))
    subst f
    have e := hg x
    change Value.add (Value.mul (some x) (Functions.erfR.apply (some x))) (errorBell (some x)) = _ at e
    rw [erf_apply,errorBell_apply] at e
    have eq := Option.some.inj e
    change x * Functions.erfR.value x + Real.exp (-(x*x)) * (√Real.pi)⁻¹ = g x at eq
    rw [←eq]
    convert erf_hasDerivAt x using 1
    push_cast
    rw [pow_two]
    ring
  | succ n ih =>
    obtain ⟨f,g,hf,hg,df,dg⟩ := ih
    refine ⟨g, fun x => ((n:ℝ)+2)⁻¹ * (x*g x + 2⁻¹ * f x), hg, ?_, ?_, ?_⟩
    · intro x
      simp only [errorPair, hf, hg]
      have h : (n:ℝ)+2 ≠ 0 := by positivity
      simp [Value.add, Value.mul, Value.inv, h]
    · intro x
      convert dg x using 1
      push_cast
      have h : (n:ℝ)+2 ≠ 0 := by positivity
      field_simp
      ring
    · intro x
      have h := (((hasDerivAt_id x).mul (dg x)).add ((df x).const_mul (2⁻¹:ℝ))).const_mul ((n:ℝ)+2)⁻¹
      convert h using 1
      simp only [id]
      have hp : (n:ℝ)+2 ≠ 0 := by positivity
      field_simp
      ring

theorem errorIterate (n : ℕ) :
    HasPrimitive (errorPair n).1 (errorPair n).2 := by
  obtain ⟨f,g,hf,hg,df,dg⟩ := errorDerivatives n
  exact ⟨f,g,hf,hg,continuous_iff_continuousAt.2 fun x => (df x).continuousAt,dg⟩

/-- Above the first primitive, integrate erfc as 1 − erf. This exposes
the polynomial part to cancellation across successive endpoint differences. -/
def errorTail (n : ℕ) (v : Option ℝ) : Option ℝ :=
  match n with
  | 0 => Functions.erfcR.apply v
  | 1 => Value.add (Value.mul v (Functions.erfcR.apply v))
      (Value.mul (some ((-1:ℤ):ℝ)) (errorBell v))
  | k+2 =>
    Value.add (Value.mul (v.map (fun x => x^(k+2)))
      (Value.inv (some (((k+2).factorial : ℤ) : ℝ))))
      (Value.mul (some ((-1:ℤ):ℝ)) ((errorPair (k+2)).1 v))

private theorem errorTail_apply (n : ℕ) (x u : ℝ) (h : (errorPair n).1 (some x) = some u) :
    errorTail n (some x) = some (x^n * (n.factorial : ℝ)⁻¹ - u) := by
  match n with
  | 0 =>
    change Functions.erfR.apply (some x) = some u at h
    rw [erf_apply] at h
    cases h
    rw [errorTail, erfc_apply]
    simp [Functions.erfcR]
  | 1 =>
    change Value.add (Value.mul (some x) (Functions.erfR.apply (some x)))
      (errorBell (some x)) = some u at h
    rw [erf_apply, errorBell_apply] at h
    simp [Value.add, Value.mul] at h
    rw [←h]
    rw [errorTail, erfc_apply, errorBell_apply]
    simp [Functions.erfcR, Value.add, Value.mul]
    ring
  | k+2 =>
    rw [errorTail, h]
    have hne : ((k+2).factorial : ℝ) ≠ 0 := by positivity
    simp [Value.add, Value.mul, Value.inv, hne, sub_eq_add_neg]

theorem errorTailIterate (n : ℕ) : HasPrimitive (errorTail n) (errorTail (n+1)) := by
  obtain ⟨f,g,hf,hg,cont,dg⟩ := errorIterate n
  refine ⟨fun x => x^n * (n.factorial : ℝ)⁻¹ - f x,
    fun x => x^(n+1) * ((n+1).factorial : ℝ)⁻¹ - g x,
    fun x => errorTail_apply n x _ (hf x), fun x => errorTail_apply (n+1) x _ (hg x), ?_, ?_⟩
  · exact (continuous_id.pow n |>.mul continuous_const).sub cont
  · intro x
    have p : HasDerivAt (fun t : ℝ => t^(n+1) * ((n+1).factorial : ℝ)⁻¹)
        (x^n * (n.factorial : ℝ)⁻¹) x := by
      convert (hasDerivAt_pow (n+1) x).mul_const (((n+1).factorial : ℝ)⁻¹) using 1
      rw [Nat.factorial_succ, Nat.add_sub_cancel]
      push_cast
      have h : (n:ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    exact p.sub (dg x)

/-- Do not rely on reducing a reciprocal of a real numeral when the phase
is absent. The other factors already make the value absent. -/
theorem errorPair_none (n : ℕ) :
    (errorPair n).1 none = none ∧ (errorPair n).2 none = none := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    simp only [errorPair, ih.1, ih.2]
    cases Value.inv (some (((n+2 : ℕ) : ℤ) : ℝ)) <;> rfl

theorem errorTail_none (n : ℕ) : errorTail n none = none := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | k+2 =>
    rw [errorTail, (errorPair_none _).1]
    rfl

end HasPrimitive
end QSym.Distribution.StepSource
