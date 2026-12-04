import QSym.DistributionRatio
import QSym.BindingEval
import Mathlib.MeasureTheory.Function.Jacobian

/-!
The axis reflected at a point, or moved by it. `x ↦ s - x` and `x ↦ x + s`
map the Lebesgue measure to itself, so the mass of a weight is that of the
weight at the reflected axis, or at the moved one. A value that mentions the
axis as `a - x` or as `x + a` for a term `a` that is defined, the logarithm
`log(a - x)`, is then a value of the axis itself. `y ↦ q * (y - s)` scales
the measure by `|q|`: a value of `c * x + a` is one of the axis at
`(y - a) / c`, and the mass is that of the new weight over `|c|`, the factor
standing in the weight.

The step is stated for the syntax of the weight as well, with the new weight
computed from the old one by substitution: a certificate names the weight and
the term, and the checker compares syntax as for an application.

`y ↦ exp y` maps the line onto the positive axis, with the derivative
`exp y`. So the mass of a weight that is zero up to zero is that of
`exp y` times the weight at `exp y`: a value of `log x` is then one of the
axis itself.
-/

namespace QSym.Distribution.StepSource
open MeasureTheory

/-- A partial integral over the line does not change when the integrand is
reflected at a point. -/
theorem partialIntegral_reflect (s : ℝ) (f : ℝ → Option ℝ) :
    partialIntegral volume (fun y => f (s - y)) = partialIntegral volume f := by
  have hdef : (∀ y, Value.Defined (f (s - y))) ↔ ∀ x, Value.Defined (f x) :=
    ⟨fun h x => by simpa using h (s - x), fun h y => h (s - y)⟩
  have hint : Integrable (fun y => (f (s - y)).getD 0) volume ↔
      Integrable (fun x => (f x).getD 0) volume :=
    ⟨fun h => by simpa using h.comp_sub_left s, fun h => h.comp_sub_left s⟩
  by_cases h : (∀ x, Value.Defined (f x)) ∧ Integrable (fun x => (f x).getD 0) volume
  · rw [partialIntegral_valid volume f h.1 h.2,
      partialIntegral_valid volume _ (hdef.2 h.1) (hint.2 h.2)]
    congr 1
    exact integral_sub_left_eq_self (fun x => (f x).getD 0) volume s
  · rw [show partialIntegral volume f = none from if_neg h,
      show partialIntegral volume (fun y => f (s - y)) = none from
        if_neg fun h' => h ⟨hdef.1 h'.1, hint.1 h'.2⟩]

/-- A partial integral over the line at the axis scaled by a factor other
than zero and moved: the integral of the absolute value of the factor times
the integrand at `q * (y - s)`. -/
theorem partialIntegral_scaled {q : ℝ} (hq : q ≠ 0) (s : ℝ) (f : ℝ → Option ℝ) :
    partialIntegral volume (fun y => Value.mul (some |q|) (f (q * (y - s)))) =
      partialIntegral volume f := by
  have hg : ∀ y, (Value.mul (some |q|) (f (q * (y - s)))).getD 0 =
      |q| * (f (q * (y - s))).getD 0 := by
    intro y
    cases f (q * (y - s)) <;> simp [Value.mul]
  have hdef : (∀ y, Value.Defined (Value.mul (some |q|) (f (q * (y - s))))) ↔
      ∀ x, Value.Defined (f x) := by
    constructor
    · intro h x
      have hx := h (x / q + s)
      rw [show q * (x / q + s - s) = x by rw [add_sub_cancel_right]; field_simp] at hx
      cases hf : f x with
      | none => rw [hf] at hx; obtain ⟨r, hr⟩ := hx; cases hr
      | some r => exact ⟨r, rfl⟩
    · intro h y
      obtain ⟨r, hr⟩ := h (q * (y - s))
      exact ⟨|q| * r, by rw [hr]; rfl⟩
  have hint : Integrable (fun y => (Value.mul (some |q|) (f (q * (y - s)))).getD 0) volume ↔
      Integrable (fun x => (f x).getD 0) volume := by
    simp only [hg]
    constructor
    · intro h
      have h0 : Integrable (fun y => (f (q * (y - s))).getD 0) volume := by
        have := h.const_mul |q|⁻¹
        simpa [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.2 hq)] using this
      have h1 : Integrable (fun y => (f (q * y)).getD 0) volume := by
        simpa using h0.comp_add_right s
      exact (integrable_comp_mul_left_iff (fun x => (f x).getD 0) hq).1 h1
    · intro h
      exact (((integrable_comp_mul_left_iff (fun x => (f x).getD 0) hq).2 h).comp_sub_right s).const_mul _
  by_cases h : (∀ x, Value.Defined (f x)) ∧ Integrable (fun x => (f x).getD 0) volume
  · rw [partialIntegral_valid volume f h.1 h.2,
      partialIntegral_valid volume _ (hdef.2 h.1) (hint.2 h.2)]
    congr 1
    simp only [hg]
    rw [integral_const_mul, integral_sub_right_eq_self (fun y => (f (q * y)).getD 0) s,
      Measure.integral_comp_mul_left (fun x => (f x).getD 0) q, smul_eq_mul, ← mul_assoc, abs_inv,
      mul_inv_cancel₀ (abs_ne_zero.2 hq), one_mul]
  · rw [show partialIntegral volume f = none from if_neg h,
      show partialIntegral volume (fun y => Value.mul (some |q|) (f (q * (y - s)))) = none from
        if_neg fun h' => h ⟨hdef.1 h'.1, hint.1 h'.2⟩]

/-- A partial integral over the line of a weight that is zero up to zero:
the integral of the exponential of the axis times the weight there. -/
theorem partialIntegral_exponential (f : ℝ → Option ℝ) (h0 : ∀ x, x ≤ 0 → f x = some 0) :
    partialIntegral volume (fun y => Value.mul (some (Real.exp y)) (f (Real.exp y))) =
      partialIntegral volume f := by
  have hg : ∀ y, (Value.mul (some (Real.exp y)) (f (Real.exp y))).getD 0 =
      Real.exp y * (f (Real.exp y)).getD 0 := by
    intro y
    cases f (Real.exp y) <;> simp [Value.mul]
  have hdef : (∀ y, Value.Defined (Value.mul (some (Real.exp y)) (f (Real.exp y)))) ↔
      ∀ x, Value.Defined (f x) := by
    constructor
    · intro h x
      by_cases hx : 0 < x
      · have hy := h (Real.log x)
        rw [Real.exp_log hx] at hy
        cases hf : f x with
        | none => rw [hf] at hy; obtain ⟨r, hr⟩ := hy; cases hr
        | some r => exact ⟨r, rfl⟩
      · exact ⟨0, h0 x (not_lt.1 hx)⟩
    · intro h y
      obtain ⟨r, hr⟩ := h (Real.exp y)
      exact ⟨Real.exp y * r, by rw [hr]; rfl⟩
  have hzero : ∀ x, x ≤ 0 → (f x).getD 0 = 0 := fun x hx => by rw [h0 x hx]; rfl
  have himage : Real.exp '' Set.univ = Set.Ioi 0 := by rw [Set.image_univ, Real.range_exp]
  have hderiv : ∀ x ∈ (Set.univ : Set ℝ), HasDerivWithinAt Real.exp (Real.exp x) Set.univ x :=
    fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt
  have hinj : Set.InjOn Real.exp Set.univ := Real.exp_injective.injOn
  have hon : IntegrableOn (fun x => (f x).getD 0) (Set.Ioi 0) volume ↔
      Integrable (fun x => (f x).getD 0) volume := by
    constructor
    · intro h
      have hleft : IntegrableOn (fun x => (f x).getD 0) (Set.Iic 0) volume :=
        (integrableOn_zero (μ := volume) (s := Set.Iic 0)).congr_fun
          (fun x hx => (hzero x hx).symm) measurableSet_Iic
      have hu := hleft.union h
      rwa [Set.Iic_union_Ioi, integrableOn_univ] at hu
    · exact fun h => h.integrableOn
  have hint : Integrable (fun y => (Value.mul (some (Real.exp y)) (f (Real.exp y))).getD 0)
      volume ↔ Integrable (fun x => (f x).getD 0) volume := by
    simp only [hg]
    rw [← hon, ← himage, integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
      hderiv hinj, integrableOn_univ]
    simp [abs_of_pos (Real.exp_pos _)]
  by_cases h : (∀ x, Value.Defined (f x)) ∧ Integrable (fun x => (f x).getD 0) volume
  · rw [partialIntegral_valid volume f h.1 h.2,
      partialIntegral_valid volume _ (hdef.2 h.1) (hint.2 h.2)]
    congr 1
    simp only [hg]
    have h1 : ∫ x in Set.Ioi 0, (f x).getD 0 = ∫ x, (f x).getD 0 :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hzero x (not_lt.1 hx)
    have h2 := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hderiv hinj
      (fun x => (f x).getD 0)
    rw [himage, h1] at h2
    rw [h2, Measure.restrict_univ]
    simp [abs_of_pos (Real.exp_pos _)]
  · rw [show partialIntegral volume f = none from if_neg h,
      show partialIntegral volume (fun y => Value.mul (some (Real.exp y)) (f (Real.exp y))) = none
        from if_neg fun h' => h ⟨hdef.1 h'.1, hint.1 h'.2⟩]

end QSym.Distribution.StepSource

namespace QSym.Distribution.DensityProgram
open MeasureTheory

/-- The mass of a weight is that of the weight at the axis reflected at a
term that is defined: `G` is the weight as a function of the partial value
of the axis, and `m` the literal minus one of the frontend. -/
theorem mass_reflect (G : Option ℝ → Option ℝ) {σ m : Option ℝ} {d : Option Bool}
    (hσ : Domain.Correct σ d) (hd : d = some true)
    (hm : m = some (Numeric.denote (s := .real) (-1 : ℚ))) :
    massValue (DensityProgram.weight (fun x : ℝ => G (some x)) .lebesgue).presentation =
      massValue (DensityProgram.weight
        (fun y : ℝ => G (Value.add σ (Value.mul m (some y)))) .lebesgue).presentation := by
  have hw : ∀ w : ℝ → Option ℝ,
      massValue (DensityProgram.weight w .lebesgue).presentation = partialIntegral volume w := by
    intro w
    rw [mass_bridge, DensityProgram.mass, Model.densityMassValue_eq]
    have he : (DensityProgram.weight w .lebesgue).density = w := by
      funext x
      simp only [DensityProgram.density, Value.mul_one_left]
    rw [he]
    rfl
  rw [hw, hw]
  obtain ⟨s, rfl⟩ : ∃ s, σ = some s := by
    cases σ with
    | none =>
      rw [hd] at hσ
      simp [Domain.Correct] at hσ
    | some s => exact ⟨s, rfl⟩
  subst hm
  have he : (fun y : ℝ => G (Value.add (some s)
      (Value.mul (some (Numeric.denote (s := .real) (-1 : ℚ))) (some y)))) =
      fun y => (fun x : ℝ => G (some x)) (s - y) := by
    funext y
    simp [Value.add, Value.mul, Numeric.denote, sub_eq_add_neg]
  rw [he]
  exact (StepSource.partialIntegral_reflect s fun x : ℝ => G (some x)).symm

/-- The same at the axis moved by such a term. -/
theorem mass_shift (G : Option ℝ → Option ℝ) {σ m : Option ℝ} {d : Option Bool}
    (hσ : Domain.Correct σ d) (hd : d = some true)
    (hm : m = some (Numeric.denote (s := .real) (-1 : ℚ))) :
    massValue (DensityProgram.weight (fun x : ℝ => G (some x)) .lebesgue).presentation =
      massValue (DensityProgram.weight
        (fun y : ℝ => G (Value.add (some y) (Value.mul m σ))) .lebesgue).presentation := by
  have hw : ∀ w : ℝ → Option ℝ,
      massValue (DensityProgram.weight w .lebesgue).presentation = partialIntegral volume w := by
    intro w
    rw [mass_bridge, DensityProgram.mass, Model.densityMassValue_eq]
    have he : (DensityProgram.weight w .lebesgue).density = w := by
      funext x
      simp only [DensityProgram.density, Value.mul_one_left]
    rw [he]
    rfl
  rw [hw, hw]
  obtain ⟨s, rfl⟩ : ∃ s, σ = some s := by
    cases σ with
    | none =>
      rw [hd] at hσ
      simp [Domain.Correct] at hσ
    | some s => exact ⟨s, rfl⟩
  subst hm
  have he : (fun y : ℝ => G (Value.add (some y)
      (Value.mul (some (Numeric.denote (s := .real) (-1 : ℚ))) (some s)))) =
      fun y => (fun x : ℝ => G (some x)) (y + -s) := by
    funext y
    simp [Value.add, Value.mul, Numeric.denote]
  rw [he]
  exact (StepSource.partialIntegral_translate (-s) fun x : ℝ => G (some x)).symm

/-- The mass of a weight is that of the absolute value of a rational number
other than zero times the weight at the axis moved by a term that is defined
and scaled by the number: `G` is the weight as a function of the partial
value of the axis, `m` the literal minus one, `k` the number and `r` its
absolute value. -/
theorem mass_scaled (G : Option ℝ → Option ℝ) {σ m k r : Option ℝ} {d : Option Bool} (q p : ℚ)
    (hq : q ≠ 0) (hp : p = |q|) (hσ : Domain.Correct σ d) (hd : d = some true)
    (hm : m = some (Numeric.denote (s := .real) (-1 : ℚ)))
    (hk : k = some (Numeric.denote (s := .real) q))
    (hr : r = some (Numeric.denote (s := .real) p)) :
    massValue (DensityProgram.weight (fun x : ℝ => G (some x)) .lebesgue).presentation =
      massValue (DensityProgram.weight (fun y : ℝ =>
        Value.mul r (G (Value.mul k (Value.add (some y) (Value.mul m σ))))) .lebesgue).presentation := by
  have hw : ∀ w : ℝ → Option ℝ,
      massValue (DensityProgram.weight w .lebesgue).presentation = partialIntegral volume w := by
    intro w
    rw [mass_bridge, DensityProgram.mass, Model.densityMassValue_eq]
    have he : (DensityProgram.weight w .lebesgue).density = w := by
      funext x
      simp only [DensityProgram.density, Value.mul_one_left]
    rw [he]
    rfl
  rw [hw, hw]
  obtain ⟨s, rfl⟩ : ∃ s, σ = some s := by
    cases σ with
    | none =>
      rw [hd] at hσ
      simp [Domain.Correct] at hσ
    | some s => exact ⟨s, rfl⟩
  subst hm hk hr hp
  have hq' : ((q : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hq
  have he : (fun y : ℝ => Value.mul (some (Numeric.denote (s := .real) |q|))
      (G (Value.mul (some (Numeric.denote (s := .real) q)) (Value.add (some y)
        (Value.mul (some (Numeric.denote (s := .real) (-1 : ℚ))) (some s)))))) =
      fun y => Value.mul (some |(q : ℝ)|) ((fun x : ℝ => G (some x)) ((q : ℝ) * (y - s))) := by
    funext y
    simp [Value.add, Value.mul, Numeric.denote, sub_eq_add_neg]
  rw [he]
  exact (StepSource.partialIntegral_scaled hq' s fun x : ℝ => G (some x)).symm

/-- The mass of a weight that is zero up to zero is that of the exponential
of the axis times the weight there: `G` is the weight as a function of the
partial value of the axis. -/
theorem mass_exponential (G : Option ℝ → Option ℝ) (h0 : ∀ x : ℝ, x ≤ 0 → G (some x) = some 0) :
    massValue (DensityProgram.weight (fun x : ℝ => G (some x)) .lebesgue).presentation =
      massValue (DensityProgram.weight (fun y : ℝ =>
        Value.mul (Functions.expR.apply (some y)) (G (Functions.expR.apply (some y))))
        .lebesgue).presentation := by
  have hw : ∀ w : ℝ → Option ℝ,
      massValue (DensityProgram.weight w .lebesgue).presentation = partialIntegral volume w := by
    intro w
    rw [mass_bridge, DensityProgram.mass, Model.densityMassValue_eq]
    have he : (DensityProgram.weight w .lebesgue).density = w := by
      funext x
      simp only [DensityProgram.density, Value.mul_one_left]
    rw [he]
    rfl
  rw [hw, hw]
  have he : (fun y : ℝ => Value.mul (Functions.expR.apply (some y))
      (G (Functions.expR.apply (some y)))) =
      fun y => Value.mul (some (Real.exp y)) ((fun x : ℝ => G (some x)) (Real.exp y)) := by
    funext y
    simp [Function1.apply, Functions.expR]
  rw [he]
  exact (StepSource.partialIntegral_exponential (fun x : ℝ => G (some x)) h0).symm

/-- A value is zero where the axis is up to zero if its mask by that is the
literal zero: what the certificates of the scalar simplifier say of the
weight under the mask `[x≤0]`. -/
theorem zero_up_to {v z o : Option ℝ} {x : ℝ} (hx : x ≤ 0)
    (hz : z = some (Numeric.denote (s := .real) (0 : ℚ)))
    (ho : o = some (Numeric.denote (s := .real) (0 : ℚ)))
    (h : Value.mask (Value.le (some x) z) v = o) : v = some 0 := by
  subst hz ho
  have hle : Value.le (some x) (some (Numeric.denote (s := .real) (0 : ℚ))) = some true := by
    simp [Value.le, Numeric.denote, hx]
  rw [hle] at h
  have hv : Value.mask (some true) v = v := by cases v <;> rfl
  rw [hv] at h
  rw [h]
  simp [Numeric.denote]

end QSym.Distribution.DensityProgram

namespace QSym.Binding

/-- The innermost variable replaced by a term of its own scope. -/
def Substitution.head (x : Expr (a :: Γ) a) : Substitution (a :: Γ) (a :: Γ)
  | _, .here => x
  | _, .there v => .var (.there v)

theorem Expr.eval_head (b : Expr (a :: Γ) c) (x : Expr (a :: Γ) a) (ξ : QSym.Env) (ρ : Env Γ)
    (y : Option a.denote) :
    (b.subst (Substitution.head x)).eval ξ (ρ.cons y) =
      b.eval ξ (ρ.cons (x.eval ξ (ρ.cons y))) := by
  rw [Expr.eval_subst]
  apply congrArg (fun (env : Env (a :: Γ)) => b.eval ξ env)
  funext s w
  cases w <;> rfl

namespace Reduction

/-- The mass of a weight over the line at the axis reflected at a term that
is defined. The new weight is the old one with `s + c * x` for the axis, as
syntax, so that a certificate names the weight and the two terms only. -/
theorem massReflected (b : Expr (.scalar .real :: Γ) (.scalar .real)) (s c : QSym.Expr .real)
    {d : QSym.Env → Option Bool}
    (hs : ∀ ξ, Domain.Correct (s.eval ξ) (d ξ)) (hd : ∀ ξ, d ξ = some true)
    (hc : ∀ ξ, c.eval ξ = some (Numeric.denote (s := .real) (-1 : ℚ))) :
    Reduction (.unary (b := .scalar .real) Distribution.massValue
        (.binary (c := .distribution (.scalar .real)) Distribution.weightValue (.lam b)
          (.constant (a := .distribution (.scalar .real)) Distribution.lebesgueValue)))
      (.unary Distribution.massValue
        (.binary (c := .distribution (.scalar .real)) Distribution.weightValue
          (.lam (b.subst (Substitution.head
            (.binary Value.add (.scalar s) (.binary Value.mul (.scalar c) (.var .here))))))
          (.constant (a := .distribution (.scalar .real)) Distribution.lebesgueValue))) :=
  .ofEq fun ξ ρ => by
    change Distribution.massValue (Distribution.DensityProgram.weight
        (fun x : ℝ => b.eval ξ (ρ.cons (some x))) .lebesgue).presentation =
      Distribution.massValue (Distribution.DensityProgram.weight
        (fun y : ℝ => (b.subst (Substitution.head
          (.binary Value.add (.scalar s) (.binary Value.mul (.scalar c) (.var .here))))).eval ξ
            (ρ.cons (some y))) .lebesgue).presentation
    simp only [Expr.eval_head]
    exact Distribution.DensityProgram.mass_reflect (G := fun o => b.eval ξ (ρ.cons o))
      (hs ξ) (hd ξ) (hc ξ)

/-- The same at the axis moved by such a term: `x + c * s` for the axis. -/
theorem massShifted (b : Expr (.scalar .real :: Γ) (.scalar .real)) (s c : QSym.Expr .real)
    {d : QSym.Env → Option Bool}
    (hs : ∀ ξ, Domain.Correct (s.eval ξ) (d ξ)) (hd : ∀ ξ, d ξ = some true)
    (hc : ∀ ξ, c.eval ξ = some (Numeric.denote (s := .real) (-1 : ℚ))) :
    Reduction (.unary (b := .scalar .real) Distribution.massValue
        (.binary (c := .distribution (.scalar .real)) Distribution.weightValue (.lam b)
          (.constant (a := .distribution (.scalar .real)) Distribution.lebesgueValue)))
      (.unary Distribution.massValue
        (.binary (c := .distribution (.scalar .real)) Distribution.weightValue
          (.lam (b.subst (Substitution.head
            (.binary Value.add (.var .here) (.binary Value.mul (.scalar c) (.scalar s))))))
          (.constant (a := .distribution (.scalar .real)) Distribution.lebesgueValue))) :=
  .ofEq fun ξ ρ => by
    change Distribution.massValue (Distribution.DensityProgram.weight
        (fun x : ℝ => b.eval ξ (ρ.cons (some x))) .lebesgue).presentation =
      Distribution.massValue (Distribution.DensityProgram.weight
        (fun y : ℝ => (b.subst (Substitution.head
          (.binary Value.add (.var .here) (.binary Value.mul (.scalar c) (.scalar s))))).eval ξ
            (ρ.cons (some y))) .lebesgue).presentation
    simp only [Expr.eval_head]
    exact Distribution.DensityProgram.mass_shift (G := fun o => b.eval ξ (ρ.cons o))
      (hs ξ) (hd ξ) (hc ξ)

/-- The mass of a weight over the line at the axis moved by a term that is
defined and scaled by a rational number other than zero: the new weight is
the absolute value of the number times the old one with `k * (x + c * s)` for
the axis, as syntax. -/
theorem massScaled (b : Expr (.scalar .real :: Γ) (.scalar .real)) (s c k r : QSym.Expr .real)
    (q p : ℚ) (hq : q ≠ 0) (hp : p = |q|) {d : QSym.Env → Option Bool}
    (hs : ∀ ξ, Domain.Correct (s.eval ξ) (d ξ)) (hd : ∀ ξ, d ξ = some true)
    (hc : ∀ ξ, c.eval ξ = some (Numeric.denote (s := .real) (-1 : ℚ)))
    (hk : ∀ ξ, k.eval ξ = some (Numeric.denote (s := .real) q))
    (hr : ∀ ξ, r.eval ξ = some (Numeric.denote (s := .real) p)) :
    Reduction (.unary (b := .scalar .real) Distribution.massValue
        (.binary (c := .distribution (.scalar .real)) Distribution.weightValue (.lam b)
          (.constant (a := .distribution (.scalar .real)) Distribution.lebesgueValue)))
      (.unary Distribution.massValue
        (.binary (c := .distribution (.scalar .real)) Distribution.weightValue
          (.lam (.binary Value.mul (.scalar r) (b.subst (Substitution.head
            (.binary Value.mul (.scalar k)
              (.binary Value.add (.var .here) (.binary Value.mul (.scalar c) (.scalar s))))))))
          (.constant (a := .distribution (.scalar .real)) Distribution.lebesgueValue))) :=
  .ofEq fun ξ ρ => by
    change Distribution.massValue (Distribution.DensityProgram.weight
        (fun x : ℝ => b.eval ξ (ρ.cons (some x))) .lebesgue).presentation =
      Distribution.massValue (Distribution.DensityProgram.weight
        (fun y : ℝ => Value.mul (r.eval ξ) ((b.subst (Substitution.head
          (.binary Value.mul (.scalar k)
            (.binary Value.add (.var .here) (.binary Value.mul (.scalar c) (.scalar s)))))).eval ξ
            (ρ.cons (some y)))) .lebesgue).presentation
    simp only [Expr.eval_head]
    exact Distribution.DensityProgram.mass_scaled (G := fun o => b.eval ξ (ρ.cons o)) q p hq hp
      (hs ξ) (hd ξ) (hc ξ) (hk ξ) (hr ξ)

/-- The same for a weight under a guard, the guard of its domain: the factor
stands under the guard, where the value is. -/
theorem massScaledGuarded (g : Expr (.scalar .real :: Γ) (.scalar .bool))
    (b : Expr (.scalar .real :: Γ) (.scalar .real)) (s c k r : QSym.Expr .real)
    (q p : ℚ) (hq : q ≠ 0) (hp : p = |q|) {d : QSym.Env → Option Bool}
    (hs : ∀ ξ, Domain.Correct (s.eval ξ) (d ξ)) (hd : ∀ ξ, d ξ = some true)
    (hc : ∀ ξ, c.eval ξ = some (Numeric.denote (s := .real) (-1 : ℚ)))
    (hk : ∀ ξ, k.eval ξ = some (Numeric.denote (s := .real) q))
    (hr : ∀ ξ, r.eval ξ = some (Numeric.denote (s := .real) p)) :
    Reduction (.unary (b := .scalar .real) Distribution.massValue
        (.binary (c := .distribution (.scalar .real)) Distribution.weightValue
          (.lam (.binary Binding.guardValue g b))
          (.constant (a := .distribution (.scalar .real)) Distribution.lebesgueValue)))
      (.unary Distribution.massValue
        (.binary (c := .distribution (.scalar .real)) Distribution.weightValue
          (.lam (.binary Binding.guardValue
            (g.subst (Substitution.head
              (.binary Value.mul (.scalar k)
                (.binary Value.add (.var .here) (.binary Value.mul (.scalar c) (.scalar s))))))
            (.binary Value.mul (.scalar r) (b.subst (Substitution.head
              (.binary Value.mul (.scalar k)
                (.binary Value.add (.var .here) (.binary Value.mul (.scalar c) (.scalar s)))))))))
          (.constant (a := .distribution (.scalar .real)) Distribution.lebesgueValue))) :=
  (massScaled (.binary Binding.guardValue g b) s c k r q p hq hp hs hd hc hk hr).trans <|
    Reduction.unary _ (Reduction.binary _ (Reduction.lam (.ofEq fun ξ ρ => by
      change Value.mul (r.eval ξ) (Binding.guardValue _ _) =
        Binding.guardValue _ (Value.mul (r.eval ξ) _)
      rw [hr ξ]
      unfold Binding.guardValue
      split <;> rfl)) (.refl _))

/-- The mass of a weight that is zero up to zero, at the exponential of the
axis: the new weight is the exponential of the axis times the old one with
that exponential for the axis, as syntax. -/
theorem massExponential (b : Expr (.scalar .real :: Γ) (.scalar .real))
    (h0 : ∀ ξ (ρ : Env Γ) (x : ℝ), x ≤ 0 → b.eval ξ (ρ.cons (some x)) = some 0) :
    Reduction (.unary (b := .scalar .real) Distribution.massValue
        (.binary (c := .distribution (.scalar .real)) Distribution.weightValue (.lam b)
          (.constant (a := .distribution (.scalar .real)) Distribution.lebesgueValue)))
      (.unary Distribution.massValue
        (.binary (c := .distribution (.scalar .real)) Distribution.weightValue
          (.lam (.binary Value.mul (.unary Functions.expR.apply (.var .here))
            (b.subst (Substitution.head (.unary Functions.expR.apply (.var .here))))))
          (.constant (a := .distribution (.scalar .real)) Distribution.lebesgueValue))) :=
  .ofEq fun ξ ρ => by
    change Distribution.massValue (Distribution.DensityProgram.weight
        (fun x : ℝ => b.eval ξ (ρ.cons (some x))) .lebesgue).presentation =
      Distribution.massValue (Distribution.DensityProgram.weight
        (fun y : ℝ => Value.mul (Functions.expR.apply (some y)) ((b.subst (Substitution.head
          (.unary Functions.expR.apply (.var .here)))).eval ξ (ρ.cons (some y))))
        .lebesgue).presentation
    simp only [Expr.eval_head]
    exact Distribution.DensityProgram.mass_exponential (G := fun o => b.eval ξ (ρ.cons o))
      (h0 ξ ρ)

end Reduction

end QSym.Binding
