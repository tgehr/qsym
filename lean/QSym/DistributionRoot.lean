import QSym.DistributionLog
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
A polynomial times the square root of the axis, or times the inverse of that
root, plus a polynomial, between two bounds. The root is defined from zero
on and its inverse above zero only, so the value is observed exactly where
the guard of the bounds is there: the lower bound is not negative, and under
the inverse it is positive, or it is zero and strict. Next to zero the
inverse of the root is integrable. The antiderivative is
`R(x)·√x + x·S₁(x)` in both cases, and it is defined at zero. A power of the
axis with half an odd natural number for its exponent is whole powers times
the root, and the root times itself is the axis. The same around another
point of the axis, for the root of the axis minus that point.
-/

namespace QSym.Distribution.StepSource
open MeasureTheory Set Filter Topology

/-- The root of the axis, or its inverse. -/
noncomputable def rootFactor : Bool → ℝ → ℝ
  | false, x => Real.sqrt x
  | true, x => (Real.sqrt x)⁻¹

/-- Where that is defined: from zero on, and the inverse above zero. -/
def rootDomain : Bool → ℝ → Prop
  | false, x => 0 ≤ x
  | true, x => 0 < x

/-- A polynomial times the root of the axis, or with `inverse` times its
inverse, plus a polynomial, where the root or its inverse is defined;
undefined elsewhere. -/
structure RootOn (inverse : Bool) (v : ℝ → Option ℝ) (p q : List ℚ) : Prop where
  equation : ∀ x : ℝ, rootDomain inverse x →
    v x = some (polyEval p x * rootFactor inverse x + polyEval q x)
  undefined : ∀ x : ℝ, ¬ rootDomain inverse x → v x = none

theorem root_axis : RootOn false (fun x => Functions.sqrtR.apply (some x)) [1] [] :=
  ⟨fun x hx => by
    have hx' : 0 ≤ x := hx
    simp [Function1.apply, Functions.sqrtR, hx', polyEval, rootFactor], fun x hx => by
    have hx' : ¬ 0 ≤ x := hx
    simp [Function1.apply, Functions.sqrtR, hx']⟩

theorem root_axis_inv :
    RootOn true (fun x => Value.inv (Functions.sqrtR.apply (some x))) [1] [] :=
  ⟨fun x hx => by
    have hx' : 0 < x := hx
    have hs : Real.sqrt x ≠ 0 := (Real.sqrt_pos.2 hx').ne'
    simp [Function1.apply, Functions.sqrtR, hx'.le, Value.inv, hs, polyEval, rootFactor],
    fun x hx => by
    have hx' : ¬ 0 < x := hx
    by_cases h0 : 0 ≤ x
    · have hz : x = 0 := le_antisymm (not_lt.1 hx') h0
      subst hz
      simp [Function1.apply, Functions.sqrtR, Value.inv]
    · simp [Function1.apply, Functions.sqrtR, h0, Value.inv]⟩

/-- The root of an inverse is the inverse of the root: both are defined above
zero only. -/
theorem sqrt_inverse (v : Option ℝ) :
    Functions.sqrtR.apply (Value.inv v) = Value.inv (Functions.sqrtR.apply v) := by
  rcases v with _ | x
  · rfl
  rcases lt_trichotomy x 0 with h | h | h
  · have hi : ¬ (0 : ℝ) ≤ x⁻¹ := not_le.2 (inv_lt_zero.2 h)
    have hx : ¬ (0 : ℝ) ≤ x := not_le.2 h
    simp [Function1.apply, Functions.sqrtR, Value.inv, h.ne, hx, hi]
  · subst h
    simp [Function1.apply, Functions.sqrtR, Value.inv]
  · have hs : Real.sqrt x ≠ 0 := (Real.sqrt_pos.2 h).ne'
    simp [Function1.apply, Functions.sqrtR, Value.inv, h.ne', h.le, hs, Real.sqrt_inv]

/-- So a value with the inverse of a root is one with the root of the
inverse. -/
theorem RootOn.under {g : ℝ → Option ℝ} {p q : List ℚ}
    (h : RootOn true (fun x => Value.inv (Functions.sqrtR.apply (g x))) p q) :
    RootOn true (fun x => Functions.sqrtR.apply (Value.inv (g x))) p q := by
  simpa only [sqrt_inverse] using h

theorem root_mul_left {inverse : Bool} {f g : ℝ → Option ℝ} {r p q : List ℚ}
    (hf : PolynomialOn (fun _ => True) f r) (hg : RootOn inverse g p q) :
    RootOn inverse (fun x => Value.mul (f x) (g x)) (polyMul r p) (polyMul r q) :=
  ⟨fun x hx => by
    show Value.mul (f x) (g x) = _
    rw [hf.equation x trivial, hg.equation x hx, polyEval_mul, polyEval_mul]
    simp only [Value.mul, Option.some.injEq]
    ring, fun x hx => by
    show Value.mul (f x) (g x) = none
    rw [hf.equation x trivial, hg.undefined x hx]
    rfl⟩

theorem root_mul_right {inverse : Bool} {f g : ℝ → Option ℝ} {r p q : List ℚ}
    (hg : RootOn inverse g p q) (hf : PolynomialOn (fun _ => True) f r) :
    RootOn inverse (fun x => Value.mul (g x) (f x)) (polyMul p r) (polyMul q r) :=
  ⟨fun x hx => by
    show Value.mul (g x) (f x) = _
    rw [hf.equation x trivial, hg.equation x hx, polyEval_mul, polyEval_mul]
    simp only [Value.mul, Option.some.injEq]
    ring, fun x hx => by
    show Value.mul (g x) (f x) = none
    rw [hg.undefined x hx]
    rfl⟩

theorem root_add_left {inverse : Bool} {f g : ℝ → Option ℝ} {r p q : List ℚ}
    (hf : PolynomialOn (fun _ => True) f r) (hg : RootOn inverse g p q) :
    RootOn inverse (fun x => Value.add (f x) (g x)) p (polyAdd r q) :=
  ⟨fun x hx => by
    show Value.add (f x) (g x) = _
    rw [hf.equation x trivial, hg.equation x hx, polyEval_add]
    simp only [Value.add, Option.some.injEq]
    ring, fun x hx => by
    show Value.add (f x) (g x) = none
    rw [hf.equation x trivial, hg.undefined x hx]
    rfl⟩

theorem root_add_right {inverse : Bool} {f g : ℝ → Option ℝ} {r p q : List ℚ}
    (hg : RootOn inverse g p q) (hf : PolynomialOn (fun _ => True) f r) :
    RootOn inverse (fun x => Value.add (g x) (f x)) p (polyAdd q r) :=
  ⟨fun x hx => by
    show Value.add (g x) (f x) = _
    rw [hf.equation x trivial, hg.equation x hx, polyEval_add]
    simp only [Value.add, Option.some.injEq]
    ring, fun x hx => by
    show Value.add (g x) (f x) = none
    rw [hg.undefined x hx]
    rfl⟩

theorem root_add {inverse : Bool} {f g : ℝ → Option ℝ} {p q p' q' : List ℚ}
    (hf : RootOn inverse f p q) (hg : RootOn inverse g p' q') :
    RootOn inverse (fun x => Value.add (f x) (g x)) (polyAdd p p') (polyAdd q q') :=
  ⟨fun x hx => by
    show Value.add (f x) (g x) = _
    rw [hf.equation x hx, hg.equation x hx, polyEval_add, polyEval_add]
    simp only [Value.add, Option.some.injEq]
    ring, fun x hx => by
    show Value.add (f x) (g x) = none
    rw [hf.undefined x hx]
    rfl⟩

/-- The product of two values with the root: the root times itself is the
axis, where it is defined. -/
theorem root_mul {f g : ℝ → Option ℝ} {p q p' q' : List ℚ}
    (hf : RootOn false f p q) (hg : RootOn false g p' q') :
    RootOn false (fun x => Value.mul (f x) (g x)) (polyAdd (polyMul p q') (polyMul q p'))
      (polyAdd (polyMul q q') (0 :: polyMul p p')) :=
  ⟨fun x hx => by
    have hx' : 0 ≤ x := hx
    show Value.mul (f x) (g x) = _
    rw [hf.equation x hx, hg.equation x hx]
    simp only [Value.mul, Option.some.injEq, polyEval_add, polyEval_mul, polyEval, rootFactor]
    have hs : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx'
    push_cast
    linear_combination (polyEval p x * polyEval p' x) * hs, fun x hx => by
    show Value.mul (f x) (g x) = none
    rw [hf.undefined x hx]
    rfl⟩

/-- The root of the axis minus a point, moved to zero, with the closed term
on either side of the axis. -/
theorem root_axis_shifted (s : ℚ) {c : Option ℝ}
    (hc : c = some (Numeric.denote (s := .real) (-s))) :
    RootOn false (fun y => Functions.sqrtR.apply (Value.add (some (y + s)) c)) [1] [] := by
  have hd : Numeric.denote (s := .real) (-s) = -(s : ℝ) := by simp [Numeric.denote]
  rw [hc, hd]
  have he : ∀ y : ℝ, Value.add (some (y + (s : ℝ))) (some (-(s : ℝ))) = some y := fun y => by
    simp [Value.add]
  simp only [he]
  exact root_axis

theorem root_axis_shifted' (s : ℚ) {c : Option ℝ}
    (hc : c = some (Numeric.denote (s := .real) (-s))) :
    RootOn false (fun y => Functions.sqrtR.apply (Value.add c (some (y + s)))) [1] [] := by
  have hd : Numeric.denote (s := .real) (-s) = -(s : ℝ) := by simp [Numeric.denote]
  rw [hc, hd]
  have he : ∀ y : ℝ, Value.add (some (-(s : ℝ))) (some (y + (s : ℝ))) = some y := fun y => by
    simp [Value.add]
  simp only [he]
  exact root_axis

theorem root_axis_inv_shifted (s : ℚ) {c : Option ℝ}
    (hc : c = some (Numeric.denote (s := .real) (-s))) :
    RootOn true
      (fun y => Value.inv (Functions.sqrtR.apply (Value.add (some (y + s)) c))) [1] [] := by
  have hd : Numeric.denote (s := .real) (-s) = -(s : ℝ) := by simp [Numeric.denote]
  rw [hc, hd]
  have he : ∀ y : ℝ, Value.add (some (y + (s : ℝ))) (some (-(s : ℝ))) = some y := fun y => by
    simp [Value.add]
  simp only [he]
  exact root_axis_inv

theorem root_axis_inv_shifted' (s : ℚ) {c : Option ℝ}
    (hc : c = some (Numeric.denote (s := .real) (-s))) :
    RootOn true
      (fun y => Value.inv (Functions.sqrtR.apply (Value.add c (some (y + s))))) [1] [] := by
  have hd : Numeric.denote (s := .real) (-s) = -(s : ℝ) := by simp [Numeric.denote]
  rw [hc, hd]
  have he : ∀ y : ℝ, Value.add (some (-(s : ℝ))) (some (y + (s : ℝ))) = some y := fun y => by
    simp [Value.add]
  simp only [he]
  exact root_axis_inv

/-- A power of the axis with half an odd natural number for its exponent is
defined from zero on, and there it is that many whole powers times the
root. -/
theorem root_power (k : ℕ) (e : ℚ) (he : decide (2 * e = 2 * (k : ℚ) + 1) = true)
    {c : Option ℝ} (hc : c = some (Numeric.denote (s := .real) e)) :
    RootOn false (fun x => Functions.powerR.apply (some x) c) (polyMonomial 1 k) [] := by
  have he' : 2 * e = 2 * (k : ℚ) + 1 := of_decide_eq_true he
  have hr : (Numeric.denote (s := .real) e : ℝ) = (k : ℝ) + 1 / 2 := by
    have h2 : (2 : ℝ) * (e : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast he'
    simp only [Numeric.denote]
    linarith
  rw [hc, hr]
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have hx' : 0 ≤ x := hx
    have hd : 0 < x ∨ x = 0 ∧ (0 : ℝ) ≤ (k : ℝ) + 1 / 2 ∨
        x < 0 ∧ ∃ n : ℤ, (k : ℝ) + 1 / 2 = n := by
      rcases lt_or_eq_of_le hx' with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨h.symm, by positivity⟩)
    have hv : Real.rpow x ((k : ℝ) + 1 / 2) = x ^ k * Real.sqrt x := by
      show x ^ ((k : ℝ) + 1 / 2) = x ^ k * Real.sqrt x
      rw [Real.rpow_add' hx' (by positivity), Real.rpow_natCast, Real.sqrt_eq_rpow]
    have happ : Functions.powerR.apply (some x) (some ((k : ℝ) + 1 / 2)) =
        some (Real.rpow x ((k : ℝ) + 1 / 2)) := by
      simp only [Function2.apply, Functions.powerR, Option.some_bind]
      exact if_pos hd
    rw [happ, hv, polyEval_monomial]
    simp [rootFactor, polyEval]
  · have hx' : x < 0 := not_le.1 hx
    have hd : ¬ (0 < x ∨ x = 0 ∧ (0 : ℝ) ≤ (k : ℝ) + 1 / 2 ∨
        x < 0 ∧ ∃ n : ℤ, (k : ℝ) + 1 / 2 = n) := by
      rintro (h | ⟨h, _⟩ | ⟨_, n, hn⟩)
      · linarith
      · linarith
      · have h2 : (2 * (k : ℤ) + 1 : ℝ) = ((2 * n : ℤ) : ℝ) := by
          push_cast
          linarith
        have h3 : 2 * (k : ℤ) + 1 = 2 * n := by exact_mod_cast h2
        omega
    simp only [Function2.apply, Functions.powerR, Option.some_bind]
    exact if_neg hd

theorem root_power_shifted (k : ℕ) (e : ℚ) (he : decide (2 * e = 2 * (k : ℚ) + 1) = true)
    {c : Option ℝ} (hc : c = some (Numeric.denote (s := .real) e)) (s : ℚ) {d : Option ℝ}
    (hd : d = some (Numeric.denote (s := .real) (-s))) :
    RootOn false (fun y => Functions.powerR.apply (Value.add (some (y + s)) d) c)
      (polyMonomial 1 k) [] := by
  have hs : Numeric.denote (s := .real) (-s) = -(s : ℝ) := by simp [Numeric.denote]
  rw [hd, hs]
  have h : ∀ y : ℝ, Value.add (some (y + (s : ℝ))) (some (-(s : ℝ))) = some y := fun y => by
    simp [Value.add]
  simp only [h]
  exact root_power k e he hc

theorem root_power_shifted' (k : ℕ) (e : ℚ) (he : decide (2 * e = 2 * (k : ℚ) + 1) = true)
    {c : Option ℝ} (hc : c = some (Numeric.denote (s := .real) e)) (s : ℚ) {d : Option ℝ}
    (hd : d = some (Numeric.denote (s := .real) (-s))) :
    RootOn false (fun y => Functions.powerR.apply (Value.add d (some (y + s))) c)
      (polyMonomial 1 k) [] := by
  have hs : Numeric.denote (s := .real) (-s) = -(s : ℝ) := by simp [Numeric.denote]
  rw [hd, hs]
  have h : ∀ y : ℝ, Value.add (some (-(s : ℝ))) (some (y + (s : ℝ))) = some y := fun y => by
    simp [Value.add]
  simp only [h]
  exact root_power k e he hc

/-- Under the guard of its domain the value is the same: the guard holds
where the root or its inverse is defined, and elsewhere the value is
undefined anyway. -/
theorem root_guard {inverse : Bool} {v : ℝ → Option ℝ} {p q : List ℚ} {g : ℝ → Option Bool}
    (hv : RootOn inverse v p q) (hg : ∀ x : ℝ, rootDomain inverse x → g x = some true) :
    RootOn inverse (fun x => Binding.guardValue (g x) (v x)) p q :=
  ⟨fun x hx => by
    show Binding.guardValue (g x) (v x) = _
    rw [hg x hx, hv.equation x hx]
    rfl, fun x hx => by
    show Binding.guardValue (g x) (v x) = none
    rw [hv.undefined x hx]
    simp [Binding.guardValue]⟩

/-- The domain of the root of the axis, and of the axis minus a point moved
to zero. That of the inverse is the positive axis. -/
theorem axis_nonnegative {c : Option ℝ} (hc : c = some (Numeric.denote (s := .real) (0 : ℚ)))
    (x : ℝ) (hx : rootDomain false x) : Value.le c (some x) = some true := by
  have hx' : 0 ≤ x := hx
  rw [hc]
  simp [Value.le, Numeric.denote, hx']

theorem shifted_nonnegative (s : ℚ) {c : Option ℝ}
    (hc : c = some (Numeric.denote (s := .real) s)) (y : ℝ) (hy : rootDomain false y) :
    Value.le c (some (y + s)) = some true := by
  have hy' : 0 ≤ y := hy
  rw [hc]
  simp [Value.le, Numeric.denote, hy']

theorem axis_above {c : Option ℝ} (hc : c = some (Numeric.denote (s := .real) (0 : ℚ)))
    (x : ℝ) (hx : rootDomain true x) : Value.lt c (some x) = some true :=
  axis_positive hc x hx

theorem shifted_above (s : ℚ) {c : Option ℝ} (hc : c = some (Numeric.denote (s := .real) s))
    (y : ℝ) (hy : rootDomain true y) : Value.lt c (some (y + s)) = some true :=
  shifted_positive s hc y hy

/-- `R(x)·√x + x·S₁(x)` is an antiderivative of `p·√x + q`, or with
`inverse` of `p/√x + q`: `2·x·R' + R` is `2·x·p`, or `2·p`, and
`(x·S₁)' = q`. -/
def rootCheck (inverse : Bool) (p q R S₁ : List ℚ) : Bool :=
  polyZero (polyAdd (polyAdd (polyMul [0, 2] (polyDerivative R)) R)
      (polyScale (-2) (match inverse with
        | false => 0 :: p
        | true => p))) &&
    polyZero (polyAdd (polyDerivative (0 :: S₁)) (polyScale (-1) q))

theorem root_hasDerivAt {inverse : Bool} {p q R S₁ : List ℚ}
    (h : rootCheck inverse p q R S₁ = true) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => polyEval R t * Real.sqrt t + t * polyEval S₁ t)
      (polyEval p x * rootFactor inverse x + polyEval q x) x := by
  simp only [rootCheck, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have e1 := polyEval_zero h1 x
  have e2 := polyEval_zero h2 x
  simp only [polyEval_add, polyEval_mul, polyEval_scale] at e1 e2
  have hR := polyEval_hasDerivAt R x
  have hS := polyEval_hasDerivAt (0 :: S₁) x
  have hF := (hR.mul (Real.hasDerivAt_sqrt hx.ne')).add hS
  have he : (fun t : ℝ => polyEval R t * Real.sqrt t + t * polyEval S₁ t) =
      fun t => polyEval R t * Real.sqrt t + polyEval (0 :: S₁) t := by
    funext t
    simp [polyEval]
  rw [he]
  refine hF.congr_deriv ?_
  have hs0 : Real.sqrt x ≠ 0 := (Real.sqrt_pos.2 hx).ne'
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
  cases inverse
  · simp only [rootFactor]
    simp only [polyEval] at e1
    push_cast at e1 e2
    field_simp
    linear_combination e1 + (2 * Real.sqrt x) * e2 +
      (2 * polyEval (polyDerivative R) x - 2 * polyEval p x) * hsq
  · simp only [rootFactor]
    simp only [polyEval] at e1
    push_cast at e1 e2
    field_simp
    linear_combination (Real.sqrt x) * e1 + (2 * Real.sqrt x ^ 2) * e2 +
      (2 * Real.sqrt x * polyEval (polyDerivative R) x) * hsq

theorem root_primitive_continuous (R S₁ : List ℚ) :
    Continuous fun t : ℝ => polyEval R t * Real.sqrt t + t * polyEval S₁ t :=
  ((polyEval_continuous R).mul Real.continuous_sqrt).add
    (continuous_id.mul (polyEval_continuous S₁))

/-- The inverse of the root is integrable next to zero: it is the derivative
of twice the root, and not negative. -/
theorem inv_sqrt_intervalIntegrable {l u : ℝ} (hl : 0 ≤ l) (hlu : l ≤ u) :
    IntervalIntegrable (fun x : ℝ => (Real.sqrt x)⁻¹) volume l u := by
  refine intervalIntegral.intervalIntegrable_deriv_of_nonneg
    (g := fun x : ℝ => 2 * Real.sqrt x)
    ((continuous_const.mul Real.continuous_sqrt).continuousOn) (fun x hx => ?_) (fun x hx => ?_)
  · have hx0 : 0 < x := lt_of_le_of_lt (le_min hl (hl.trans hlu)) hx.1
    have h := (Real.hasDerivAt_sqrt hx0.ne').const_mul (2 : ℝ)
    refine h.congr_deriv ?_
    have hs0 : Real.sqrt x ≠ 0 := (Real.sqrt_pos.2 hx0).ne'
    field_simp
  · exact inv_nonneg.2 (Real.sqrt_nonneg x)

theorem root_intervalIntegrable (inverse : Bool) (p q : List ℚ) {l u : ℝ} (hl : 0 ≤ l)
    (hlu : l ≤ u) :
    IntervalIntegrable (fun x : ℝ => polyEval p x * rootFactor inverse x + polyEval q x)
      volume l u := by
  cases inverse
  · exact (((polyEval_continuous p).mul Real.continuous_sqrt).add
      (polyEval_continuous q)).intervalIntegrable l u
  · exact ((inv_sqrt_intervalIntegrable hl hlu).continuousOn_mul
      (polyEval_continuous p).continuousOn).add ((polyEval_continuous q).intervalIntegrable l u)

theorem root_integral {inverse : Bool} {p q R S₁ : List ℚ}
    (h : rootCheck inverse p q R S₁ = true) {l u : ℝ} (hl : 0 ≤ l) (hlu : l ≤ u) :
    ∫ x in l..u, (polyEval p x * rootFactor inverse x + polyEval q x) =
      (polyEval R u * Real.sqrt u + u * polyEval S₁ u) -
        (polyEval R l * Real.sqrt l + l * polyEval S₁ l) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlu
    (root_primitive_continuous R S₁).continuousOn
    (fun _ hx => root_hasDerivAt h (lt_of_le_of_lt hl hx.1))
    (root_intervalIntegrable inverse p q hl hlu)

/-- The antiderivative at a bound: `R(o)·√o + o·S₁(o)`. -/
noncomputable def rootPrimitive (r s1 o : Option ℝ) : Option ℝ :=
  Value.add (Value.mul r (Functions.sqrtR.apply o)) (Value.mul o s1)

private theorem root_row {c p : Option ℝ} {Q : List ℚ} {qs : List (Option ℝ)}
    (hq : RowTerms none c Q 0 [] qs) (hp : Sums qs p) (t : ℝ) (hc : c = some t) :
    p = some (polyEval Q t) := by
  rw [hp.value, hq.value t hc (by simp)]
  simp [factorReal, listSum, Value.add]

private theorem rootPrimitive_some {R S₁ : List ℚ} {r s1 o : Option ℝ}
    {msr mss : List (Option ℝ)} (hr : RowTerms none o R 0 [] msr) (hsr : Sums msr r)
    (hs : RowTerms none o S₁ 0 [] mss) (hss : Sums mss s1) {t : ℝ} (ho : o = some t)
    (ht : 0 ≤ t) :
    rootPrimitive r s1 o = some (polyEval R t * Real.sqrt t + t * polyEval S₁ t) := by
  subst ho
  rw [root_row hr hsr t rfl, root_row hs hss t rfl]
  simp [rootPrimitive, Value.add, Value.mul, Function1.apply, Functions.sqrtR, ht]

private theorem compare_root (s : Bool) (l u : ℝ) :
    compare s (some l) (some u) = some (decide (if s = true then l < u else l ≤ u)) := by
  cases s <;> simp [compare, Value.lt, Value.le]

/-- Where the comparison of the bounds and the guard hold both bounds are
not negative, and the root or its inverse is defined wherever the guard of
the bounds holds. -/
private theorem root_side {inverse sl su : Bool} {l u : ℝ}
    (hT : if (sl || su) = true then l < u else l ≤ u)
    (hG : if (inverse && !sl) = true then (0 : ℝ) < l else 0 ≤ l) :
    0 ≤ l ∧ l ≤ u ∧ ∀ x : ℝ, ((if sl = true then l < x else l ≤ x) ∧
      (if su = true then x < u else x ≤ u)) → rootDomain inverse x := by
  have hlu : l ≤ u := by
    split_ifs at hT
    · exact hT.le
    · exact hT
  have hl0 : 0 ≤ l := by
    split_ifs at hG
    · exact hG.le
    · exact hG
  refine ⟨hl0, hlu, fun x hx => ?_⟩
  obtain ⟨h1, _⟩ := hx
  cases inverse
  · show 0 ≤ x
    cases sl
    · have h1' : l ≤ x := h1
      linarith
    · have h1' : l < x := h1
      linarith
  · show 0 < x
    cases sl
    · have h1' : l ≤ x := h1
      have hG' : 0 < l := hG
      linarith
    · have h1' : l < x := h1
      linarith

/-- Between two bounds: under the mask of their comparison, the difference
of the antiderivative under the guard that the lower bound is not negative;
under the inverse, that it is positive, or zero where it is strict.
Otherwise the root or its inverse is undefined at a point of the guard. -/
theorem root_between (inverse swap sl su : Bool) {a b : Option ℝ} {v : ℝ → Option ℝ}
    {p q : List ℚ} (R S₁ : List ℚ) (hv : RootOn inverse v p q)
    (hc : rootCheck inverse p q R S₁ = true)
    {z m rb ra s1b s1a : Option ℝ} {msrb msra mssb mssa : List (Option ℝ)}
    (hz : z = some (Numeric.denote (s := .real) (0 : ℚ)))
    (hm : m = some (Numeric.denote (s := .real) (-1 : ℚ)))
    (hrb : RowTerms none b R 0 [] msrb) (hsrb : Sums msrb rb)
    (hsb : RowTerms none b S₁ 0 [] mssb) (hssb : Sums mssb s1b)
    (hra : RowTerms none a R 0 [] msra) (hsra : Sums msra ra)
    (hsa : RowTerms none a S₁ 0 [] mssa) (hssa : Sums mssa s1a) :
    partialIntegral volume (fun x => Value.mask (intervalGuard swap sl su a b x) (v x)) =
      Value.mask (compare (sl || su) a b) (Binding.guardValue (compare (inverse && !sl) z a)
        (Value.add (rootPrimitive rb s1b b) (Value.mul m (rootPrimitive ra s1a a)))) := by
  have hZ : z = some (0 : ℝ) := by rw [hz]; simp [Numeric.denote]
  have hMinus : m = some (-1 : ℝ) := by rw [hm]; simp [Numeric.denote]
  subst hZ hMinus
  have missing : ∀ (f : ℝ → Option ℝ) (y : ℝ), f y = none → partialIntegral volume f = none := by
    intro f y hy
    apply if_neg
    intro hd
    obtain ⟨r, hr⟩ := hd.1 y
    rw [hy] at hr
    cases hr
  cases a with
  | none =>
    have hn : compare (sl || su) none b = none := by cases sl <;> cases su <;> rfl
    rw [hn]
    cases b with
    | none => exact missing _ 0 (by cases swap <;> cases sl <;> cases su <;> rfl)
    | some u =>
      refine missing _ (u - 1) ?_
      cases swap <;> cases sl <;> cases su <;>
        simp [intervalGuard, compare, Value.and, Value.lt, Value.le, Value.mask]
  | some l =>
    cases b with
    | none =>
      have hn : compare (sl || su) (some l) none = none := by cases sl <;> cases su <;> rfl
      rw [hn]
      refine missing _ (l + 1) ?_
      cases swap <;> cases sl <;> cases su <;>
        simp [intervalGuard, compare, Value.and, Value.lt, Value.le, Value.mask]
    | some u =>
      have hf : Masked (fun x => Value.mask (intervalGuard swap sl su (some l) (some u) x) (v x))
          (intervalGuard swap sl su (some l) (some u)) v := ⟨fun _ => rfl⟩
      rw [compare_root, compare_root]
      by_cases hT : (if (sl || su) = true then l < u else l ≤ u)
      · rw [decide_eq_true hT]
        show _ = Binding.guardValue _ _
        by_cases hG : (if (inverse && !sl) = true then (0 : ℝ) < l else 0 ≤ l)
        · -- The guard is where the root or its inverse is defined.
          obtain ⟨hl0, hlu, hdom⟩ := root_side hT hG
          have hg : ∀ x : ℝ, ((if sl = true then l < x else l ≤ x) ∧
              (if su = true then x < u else x ≤ u)) →
              v x = some (polyEval p x * rootFactor inverse x + polyEval q x) := fun x hx =>
            hv.equation x (hdom x hx)
          have hint : IntegrableOn
              (fun x : ℝ => polyEval p x * rootFactor inverse x + polyEval q x) (Ioo l u) volume :=
            (intervalIntegrable_iff_integrableOn_Ioo_of_le hlu).1
              (root_intervalIntegrable inverse p q hl0 hlu)
          rw [(interval_observation_value swap sl su l u hf hg).1 hint,
            ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlu,
            root_integral hc hl0 hlu, decide_eq_true hG,
            rootPrimitive_some hrb hsrb hsb hssb rfl (hl0.trans hlu),
            rootPrimitive_some hra hsra hsa hssa rfl hl0]
          simp only [Binding.guardValue, Value.add, Value.mul]
          simp
          ring
        · -- The root or its inverse is undefined at a point of the guard.
          rw [decide_eq_false hG]
          show _ = none
          have hlu : l ≤ u := by
            split_ifs at hT
            · exact hT.le
            · exact hT
          have hpoint : ∃ x : ℝ, ((if sl = true then l < x else l ≤ x) ∧
              (if su = true then x < u else x ≤ u)) ∧ ¬ rootDomain inverse x := by
            cases sl
            · -- The lower bound is a point of the guard.
              refine ⟨l, ⟨le_refl l, ?_⟩, ?_⟩
              · simpa using hT
              · cases inverse
                · exact fun h => hG h
                · exact fun h => hG h
            · have hl : l < 0 := by
                have hG' : ¬ (0 : ℝ) ≤ l := by simpa using hG
                exact not_le.1 hG'
              have hT' : l < u := by simpa using hT
              have hneg : ∀ x : ℝ, x < 0 → ¬ rootDomain inverse x := fun x hx => by
                cases inverse
                · exact fun h => absurd (show (0 : ℝ) ≤ x from h) (not_le.2 hx)
                · exact fun h => absurd (show (0 : ℝ) < x from h) (not_lt.2 hx.le)
              by_cases hu : 0 < u
              · refine ⟨l / 2, ⟨by show l < l / 2; linarith, ?_⟩, hneg _ (by linarith)⟩
                split_ifs <;> linarith
              · have hu0 : u ≤ 0 := not_lt.1 hu
                refine ⟨(l + u) / 2, ⟨by show l < (l + u) / 2; linarith, ?_⟩,
                  hneg _ (by linarith)⟩
                split_ifs <;> linarith
          obtain ⟨x, hx, hx0⟩ := hpoint
          exact interval_observation_missing swap sl su l u hf hx (hv.undefined x hx0)
      · rw [interval_observation_empty swap sl su l u hf hT, decide_eq_false hT]
        rfl

/-! A factor that does not mention the axis, anywhere in a product with such
a value. Where the guard of the bounds is where the root or its inverse is
defined the value is integrable whatever the factor is, so the factor stands
in front of the difference of the antiderivative, under the same guard. -/

/-- A polynomial times the root of the axis or its inverse, plus a
polynomial, under an optional factor that does not depend on the axis. With
`root` the value is undefined where the root or its inverse is and the
equation is for the rest of the axis; without it there is no root, and the
equation holds everywhere. -/
structure RootFraction (inverse : Bool) (v : ℝ → Option ℝ) (S : Option (Option ℝ))
    (p q : List ℚ) (root : Bool) : Prop where
  equation : ∀ x : ℝ, (root = true → rootDomain inverse x) →
    v x = scaleBy S (some (polyEval p x * rootFactor inverse x + polyEval q x))
  undefined : root = true → ∀ x : ℝ, ¬ rootDomain inverse x → v x = none
  plain : root = false → ∀ x : ℝ, polyEval p x = 0

theorem RootFraction.polynomial (inverse : Bool) {f : ℝ → Option ℝ} {q : List ℚ}
    (hf : PolynomialOn (fun _ => True) f q) : RootFraction inverse f none [] q false :=
  ⟨fun x _ => by
    rw [hf.equation x trivial]
    simp [scaleBy, polyEval], fun h => (by cases h), fun _ _ => rfl⟩

theorem RootFraction.root {inverse : Bool} {f : ℝ → Option ℝ} {p q : List ℚ}
    (hf : RootOn inverse f p q) : RootFraction inverse f none p q true :=
  ⟨fun x hx => by
    rw [hf.equation x (hx rfl)]
    rfl, fun _ => hf.undefined, fun h => by cases h⟩

/-- A factor that does not depend on the axis. -/
theorem RootFraction.scale (inverse : Bool) (c : Option ℝ) :
    RootFraction inverse (fun _ => c) (some c) [] [1] false :=
  ⟨fun x _ => by cases c <;> simp [scaleBy, Value.mul, polyEval], fun h => (by cases h),
    fun _ _ => rfl⟩

/-- Products with a factor without a root, on either side. -/
theorem RootFraction.mul_left {inverse : Bool} {f g : ℝ → Option ℝ} {S T : Option (Option ℝ)}
    {p q p' q' : List ℚ} {b : Bool} (hf : RootFraction inverse f S p q false)
    (hg : RootFraction inverse g T p' q' b) :
    RootFraction inverse (fun x => Value.mul (f x) (g x)) (joinScale S T) (polyMul q p')
      (polyMul q q') b :=
  ⟨fun x hx => by
    show Value.mul (f x) (g x) = _
    have hp := hf.plain rfl x
    rw [hf.equation x (fun h => by cases h), hg.equation x hx, polyEval_mul, polyEval_mul, hp]
    rcases S with _ | _ | s <;> rcases T with _ | _ | t <;>
      simp [scaleBy, joinScale, Value.mul] <;> ring, fun h x hx => by
    show Value.mul (f x) (g x) = none
    rw [hg.undefined h x hx]
    cases f x <;> rfl, fun h x => by
    rw [polyEval_mul, hg.plain h x, mul_zero]⟩

theorem RootFraction.mul_right {inverse : Bool} {f g : ℝ → Option ℝ} {S T : Option (Option ℝ)}
    {p q p' q' : List ℚ} {b : Bool} (hg : RootFraction inverse g T p' q' b)
    (hf : RootFraction inverse f S p q false) :
    RootFraction inverse (fun x => Value.mul (g x) (f x)) (joinScale T S) (polyMul p' q)
      (polyMul q' q) b :=
  ⟨fun x hx => by
    show Value.mul (g x) (f x) = _
    have hp := hf.plain rfl x
    rw [hf.equation x (fun h => by cases h), hg.equation x hx, polyEval_mul, polyEval_mul, hp]
    rcases S with _ | _ | s <;> rcases T with _ | _ | t <;>
      simp [scaleBy, joinScale, Value.mul] <;> ring, fun h x hx => by
    show Value.mul (g x) (f x) = none
    rw [hg.undefined h x hx]
    rfl, fun h x => by
    rw [polyEval_mul, hg.plain h x, zero_mul]⟩

/-- The product of two values with the root, each under its factor. -/
theorem RootFraction.mul {f g : ℝ → Option ℝ} {S T : Option (Option ℝ)} {p q p' q' : List ℚ}
    (hf : RootFraction false f S p q true) (hg : RootFraction false g T p' q' true) :
    RootFraction false (fun x => Value.mul (f x) (g x)) (joinScale S T)
      (polyAdd (polyMul p q') (polyMul q p')) (polyAdd (polyMul q q') (0 :: polyMul p p'))
      true :=
  ⟨fun x hx => by
    have hx' : 0 ≤ x := hx rfl
    show Value.mul (f x) (g x) = _
    have hs : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx'
    have he : (polyEval p x * Real.sqrt x + polyEval q x) *
        (polyEval p' x * Real.sqrt x + polyEval q' x) =
        (polyEval p x * polyEval q' x + polyEval q x * polyEval p' x) * Real.sqrt x +
          (polyEval q x * polyEval q' x + (((0 : ℚ) : ℝ) + x * (polyEval p x * polyEval p' x))) := by
      push_cast
      linear_combination (polyEval p x * polyEval p' x) * hs
    rw [hf.equation x hx, hg.equation x hx]
    simp only [polyEval_add, polyEval_mul, polyEval, rootFactor, ← he]
    rcases S with _ | _ | s <;> rcases T with _ | _ | t <;>
      simp [scaleBy, joinScale, Value.mul] <;> ring, fun _ x hx => by
    show Value.mul (f x) (g x) = none
    rw [hf.undefined rfl x hx]
    rfl, fun h => by cases h⟩

/-- Under the guard of its domain it is the same. -/
theorem RootFraction.guard {inverse : Bool} {v : ℝ → Option ℝ} {S : Option (Option ℝ)}
    {p q : List ℚ} {g : ℝ → Option Bool} (hv : RootFraction inverse v S p q true)
    (hg : ∀ x : ℝ, rootDomain inverse x → g x = some true) :
    RootFraction inverse (fun x => Binding.guardValue (g x) (v x)) S p q true :=
  ⟨fun x hx => by
    show Binding.guardValue (g x) (v x) = _
    rw [hg x (hx rfl), hv.equation x hx]
    rfl, fun _ x hx => by
    show Binding.guardValue (g x) (v x) = none
    rw [hv.undefined rfl x hx]
    simp [Binding.guardValue], fun h => by cases h⟩

/-- Under a factor the value is the factor times such a value, strictly. -/
private theorem RootFraction.split {inverse : Bool} {v : ℝ → Option ℝ} {c : Option ℝ}
    {p q : List ℚ} (hv : RootFraction inverse v (some c) p q true) :
    ∃ w : ℝ → Option ℝ, RootOn inverse w p q ∧ ∀ x, v x = Value.mul c (w x) := by
  classical
  refine ⟨fun x => if rootDomain inverse x then
      some (polyEval p x * rootFactor inverse x + polyEval q x) else none,
    ⟨fun x hx => by simp [hx], fun x hx => by simp [hx]⟩, fun x => ?_⟩
  by_cases hx : rootDomain inverse x
  · rw [hv.equation x (fun _ => hx)]
    simp [scaleBy, hx]
  · rw [hv.undefined rfl x hx]
    cases c <;> simp [Value.mul, hx]

/-- Between two bounds under a factor `c`: the factor times the difference
of the antiderivative, under the same mask and guard. -/
theorem root_between_scaled (inverse swap sl su : Bool) {a b c : Option ℝ}
    {v : ℝ → Option ℝ} {p q : List ℚ} (R S₁ : List ℚ)
    (hv : RootFraction inverse v (some c) p q true) (hc : rootCheck inverse p q R S₁ = true)
    {z m rb ra s1b s1a : Option ℝ} {msrb msra mssb mssa : List (Option ℝ)}
    (hz : z = some (Numeric.denote (s := .real) (0 : ℚ)))
    (hm : m = some (Numeric.denote (s := .real) (-1 : ℚ)))
    (hrb : RowTerms none b R 0 [] msrb) (hsrb : Sums msrb rb)
    (hsb : RowTerms none b S₁ 0 [] mssb) (hssb : Sums mssb s1b)
    (hra : RowTerms none a R 0 [] msra) (hsra : Sums msra ra)
    (hsa : RowTerms none a S₁ 0 [] mssa) (hssa : Sums mssa s1a) :
    partialIntegral volume (fun x => Value.mask (intervalGuard swap sl su a b x) (v x)) =
      Value.mask (compare (sl || su) a b) (Binding.guardValue (compare (inverse && !sl) z a)
        (Value.mul c (Value.add (rootPrimitive rb s1b b)
          (Value.mul m (rootPrimitive ra s1a a))))) := by
  obtain ⟨w, hw, hvw⟩ := hv.split
  have hI := root_between inverse swap sl su R S₁ hw hc hz hm hrb hsrb hsb hssb hra hsra hsa hssa
  have hZ : z = some (0 : ℝ) := by rw [hz]; simp [Numeric.denote]
  have hMinus : m = some (-1 : ℝ) := by rw [hm]; simp [Numeric.denote]
  subst hZ hMinus
  have hfun : (fun x => Value.mask (intervalGuard swap sl su a b x) (v x)) =
      fun x => Value.mask (intervalGuard swap sl su a b x) (Value.mul c (w x)) :=
    funext fun x => by rw [hvw x]
  rw [hfun, scaled_observation]
  cases c with
  | none =>
    show partialIntegral volume
      (fun x => Value.mask (intervalGuard swap sl su a b x) (none : Option ℝ)) = _
    rw [between_undefined]
    have hn : ∀ (G : Option Bool) (X : Option ℝ),
        Binding.guardValue G (Value.mul (none : Option ℝ) X) = none := fun G X => by
      simp [Value.mul, Binding.guardValue]
    rw [hn]
  | some γ =>
    by_cases hγ : γ = 0
    · subst hγ
      show (if (0 : ℝ) = 0 then _ else _) = _
      rw [if_pos rfl]
      -- Under a factor of zero the value is zero where it is defined.
      have hw0 : RootOn inverse (fun x => (w x).map fun _ => (0 : ℝ)) [] [] :=
        ⟨fun x hx => by
          show (w x).map _ = _
          rw [hw.equation x hx]
          simp [polyEval], fun x hx => by
          show (w x).map _ = none
          rw [hw.undefined x hx]
          rfl⟩
      have hrow : ∀ o : Option ℝ, RowTerms none o [0] 0 []
          [monomial none (powerValue o 0 (some (0 : ℝ)))] := fun o =>
        RowTerms.term (0 : ℚ) hz RowTerms.done
      have hcheck : rootCheck inverse [] [] [0] [0] = true := by
        cases inverse <;> simp [rootCheck, polyDerivative, polyAdd, polyScale, polyZero, polyMul]
      rw [root_between inverse swap sl su [0] [0] hw0 hcheck hz hm
        (hrow b) Sums.one (hrow b) Sums.one (hrow a) Sums.one (hrow a) Sums.one]
      by_cases h : a = none ∨ b = none
      · rw [compare_undefined _ h]
        rfl
      obtain ⟨l, rfl⟩ := Option.ne_none_iff_exists'.1 fun ha => h (Or.inl ha)
      obtain ⟨u, rfl⟩ := Option.ne_none_iff_exists'.1 fun hb => h (Or.inr hb)
      rw [compare_root, compare_root]
      by_cases hT : (if (sl || su) = true then l < u else l ≤ u)
      swap
      · rw [decide_eq_false hT]
        rfl
      by_cases hG : (if (inverse && !sl) = true then (0 : ℝ) < l else 0 ≤ l)
      swap
      · rw [decide_eq_false hG]
        rfl
      obtain ⟨hl0, hlu, _⟩ := root_side (su := su) hT hG
      rw [rootPrimitive_some hrb hsrb hsb hssb rfl (hl0.trans hlu),
        rootPrimitive_some hra hsra hsa hssa rfl hl0,
        rootPrimitive_some (hrow (some u)) Sums.one (hrow (some u)) Sums.one rfl (hl0.trans hlu),
        rootPrimitive_some (hrow (some l)) Sums.one (hrow (some l)) Sums.one rfl hl0]
      simp [polyEval, Value.mul, Value.add, Value.mask, Binding.guardValue]
    · show (if γ = 0 then _ else _) = _
      rw [if_neg hγ, hI, mul_mask_guard]

end QSym.Distribution.StepSource
