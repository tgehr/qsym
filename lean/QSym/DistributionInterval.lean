import QSym.DistributionPolynomialGrid
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Intervals with symbolic endpoints. The guard is one lower and one upper
comparison of the axis with two partial bounds, in either order, strict or
not. The masked value is a sum of polynomials with rational coefficients,
each optionally times an exponential of rational rate and optionally scaled
by a partial constant. The result is an equation of
partial values for every definedness pattern of the bounds and scales: the
conjunction and the mask are not strict, so an empty interval forgets a
missing scale, and exactly then the comparison of the bounds is false.

The antiderivative of every term is an expression of the frontend with its
own evidence of the same kind. The certificate only checks that its
derivative is the integrand, by kernel reduction on rational coefficient
lists: for Q·exp(r·x) this is Q' + r·Q = P. -/
noncomputable section
namespace QSym.Distribution.StepSource
open MeasureTheory Set

/-- Derivative of a coefficient list in Horner form. -/
def polyDerivative : List ℚ → List ℚ
  | [] => []
  | _ :: p => polyAdd p (0 :: polyDerivative p)

/-- The first list times exp(s·x) is an antiderivative of the second list
times exp(r·x): the rates agree and Q' + s·Q = P up to trailing zeros. -/
def expPrimitive (P p : List ℚ) (r s : ℚ) : Bool :=
  decide (r = s) &&
    polyZero (polyAdd (polyAdd (polyDerivative P) (polyScale s P)) (polyScale (-1) p))

theorem polyEval_hasDerivAt (p : List ℚ) (x : ℝ) :
    HasDerivAt (polyEval p) (polyEval (polyDerivative p) x) x := by
  induction p with
  | nil => exact hasDerivAt_const x (0 : ℝ)
  | cons c p ih =>
    have h := (hasDerivAt_const x (c : ℝ)).add ((hasDerivAt_id x).mul ih)
    have he : polyEval (c :: p) = fun y => (c : ℝ) + id y * polyEval p y := rfl
    rw [he]
    convert h using 1
    simp only [polyDerivative, polyEval_add, polyEval, Rat.cast_zero, id]
    ring

theorem expPrimitive_deriv {P p : List ℚ} {r s : ℚ} (h : expPrimitive P p r s = true) (x : ℝ) :
    HasDerivAt (fun y => polyEval P y * Real.exp ((s : ℝ) * y))
      (polyEval p x * Real.exp ((r : ℝ) * x)) x := by
  simp only [expPrimitive, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hr, hz⟩ := h
  subst hr
  have hz := polyEval_zero hz x
  rw [polyEval_add, polyEval_add, polyEval_scale, polyEval_scale] at hz
  have he : polyEval (polyDerivative P) x + (r : ℝ) * polyEval P x = polyEval p x := by
    push_cast at hz; linarith
  have hd := (polyEval_hasDerivAt P x).mul
    ((Real.hasDerivAt_exp ((r : ℝ) * x)).comp x ((hasDerivAt_id x).const_mul (r : ℝ)))
  convert hd using 1
  rw [← he]
  simp only [id, mul_one, Function.comp_apply]
  ring

theorem expPolynomial_continuous (p : List ℚ) (r : ℚ) :
    Continuous (fun x => polyEval p x * Real.exp ((r : ℝ) * x)) :=
  (polyEval_continuous p).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))

theorem expPrimitive_integral {P p : List ℚ} {r s : ℚ} (h : expPrimitive P p r s = true)
    (l u : ℝ) :
    ∫ x in l..u, polyEval p x * Real.exp ((r : ℝ) * x) =
      polyEval P u * Real.exp ((s : ℝ) * u) - polyEval P l * Real.exp ((s : ℝ) * l) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => expPrimitive_deriv h x)
    ((expPolynomial_continuous p r).intervalIntegrable _ _)

/-- A frontend comparison, strict or not. -/
def compare : Bool → Option ℝ → Option ℝ → Option Bool
  | true => Value.lt
  | false => Value.le

/-- One lower and one upper bound of the axis, in either order. -/
def intervalGuard (swap strictLower strictUpper : Bool) (a b : Option ℝ) (x : ℝ) : Option Bool :=
  match swap with
  | false => Value.and (compare strictLower a (some x)) (compare strictUpper (some x) b)
  | true => Value.and (compare strictUpper (some x) b) (compare strictLower a (some x))

/-- A polynomial times an exponential of rational rate, everywhere. A rate
of zero is a polynomial. -/
structure ExpPolynomial (v : ℝ → Option ℝ) (p : List ℚ) (r : ℚ) : Prop where
  equation : ∀ x, v x = some (polyEval p x * Real.exp ((r : ℝ) * x))

theorem exp_polynomial {v : ℝ → Option ℝ} {p : List ℚ}
    (h : PolynomialOn (fun _ => True) v p) : ExpPolynomial v p 0 :=
  ⟨fun x => by rw [h.equation x trivial]; simp⟩

/-- The exponential of a rational multiple of the axis. -/
theorem exp_affine {f : ℝ → Option ℝ} {r : ℚ} (hf : Affine f r 0) :
    ExpPolynomial (fun x => Functions.expR.apply (f x)) [1] r :=
  ⟨fun x => by rw [hf x]; simp [Function1.apply, Functions.expR, polyEval]⟩

theorem exp_mul {v w : ℝ → Option ℝ} {p q : List ℚ} {r s : ℚ}
    (hv : ExpPolynomial v p r) (hw : ExpPolynomial w q s) :
    ExpPolynomial (fun x => Value.mul (v x) (w x)) (polyMul p q) (r + s) :=
  ⟨fun x => by
    rw [hv.equation x, hw.equation x]
    simp only [Value.mul, polyEval_mul, Rat.cast_add, add_mul, Real.exp_add, Option.some.injEq]
    ring⟩

/-- The same, scaled by a partial constant. -/
structure Scaled (v : ℝ → Option ℝ) (c : Option ℝ) (p : List ℚ) (r : ℚ) : Prop where
  equation : ∀ x, v x = Value.mul c (some (polyEval p x * Real.exp ((r : ℝ) * x)))

theorem scaled_constant (c : Option ℝ) : Scaled (fun _ => c) c [1] 0 :=
  ⟨fun x => by cases c <;> simp [Value.mul, polyEval]⟩

/-- Total factors multiply the polynomial part on either side. -/
theorem scaled_times {v w : ℝ → Option ℝ} {c : Option ℝ} {p q : List ℚ} {r s : ℚ}
    (hv : Scaled v c p r) (hw : ExpPolynomial w q s) :
    Scaled (fun x => Value.mul (v x) (w x)) c (polyMul p q) (r + s) :=
  ⟨fun x => by
    rw [hv.equation x, hw.equation x]
    cases c <;>
      simp only [Value.mul, polyEval_mul, Rat.cast_add, add_mul, Real.exp_add, Option.some.injEq]
    ring⟩

theorem scaled_after {v w : ℝ → Option ℝ} {c : Option ℝ} {p q : List ℚ} {r s : ℚ}
    (hw : ExpPolynomial w q s) (hv : Scaled v c p r) :
    Scaled (fun x => Value.mul (w x) (v x)) c (polyMul q p) (s + r) :=
  ⟨fun x => by
    rw [hv.equation x, hw.equation x]
    cases c <;>
      simp only [Value.mul, polyEval_mul, Rat.cast_add, add_mul, Real.exp_add, Option.some.injEq]
    ring⟩

/-- Two scaled factors: the scales multiply, strictly. -/
theorem scaled_mul {v w : ℝ → Option ℝ} {c d : Option ℝ} {p q : List ℚ} {r s : ℚ}
    (hv : Scaled v c p r) (hw : Scaled w d q s) :
    Scaled (fun x => Value.mul (v x) (w x)) (Value.mul c d) (polyMul p q) (r + s) :=
  ⟨fun x => by
    rw [hv.equation x, hw.equation x]
    cases c <;> cases d <;>
      simp only [Value.mul, polyEval_mul, Rat.cast_add, add_mul, Real.exp_add, Option.some.injEq]
    ring⟩

theorem polynomial_unit (s : ℝ → Prop) : PolynomialOn s (fun _ => some (1 : ℝ)) [1] :=
  ⟨fun x _ => by simp [polyEval]⟩

/-- A cast Iverson bracket is a real mask of one. -/
theorem bracket_real (g : Option Bool) (one : Option ℕ) (h : one = some 1) :
    Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply (Value.mask g one))) =
      Value.mask g (some (1 : ℝ)) := by
  subst h
  rcases g with _ | _ | _ <;>
    simp [Value.mask, Function1.apply, Functions.castNZ, Functions.castZQ, Functions.castQR]

/-- Two nested masks are the mask of their conjunction, for every
definedness pattern: neither spelling is strict in what a false guard hides. -/
theorem mask_mask {α : Type} [Zero α] (p q : Option Bool) (v : Option α) :
    Value.mask p (Value.mask q v) = Value.mask (Value.and p q) v := by
  rcases p with _ | _ | _ <;> rfl

/-- A guard that is two guards of which at most one holds: the mask of a
value by it is the sum of the two masks, for every value and every
definedness pattern. -/
def Exclusive (c c₁ c₂ : Option Bool) : Prop :=
  ∀ v : Option ℝ, Value.mask c v = Value.add (Value.mask c₁ v) (Value.mask c₂ v)

/-- A disjunction is evaluated from the left: it is its first operand, or
the negation of that together with the second. -/
theorem Exclusive.or (p q : Option Bool) :
    Exclusive (Value.or p q) p (Value.and (Value.not p) q) := by
  intro v
  rcases p with _ | _ | _
  · rfl
  · exact (Value.add_zero_left _).symm
  · exact (Value.add_zero_right _).symm

/-- Behind a conjunct. -/
theorem Exclusive.and_right (a : Option Bool) {c c₁ c₂ : Option Bool} (h : Exclusive c c₁ c₂) :
    Exclusive (Value.and a c) (Value.and a c₁) (Value.and a c₂) := by
  intro v
  rcases a with _ | _ | _
  · rfl
  · exact (Value.add_zero_left _).symm
  · exact h v

/-- In front of a conjunct. -/
theorem Exclusive.and_left (b : Option Bool) {c c₁ c₂ : Option Bool} (h : Exclusive c c₁ c₂) :
    Exclusive (Value.and c b) (Value.and c₁ b) (Value.and c₂ b) := by
  intro v
  rw [← mask_mask, ← mask_mask, ← mask_mask]
  exact h (Value.mask b v)

/-- The domain of a mask of comparisons: the negations of the comparisons of
its guard, in their order, before the domain `q` of what it masks. -/
inductive MaskDomain (q : Option Bool) : Option Bool → Option Bool → Prop
  | last (s : Bool) (a b : Option ℝ) :
      MaskDomain q (compare s a b) (Value.or (compare (!s) b a) q)
  | cons (s : Bool) (a b : Option ℝ) {g d : Option Bool} (h : MaskDomain q g d) :
      MaskDomain q (Value.and (compare s a b) g) (Value.or (compare (!s) b a) d)

private theorem compare_none_left (s : Bool) (b : Option ℝ) : compare s none b = none := by
  cases s <;> rfl

private theorem compare_none_right (s : Bool) (a : Option ℝ) : compare s a none = none := by
  cases s <;> cases a <;> rfl

private theorem compare_negation (s : Bool) (x y : ℝ) :
    ∃ t : Bool, compare s (some x) (some y) = some t ∧ compare (!s) (some y) (some x) = some (!t) := by
  cases s
  · refine ⟨decide (x ≤ y), rfl, ?_⟩
    by_cases h : x ≤ y
    · simp [compare, Value.lt, h, not_lt.2 h]
    · simp [compare, Value.lt, h, not_le.1 h]
  · refine ⟨decide (x < y), rfl, ?_⟩
    by_cases h : x < y
    · simp [compare, Value.le, h, not_le.2 h]
    · simp [compare, Value.le, h, not_lt.1 h]

/-- A mask under the guard of its domain is the mask of what it masks under
the guard of the rest of that domain, for every definedness pattern: where a
comparison fails the mask is a zero and its negation holds. -/
theorem MaskDomain.mask {q g d : Option Bool} (h : MaskDomain q g d) (v : Option ℝ) :
    Binding.guardValue d (Value.mask g v) = Value.mask g (Binding.guardValue q v) := by
  induction h with
  | last s a b =>
    rcases a with _ | x
    · rw [compare_none_left, compare_none_right]; rfl
    rcases b with _ | y
    · rw [compare_none_right, compare_none_left]; rfl
    obtain ⟨t, h1, h2⟩ := compare_negation s x y
    rw [h1, h2]
    cases t <;> rfl
  | cons s a b _ ih =>
    rcases a with _ | x
    · rw [compare_none_left, compare_none_right]; rfl
    rcases b with _ | y
    · rw [compare_none_right, compare_none_left]; rfl
    obtain ⟨t, h1, h2⟩ := compare_negation s x y
    rw [h1, h2]
    cases t
    · rfl
    · exact ih

/-- The first comparison of the guard of such a mask leaves it with its
negation: what remains is the mask of the rest under the rest of the domain. -/
theorem mask_domain_split (s : Bool) (a b : Option ℝ) (g d : Option Bool) (v : Option ℝ) :
    Binding.guardValue (Value.or (compare (!s) b a) d)
        (Value.mask (Value.and (compare s a b) g) v) =
      Value.mask (compare s a b) (Binding.guardValue d (Value.mask g v)) := by
  rcases a with _ | x
  · rw [compare_none_left, compare_none_right]; rfl
  rcases b with _ | y
  · rw [compare_none_right, compare_none_left]; rfl
  obtain ⟨t, h1, h2⟩ := compare_negation s x y
  rw [h1, h2]
  cases t <;> rfl

/-- The casts of an Iverson bracket commute with its mask. -/
theorem cast_mask (p : Option Bool) (n : Option ℕ) :
    Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply (Value.mask p n))) =
      Value.mask p (Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply n))) := by
  rcases p with _ | _ | _ <;>
    simp [Value.mask, Function1.apply, Functions.castNZ, Functions.castZQ, Functions.castQR]

theorem cast_mask_and (p q : Option Bool) (n : Option ℕ) :
    Functions.castQR.apply (Functions.castZQ.apply
        (Functions.castNZ.apply (Value.mask (Value.and p q) n))) =
      Value.mask p (Functions.castQR.apply (Functions.castZQ.apply
        (Functions.castNZ.apply (Value.mask q n)))) := by
  rw [← mask_mask, cast_mask]

/-- The same for an integer below two casts and a rational below one. -/
theorem cast_mask_integer (p : Option Bool) (z : Option ℤ) :
    Functions.castQR.apply (Functions.castZQ.apply (Value.mask p z)) =
      Value.mask p (Functions.castQR.apply (Functions.castZQ.apply z)) := by
  rcases p with _ | _ | _ <;>
    simp [Value.mask, Function1.apply, Functions.castZQ, Functions.castQR]

theorem cast_mask_rational (p : Option Bool) (q : Option ℚ) :
    Functions.castQR.apply (Value.mask p q) = Value.mask p (Functions.castQR.apply q) := by
  rcases p with _ | _ | _ <;> simp [Value.mask, Function1.apply, Functions.castQR]

theorem cast_mask_and_integer (p q : Option Bool) (z : Option ℤ) :
    Functions.castQR.apply (Functions.castZQ.apply (Value.mask (Value.and p q) z)) =
      Value.mask p (Functions.castQR.apply (Functions.castZQ.apply (Value.mask q z))) := by
  rw [← mask_mask, cast_mask_integer]

theorem cast_mask_and_rational (p q : Option Bool) (r : Option ℚ) :
    Functions.castQR.apply (Value.mask (Value.and p q) r) =
      Value.mask p (Functions.castQR.apply (Value.mask q r)) := by
  rw [← mask_mask, cast_mask_rational]

/-- The casts are additive for every definedness pattern: those of a sum of
natural numbers, of integers and of rationals are the sum of the casts. -/
theorem cast_add_natural (a b : Option ℕ) :
    Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply
        (Functions.addN.apply a b))) =
      Value.add (Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply a)))
        (Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply b))) := by
  rcases a with _ | a <;> rcases b with _ | b <;>
    simp [Value.add, Function1.apply, Function2.apply, Functions.addN, Functions.castNZ,
      Functions.castZQ, Functions.castQR]

theorem cast_add_integer (a b : Option ℤ) :
    Functions.castQR.apply (Functions.castZQ.apply (Functions.addZ.apply a b)) =
      Value.add (Functions.castQR.apply (Functions.castZQ.apply a))
        (Functions.castQR.apply (Functions.castZQ.apply b)) := by
  rcases a with _ | a <;> rcases b with _ | b <;>
    simp [Value.add, Function1.apply, Function2.apply, Functions.addZ, Functions.castZQ,
      Functions.castQR]

theorem cast_add_rational (a b : Option ℚ) :
    Functions.castQR.apply (Functions.addQ.apply a b) =
      Value.add (Functions.castQR.apply a) (Functions.castQR.apply b) := by
  rcases a with _ | a <;> rcases b with _ | b <;>
    simp [Value.add, Function1.apply, Function2.apply, Functions.addQ, Functions.castQR]

/-- The casts are multiplicative for every definedness pattern: those of a
product of natural numbers, of integers and of rationals are the product of
the casts. -/
theorem cast_mul_natural (a b : Option ℕ) :
    Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply
        (Functions.mulN.apply a b))) =
      Value.mul (Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply a)))
        (Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply b))) := by
  rcases a with _ | a <;> rcases b with _ | b <;>
    simp [Value.mul, Function1.apply, Function2.apply, Functions.mulN, Functions.castNZ,
      Functions.castZQ, Functions.castQR]

theorem cast_mul_integer (a b : Option ℤ) :
    Functions.castQR.apply (Functions.castZQ.apply (Functions.mulZ.apply a b)) =
      Value.mul (Functions.castQR.apply (Functions.castZQ.apply a))
        (Functions.castQR.apply (Functions.castZQ.apply b)) := by
  rcases a with _ | a <;> rcases b with _ | b <;>
    simp [Value.mul, Function1.apply, Function2.apply, Functions.mulZ, Functions.castZQ,
      Functions.castQR]

theorem cast_mul_rational (a b : Option ℚ) :
    Functions.castQR.apply (Functions.mulQ.apply a b) =
      Value.mul (Functions.castQR.apply a) (Functions.castQR.apply b) := by
  rcases a with _ | a <;> rcases b with _ | b <;>
    simp [Value.mul, Function1.apply, Function2.apply, Functions.mulQ, Functions.castQR]

/-- So the casts of a power are the power of the casts. -/
theorem cast_pow_natural (a : Option ℕ) (n : ℕ) :
    Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply
        (a.map (fun x => x ^ n)))) =
      (Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply a))).map
        (fun x => x ^ n) := by
  rcases a with _ | a <;>
    simp [Function1.apply, Functions.castNZ, Functions.castZQ, Functions.castQR]

theorem cast_pow_integer (a : Option ℤ) (n : ℕ) :
    Functions.castQR.apply (Functions.castZQ.apply (a.map (fun x => x ^ n))) =
      (Functions.castQR.apply (Functions.castZQ.apply a)).map (fun x => x ^ n) := by
  rcases a with _ | a <;> simp [Function1.apply, Functions.castZQ, Functions.castQR]

theorem cast_pow_rational (a : Option ℚ) (n : ℕ) :
    Functions.castQR.apply (a.map (fun x => x ^ n)) =
      (Functions.castQR.apply a).map (fun x => x ^ n) := by
  rcases a with _ | a <;> simp [Function1.apply, Functions.castQR]

/-- A square and a cube are two and three factors, for every definedness
pattern. -/
theorem power_two (v : Option ℝ) : v.map (fun x => x ^ 2) = Value.mul v v := by
  rcases v with _ | v <;> simp [Value.mul, pow_two]

theorem power_three (v : Option ℝ) :
    v.map (fun x => x ^ 3) = Value.mul v (Value.mul v v) := by
  rcases v with _ | v <;> simp [Value.mul]; ring

/-- A cast bracket of a number is a real mask of that number: a natural
number below all three casts, an integer below two, a rational below one. -/
theorem bracket_natural (g : Option Bool) (k : Option ℕ) (n : ℕ) (q : ℚ)
    (h : k = some (Numeric.denote (s := .natural) n)) (hq : decide ((n : ℚ) = q) = true) :
    Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply (Value.mask g k))) =
      Value.mask g (some ((q : ℚ) : ℝ)) := by
  subst h
  have hq := of_decide_eq_true hq
  subst hq
  rcases g with _ | _ | _ <;>
    simp [Value.mask, Function1.apply, Functions.castNZ, Functions.castZQ, Functions.castQR,
      Numeric.denote]

theorem bracket_integer (g : Option Bool) (k : Option ℤ) (z : ℤ) (q : ℚ)
    (h : k = some (Numeric.denote (s := .integer) z)) (hq : decide ((z : ℚ) = q) = true) :
    Functions.castQR.apply (Functions.castZQ.apply (Value.mask g k)) =
      Value.mask g (some ((q : ℚ) : ℝ)) := by
  subst h
  have hq := of_decide_eq_true hq
  subst hq
  rcases g with _ | _ | _ <;>
    simp [Value.mask, Function1.apply, Functions.castZQ, Functions.castQR, Numeric.denote]

theorem bracket_rational (g : Option Bool) (k : Option ℚ) (q : ℚ)
    (h : k = some (Numeric.denote (s := .rational) q)) :
    Functions.castQR.apply (Value.mask g k) = Value.mask g (some ((q : ℚ) : ℝ)) := by
  subst h
  rcases g with _ | _ | _ <;> simp [Value.mask, Function1.apply, Functions.castQR, Numeric.denote]

/-- The density of a program is a mask of the guard. -/
structure Masked (f : ℝ → Option ℝ) (g : ℝ → Option Bool) (v : ℝ → Option ℝ) : Prop where
  equation : ∀ x, f x = Value.mask (g x) (v x)

theorem masked_first {w : ℝ → Option ℝ} {g : ℝ → Option Bool} {v : ℝ → Option ℝ}
    (h : ∀ x, w x = Value.mask (g x) (v x)) :
    Masked (DensityProgram.density (.weight w .lebesgue)) g v :=
  ⟨fun x => by simp only [DensityProgram.density, Value.mul_one_left, h x]⟩

/-- A total factor moves below the mask. -/
theorem masked_times {f w : ℝ → Option ℝ} {g : ℝ → Option Bool} {v : ℝ → Option ℝ}
    {q : List ℚ} {s : ℚ} (hf : Masked f g v) (hw : ExpPolynomial w q s) :
    Masked (fun x => Value.mul (f x) (w x)) g (fun x => Value.mul (v x) (w x)) :=
  ⟨fun x => by
    rw [hf.equation x, hw.equation x]
    rcases g x with _ | _ | _ <;> simp [Value.mask, Value.mul]⟩

/-- The value below the mask and its integral between the bounds. Each
antiderivative is evaluated at the partial bounds themselves, so the result
contains no application. The last operand of the difference is the literal
minus one of the frontend. -/
inductive IntervalTerms (a b m : Option ℝ) : (ℝ → Option ℝ) → Option ℝ → Prop
  | pure {v : ℝ → Option ℝ} {G : Option ℝ → Option ℝ} {p P : List ℚ} {r s : ℚ}
      (hv : ExpPolynomial v p r) (hG : ExpPolynomial (fun t => G (some t)) P s)
      (hd : expPrimitive P p r s = true) :
      IntervalTerms a b m v (Value.add (G b) (Value.mul m (G a)))
  | scaled {v : ℝ → Option ℝ} {G : Option ℝ → Option ℝ} {c : Option ℝ} {p P : List ℚ}
      {r s : ℚ} (hv : Scaled v c p r) (hG : ExpPolynomial (fun t => G (some t)) P s)
      (hd : expPrimitive P p r s = true) :
      IntervalTerms a b m v (Value.mul c (Value.add (G b) (Value.mul m (G a))))
  | add {v w : ℝ → Option ℝ} {s t : Option ℝ} :
      IntervalTerms a b m v s → IntervalTerms a b m w t →
      IntervalTerms a b m (fun x => Value.add (v x) (w x)) (Value.add s t)
  /-- A parameter may be missing throughout the interval. Its strict product
  stays inside the interval guard. -/
  | factor {v : ℝ → Option ℝ} {out : Option ℝ} (c : Option ℝ) : IntervalTerms a b m v out →
      IntervalTerms a b m (fun x => Value.mul c (v x)) (Value.mul c out)
  /-- A strict guard that does not mention the axis: where it does not hold
  the value is undefined everywhere, and so is the result. -/
  | guard {v : ℝ → Option ℝ} {out : Option ℝ} (q : Option Bool) :
      IntervalTerms a b m v out →
      IntervalTerms a b m (fun x => Binding.guardValue q (v x)) (Binding.guardValue q out)
  /-- Any continuous value with an antiderivative, and the same under a scale. -/
  | primitive {v : ℝ → Option ℝ} {G : Option ℝ → Option ℝ} {g F : ℝ → ℝ}
      (hv : ∀ x, v x = some (g x)) (hG : ∀ t, G (some t) = some (F t)) (hc : Continuous g)
      (hd : ∀ x, HasDerivAt F (g x) x) :
      IntervalTerms a b m v (Value.add (G b) (Value.mul m (G a)))
  | scaledPrimitive {v : ℝ → Option ℝ} {G : Option ℝ → Option ℝ} {c : Option ℝ} {g F : ℝ → ℝ}
      (hv : ∀ x, v x = Value.mul c (some (g x))) (hG : ∀ t, G (some t) = some (F t))
      (hc : Continuous g) (hd : ∀ x, HasDerivAt F (g x) x) :
      IntervalTerms a b m v (Value.mul c (Value.add (G b) (Value.mul m (G a))))
  /-- Any continuous value, with its integral between these bounds. Where a
  bound is missing the observation is, whatever stands here. -/
  | value {v : ℝ → Option ℝ} {g : ℝ → ℝ} {out : Option ℝ} (hv : ∀ x, v x = some (g x))
      (hc : Continuous g)
      (ho : ∀ l u, a = some l → b = some u → m = some (-1 : ℝ) →
        out = some (∫ x in l..u, g x)) : IntervalTerms a b m v out
  /-- A uniformly missing integrand requires a missing result whenever both
  endpoints exist, just as a continuous integrand requires its integral there. -/
  | missing {v : ℝ → Option ℝ} {out : Option ℝ} (hv : ∀ x, v x = none)
      (ho : ∀ l u, a = some l → b = some u → m = some (-1 : ℝ) → out = none) :
      IntervalTerms a b m v out

private theorem difference {G : Option ℝ → Option ℝ} {P p : List ℚ} {r s : ℚ}
    (hG : ExpPolynomial (fun t => G (some t)) P s) (hd : expPrimitive P p r s = true)
    (l u : ℝ) :
    Value.add (G (some u)) (Value.mul (some (-1)) (G (some l))) =
      some (∫ x in l..u, polyEval p x * Real.exp ((r : ℝ) * x)) := by
  rw [expPrimitive_integral hd, hG.equation u, hG.equation l]
  simp only [Value.mul, Value.add, Option.some.injEq]
  ring

/-- Either a continuous integrand with its integral, or nothing anywhere. -/
theorem IntervalTerms.sound {a b m : Option ℝ} {v : ℝ → Option ℝ} {out : Option ℝ}
    (h : IntervalTerms a b m v out) (hm : m = some (-1 : ℝ)) {l u : ℝ}
    (ha : a = some l) (hb : b = some u) :
    (∃ g : ℝ → ℝ, Continuous g ∧ (∀ x, v x = some (g x)) ∧ out = some (∫ x in l..u, g x)) ∨
      ((∀ x, v x = none) ∧ out = none) := by
  subst hm ha hb
  induction h with
  | @pure v G p P r s hv hG hd =>
    exact Or.inl ⟨_, expPolynomial_continuous p r, hv.equation, difference hG hd l u⟩
  | @scaled v G c p P r s hv hG hd =>
    cases c with
    | none => exact Or.inr ⟨fun x => by rw [hv.equation x]; rfl, rfl⟩
    | some c =>
      refine Or.inl ⟨fun x => c * (polyEval p x * Real.exp ((r : ℝ) * x)),
        continuous_const.mul (expPolynomial_continuous p r),
        fun x => by rw [hv.equation x]; rfl, ?_⟩
      rw [difference hG hd l u, intervalIntegral.integral_const_mul]
      rfl
  | @add v w s t _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨g, hg, hv, hs⟩ | ⟨hv, hs⟩
    · rcases ih₂ with ⟨k, hk, hw, ht⟩ | ⟨hw, ht⟩
      · refine Or.inl ⟨fun x => g x + k x, hg.add hk, fun x => ?_, ?_⟩
        · show Value.add (v x) (w x) = _
          rw [hv x, hw x]; rfl
        · rw [hs, ht, intervalIntegral.integral_add (hg.intervalIntegrable _ _)
            (hk.intervalIntegrable _ _)]
          rfl
      · refine Or.inr ⟨fun x => ?_, by rw [hs, ht]; rfl⟩
        show Value.add (v x) (w x) = _
        rw [hv x, hw x]; rfl
    · refine Or.inr ⟨fun x => ?_, by rw [hs]; rfl⟩
      show Value.add (v x) (w x) = _
      rw [hv x]; rfl
  | @factor v out c _ ih =>
    cases c with
    | none => exact Or.inr ⟨fun _ => rfl, rfl⟩
    | some c =>
      rcases ih with ⟨g, hc, hv, ho⟩ | ⟨hv, ho⟩
      · refine Or.inl ⟨fun x => c * g x, continuous_const.mul hc, fun x => ?_, ?_⟩
        · show Value.mul (some c) (v x) = _
          rw [hv x]; rfl
        · rw [ho, intervalIntegral.integral_const_mul]; rfl
      · exact Or.inr ⟨fun x => by change Value.mul (some c) (v x) = none; rw [hv x]; rfl,
          by rw [ho]; rfl⟩
  | @guard v out q _ ih =>
    by_cases hq : q = some true
    · subst hq
      exact ih
    · exact Or.inr ⟨fun x => by simp [Binding.guardValue, hq], by simp [Binding.guardValue, hq]⟩
  | @primitive v G g F hv hG hc hd =>
    refine Or.inl ⟨g, hc, hv, ?_⟩
    rw [hG u, hG l, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (hc.intervalIntegrable _ _)]
    simp only [Value.mul, Value.add, Option.some.injEq]
    ring
  | @scaledPrimitive v G c g F hv hG hc hd =>
    cases c with
    | none => exact Or.inr ⟨fun x => by rw [hv x]; rfl, rfl⟩
    | some c =>
      refine Or.inl ⟨fun x => c * g x, continuous_const.mul hc, fun x => by rw [hv x]; rfl, ?_⟩
      rw [hG u, hG l, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
          (hc.intervalIntegrable _ _)]
      simp only [Value.mul, Value.add, Option.some.injEq]
      ring
  | @value v g out hv hc ho => exact Or.inl ⟨g, hc, hv, ho l u rfl rfl rfl⟩
  | @missing v out hv ho => exact Or.inr ⟨hv, ho l u rfl rfl rfl⟩

theorem IntervalTerms.factorRight {a b m v out} (c : Option ℝ) (h : IntervalTerms a b m v out) :
    IntervalTerms a b m (fun x => Value.mul (v x) c) (Value.mul c out) := by
  have swap : (fun x => Value.mul (v x) c) = fun x => Value.mul c (v x) := by
    funext x
    cases c <;> cases v x <;> simp [Value.mul, mul_comm]
  rw [swap]
  exact .factor c h

private theorem and_some (p q : Bool) : Value.and (some p) (some q) = some (p && q) := by
  cases p <;> rfl

private theorem guard_defined (swap sl su : Bool) (l u x : ℝ) :
    intervalGuard swap sl su (some l) (some u) x =
      some (decide ((if sl then l < x else l ≤ x) ∧ (if su then x < u else x ≤ u))) := by
  cases swap <;> cases sl <;> cases su <;>
    simp [intervalGuard, compare, and_some, Value.lt, Value.le, Bool.and_comm]

private theorem compare_defined (s : Bool) (l u : ℝ) :
    compare s (some l) (some u) = some (decide (if s then l < u else l ≤ u)) := by
  cases s <;> simp [compare, Value.lt, Value.le]

private theorem zero_integral (f : ℝ → Option ℝ) (h : ∀ x, f x = some 0) :
    partialIntegral volume f = some 0 := by
  rw [funext h, partialIntegral_valid volume _ (fun _ => ⟨0, rfl⟩) (by simp)]
  simp

private theorem mask_decide (T : Prop) [Decidable T] (v : Option ℝ) :
    Value.mask (some (decide T)) v = if T then v else some 0 := by
  by_cases h : T <;> simp [h, Value.mask]

private theorem test_of_lt (s : Bool) {l u : ℝ} (h : l < u) :
    if s = true then l < u else l ≤ u := by
  split_ifs
  · exact h
  · exact le_of_lt h

private theorem le_of_test (s : Bool) {l u : ℝ} (h : if s = true then l < u else l ≤ u) :
    l ≤ u := by
  split_ifs at h
  · exact le_of_lt h
  · exact h

/-- The comparison of the bounds says exactly that the guard holds somewhere. -/
private theorem region_nonempty (sl su : Bool) {l u : ℝ}
    (h : if (sl || su) = true then l < u else l ≤ u) :
    ∃ x : ℝ, (if sl = true then l < x else l ≤ x) ∧ (if su = true then x < u else x ≤ u) := by
  revert h
  cases sl <;> cases su <;> intro h
  · exact ⟨l, le_refl l, h⟩
  · exact ⟨l, le_refl l, h⟩
  · exact ⟨u, h, le_refl u⟩
  · have h' : l < u := h
    exact ⟨(l + u) / 2, show l < (l + u) / 2 by linarith, show (l + u) / 2 < u by linarith⟩

private theorem region_empty (sl su : Bool) {l u : ℝ}
    (h : ¬(if (sl || su) = true then l < u else l ≤ u)) (x : ℝ) :
    ¬((if sl = true then l < x else l ≤ x) ∧ (if su = true then x < u else x ≤ u)) := by
  rintro ⟨h1, h2⟩
  apply h
  revert h1 h2
  cases sl <;> cases su <;> intro h1 h2
  · exact le_trans h1 h2
  · exact lt_of_le_of_lt h1 h2
  · exact lt_of_lt_of_le h1 h2
  · exact lt_trans h1 h2

/-- The observation of a guarded value between two partial bounds. -/
theorem interval_integral (swap sl su : Bool) (a b m : Option ℝ)
    {f v : ℝ → Option ℝ} {out : Option ℝ} (hm : m = some (Numeric.denote (s := .real) (-1 : ℚ)))
    (hf : Masked f (intervalGuard swap sl su a b) v) (ht : IntervalTerms a b m v out) :
    partialIntegral volume f = Value.mask (compare (sl || su) a b) out := by
  have hm : m = some (-1 : ℝ) := by rw [hm]; simp [Numeric.denote]
  have missing : ∀ y, f y = none → partialIntegral volume f = none := by
    intro y hy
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
    | none =>
      exact missing 0 (by
        rw [hf.equation]
        cases swap <;> cases sl <;> cases su <;> rfl)
    | some u =>
      refine missing (u - 1) ?_
      rw [hf.equation]
      cases swap <;> cases sl <;> cases su <;>
        simp [intervalGuard, compare, Value.and, Value.lt, Value.le, Value.mask]
  | some l =>
    cases b with
    | none =>
      have hn : compare (sl || su) (some l) none = none := by cases sl <;> cases su <;> rfl
      rw [hn]
      refine missing (l + 1) ?_
      rw [hf.equation]
      cases swap <;> cases sl <;> cases su <;>
        simp [intervalGuard, compare, Value.and, Value.lt, Value.le, Value.mask]
    | some u =>
      have hg := guard_defined swap sl su l u
      rw [compare_defined, mask_decide]
      rcases ht.sound hm rfl rfl with ⟨g, hc, hv, ho⟩ | ⟨hv, ho⟩
      · -- A continuous integrand on the interval, zero outside it.
        have total : ∀ x, Value.Defined (f x) := by
          intro x
          rw [hf.equation, hg, hv, mask_decide]
          split_ifs <;> exact ⟨_, rfl⟩
        have he : (fun x => (f x).getD 0) =ᵐ[volume] (Ioo l u).indicator g := by
          filter_upwards [ae_away [l, u]] with x hx
          have hl : x ≠ l := hx l (by simp)
          have hu : x ≠ u := hx u (by simp)
          rw [hf.equation, hg, hv, mask_decide]
          by_cases hi : x ∈ Ioo l u
          · have hin : (if sl = true then l < x else l ≤ x) ∧
                (if su = true then x < u else x ≤ u) := by
              constructor
              · split_ifs
                · exact hi.1
                · exact le_of_lt hi.1
              · split_ifs
                · exact hi.2
                · exact le_of_lt hi.2
            rw [if_pos hin, Set.indicator_of_mem hi, Option.getD_some]
          · have hout : ¬((if sl = true then l < x else l ≤ x) ∧
                (if su = true then x < u else x ≤ u)) := by
              rintro ⟨h1, h2⟩
              apply hi
              constructor
              · split_ifs at h1
                · exact h1
                · exact lt_of_le_of_ne h1 (Ne.symm hl)
              · split_ifs at h2
                · exact h2
                · exact lt_of_le_of_ne h2 hu
            rw [if_neg hout, Set.indicator_of_not_mem hi, Option.getD_some]
        have hi : Integrable ((Ioo l u).indicator g) volume :=
          (integrable_indicator_iff measurableSet_Ioo).mpr
            (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        rw [partialIntegral_valid volume f total ((integrable_congr he).mpr hi),
          integral_congr_ae he, integral_indicator measurableSet_Ioo, ho]
        by_cases hlu : l ≤ u
        · have hI : ∫ x in Ioo l u, g x = ∫ x in l..u, g x := by
            rw [intervalIntegral.integral_of_le hlu, integral_Ioc_eq_integral_Ioo]
          rw [hI]
          by_cases hT : (if (sl || su) = true then l < u else l ≤ u)
          · rw [if_pos hT]
          · have he' : l = u := by
              by_cases hlt : l < u
              · exact absurd (test_of_lt _ hlt) hT
              · exact le_antisymm hlu (not_lt.mp hlt)
            subst he'
            rw [if_neg hT, intervalIntegral.integral_same]
        · have hempty : Ioo l u = ∅ := Ioo_eq_empty (fun h => hlu (le_of_lt h))
          have hT : ¬(if (sl || su) = true then l < u else l ≤ u) :=
            fun h => hlu (le_of_test _ h)
          rw [hempty, Measure.restrict_empty, integral_zero_measure, if_neg hT]
      · -- A missing value is forgotten exactly on an empty interval.
        rw [ho]
        by_cases hT : (if (sl || su) = true then l < u else l ≤ u)
        · obtain ⟨x, hx⟩ := region_nonempty sl su hT
          rw [if_pos hT]
          refine missing x ?_
          rw [hf.equation, hg, hv, mask_decide, if_pos hx]
        · rw [if_neg hT]
          refine zero_integral f (fun x => ?_)
          rw [hf.equation, hg, mask_decide, if_neg (region_empty sl su hT x)]

/-! A half-line. Below one lower bound every term must decay: a negative
rate. The antiderivative then vanishes at infinity, so the result is its
value at the bound with the opposite sign, and no limit is left behind. -/

/-! A value that need only be defined where the guard holds, between two real
bounds. The terms above are continuous everywhere; a quotient is not defined
at a zero of its denominator. -/

/-- Where the comparison of the bounds fails the guard holds nowhere. -/
theorem interval_observation_empty (swap sl su : Bool) (l u : ℝ) {f v : ℝ → Option ℝ}
    (hf : Masked f (intervalGuard swap sl su (some l) (some u)) v)
    (hT : ¬(if (sl || su) = true then l < u else l ≤ u)) :
    partialIntegral volume f = some 0 := by
  refine zero_integral f fun x => ?_
  rw [hf.equation, guard_defined, mask_decide, if_neg (region_empty sl su hT x)]

/-- A value that is undefined at a point of the guard is not observed. -/
theorem interval_observation_missing (swap sl su : Bool) (l u : ℝ) {f v : ℝ → Option ℝ}
    (hf : Masked f (intervalGuard swap sl su (some l) (some u)) v) {x : ℝ}
    (hx : (if sl = true then l < x else l ≤ x) ∧ (if su = true then x < u else x ≤ u))
    (hv : v x = none) : partialIntegral volume f = none := by
  apply if_neg
  intro hd
  obtain ⟨r, hr⟩ := hd.1 x
  rw [hf.equation, guard_defined, mask_decide, if_pos hx, hv] at hr
  cases hr

/-- A value that is a real function wherever the guard holds is observed as
the integral of that function between the bounds where it is integrable
there, and not at all otherwise. -/
theorem interval_observation_value (swap sl su : Bool) (l u : ℝ) {f v : ℝ → Option ℝ}
    (hf : Masked f (intervalGuard swap sl su (some l) (some u)) v) {g : ℝ → ℝ}
    (hg : ∀ x, ((if sl = true then l < x else l ≤ x) ∧ (if su = true then x < u else x ≤ u)) →
      v x = some (g x)) :
    (IntegrableOn g (Ioo l u) volume →
        partialIntegral volume f = some (∫ x in Ioo l u, g x)) ∧
      (¬ IntegrableOn g (Ioo l u) volume → partialIntegral volume f = none) := by
  have total : ∀ x, Value.Defined (f x) := by
    intro x
    rw [hf.equation, guard_defined, mask_decide]
    by_cases h : (if sl = true then l < x else l ≤ x) ∧ (if su = true then x < u else x ≤ u)
    · rw [if_pos h]
      exact ⟨_, hg x h⟩
    · rw [if_neg h]
      exact ⟨_, rfl⟩
  have he : (fun x => (f x).getD 0) =ᵐ[volume] (Ioo l u).indicator g := by
    filter_upwards [ae_away [l, u]] with x hx
    have hl : x ≠ l := hx l (by simp)
    have hu : x ≠ u := hx u (by simp)
    rw [hf.equation, guard_defined, mask_decide]
    by_cases hi : x ∈ Ioo l u
    · have hin : (if sl = true then l < x else l ≤ x) ∧
          (if su = true then x < u else x ≤ u) := by
        constructor
        · split_ifs
          · exact hi.1
          · exact le_of_lt hi.1
        · split_ifs
          · exact hi.2
          · exact le_of_lt hi.2
      rw [if_pos hin, hg x hin, Set.indicator_of_mem hi, Option.getD_some]
    · have hout : ¬((if sl = true then l < x else l ≤ x) ∧
          (if su = true then x < u else x ≤ u)) := by
        rintro ⟨h1, h2⟩
        apply hi
        constructor
        · split_ifs at h1
          · exact h1
          · exact lt_of_le_of_ne h1 (Ne.symm hl)
        · split_ifs at h2
          · exact h2
          · exact lt_of_le_of_ne h2 hu
      rw [if_neg hout, Set.indicator_of_not_mem hi, Option.getD_some]
  refine ⟨fun hi => ?_, fun hn => ?_⟩
  · have hI : Integrable ((Ioo l u).indicator g) volume :=
      (integrable_indicator_iff measurableSet_Ioo).mpr hi
    rw [partialIntegral_valid volume f total ((integrable_congr he).mpr hI),
      integral_congr_ae he, integral_indicator measurableSet_Ioo]
  · apply if_neg
    rintro ⟨_, hint⟩
    exact hn ((integrable_indicator_iff measurableSet_Ioo).mp ((integrable_congr he).mp hint))

/-- A value that is undefined is not observed where the guard holds
somewhere. -/
theorem interval_observation_undefined (swap sl su : Bool) (l u : ℝ) {f v : ℝ → Option ℝ}
    (hf : Masked f (intervalGuard swap sl su (some l) (some u)) v) (hv : ∀ x, v x = none)
    (hT : if (sl || su) = true then l < u else l ≤ u) : partialIntegral volume f = none := by
  obtain ⟨x, hx⟩ := region_nonempty sl su hT
  exact interval_observation_missing swap sl su l u hf hx (hv x)

/-- The same above one real bound. -/
theorem above_observation_value (strict : Bool) (l : ℝ) {v : ℝ → Option ℝ} {g : ℝ → ℝ}
    (hg : ∀ x, (if strict = true then l < x else l ≤ x) → v x = some (g x)) :
    (IntegrableOn g (Ioi l) volume →
        partialIntegral volume (fun x => Value.mask (compare strict (some l) (some x)) (v x)) =
          some (∫ x in Ioi l, g x)) ∧
      (¬ IntegrableOn g (Ioi l) volume →
        partialIntegral volume (fun x => Value.mask (compare strict (some l) (some x)) (v x)) =
          none) := by
  have total : ∀ x, Value.Defined (Value.mask (compare strict (some l) (some x)) (v x)) := by
    intro x
    rw [compare_defined, mask_decide]
    by_cases h : (if strict = true then l < x else l ≤ x)
    · rw [if_pos h]
      exact ⟨_, hg x h⟩
    · rw [if_neg h]
      exact ⟨_, rfl⟩
  have he : (fun x => (Value.mask (compare strict (some l) (some x)) (v x)).getD 0) =ᵐ[volume]
      (Ioi l).indicator g := by
    filter_upwards [ae_away [l]] with x hx
    have hl : x ≠ l := hx l (by simp)
    rw [compare_defined, mask_decide]
    by_cases hi : x ∈ Ioi l
    · have hin : (if strict = true then l < x else l ≤ x) := test_of_lt strict hi
      rw [if_pos hin, hg x hin, Set.indicator_of_mem hi, Option.getD_some]
    · have hout : ¬(if strict = true then l < x else l ≤ x) := fun h1 =>
        hi (lt_of_le_of_ne (le_of_test strict h1) (Ne.symm hl))
      rw [if_neg hout, Set.indicator_of_not_mem hi, Option.getD_some]
  refine ⟨fun hi => ?_, fun hn => ?_⟩
  · have hI : Integrable ((Ioi l).indicator g) volume :=
      (integrable_indicator_iff measurableSet_Ioi).mpr hi
    rw [partialIntegral_valid volume _ total ((integrable_congr he).mpr hI),
      integral_congr_ae he, integral_indicator measurableSet_Ioi]
  · apply if_neg
    rintro ⟨_, hint⟩
    exact hn ((integrable_indicator_iff measurableSet_Ioi).mp ((integrable_congr he).mp hint))

/-- And below one. -/
theorem below_observation_value (strict : Bool) (u : ℝ) {v : ℝ → Option ℝ} {g : ℝ → ℝ}
    (hg : ∀ x, (if strict = true then x < u else x ≤ u) → v x = some (g x)) :
    (IntegrableOn g (Iio u) volume →
        partialIntegral volume (fun x => Value.mask (compare strict (some x) (some u)) (v x)) =
          some (∫ x in Iio u, g x)) ∧
      (¬ IntegrableOn g (Iio u) volume →
        partialIntegral volume (fun x => Value.mask (compare strict (some x) (some u)) (v x)) =
          none) := by
  have total : ∀ x, Value.Defined (Value.mask (compare strict (some x) (some u)) (v x)) := by
    intro x
    rw [compare_defined, mask_decide]
    by_cases h : (if strict = true then x < u else x ≤ u)
    · rw [if_pos h]
      exact ⟨_, hg x h⟩
    · rw [if_neg h]
      exact ⟨_, rfl⟩
  have he : (fun x => (Value.mask (compare strict (some x) (some u)) (v x)).getD 0) =ᵐ[volume]
      (Iio u).indicator g := by
    filter_upwards [ae_away [u]] with x hx
    have hu : x ≠ u := hx u (by simp)
    rw [compare_defined, mask_decide]
    by_cases hi : x ∈ Iio u
    · have hin : (if strict = true then x < u else x ≤ u) := test_of_lt strict hi
      rw [if_pos hin, hg x hin, Set.indicator_of_mem hi, Option.getD_some]
    · have hout : ¬(if strict = true then x < u else x ≤ u) := fun h1 =>
        hi (lt_of_le_of_ne (le_of_test strict h1) hu)
      rw [if_neg hout, Set.indicator_of_not_mem hi, Option.getD_some]
  refine ⟨fun hi => ?_, fun hn => ?_⟩
  · have hI : Integrable ((Iio u).indicator g) volume :=
      (integrable_indicator_iff measurableSet_Iio).mpr hi
    rw [partialIntegral_valid volume _ total ((integrable_congr he).mpr hI),
      integral_congr_ae he, integral_indicator measurableSet_Iio]
  · apply if_neg
    rintro ⟨_, hint⟩
    exact hn ((integrable_indicator_iff measurableSet_Iio).mp ((integrable_congr he).mp hint))

open Filter Asymptotics Topology in
theorem polyEval_isBigO_exp (p : List ℚ) {b : ℝ} (hb : 0 < b) :
    (polyEval p) =O[atTop] fun x => Real.exp (b * x) := by
  induction p generalizing b with
  | nil =>
    exact (isBigO_zero _ _).congr_left (fun _ => rfl)
  | cons c p ih =>
    have hc : (fun _ : ℝ => (c : ℝ)) =O[atTop] fun x => Real.exp (b * x) := by
      refine IsBigO.of_bound |(c : ℝ)| ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      have h1 : (1 : ℝ) ≤ Real.exp (b * x) := Real.one_le_exp (mul_nonneg hb.le hx)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      nlinarith [abs_nonneg (c : ℝ)]
    have hx : (fun x : ℝ => x) =O[atTop] fun x => Real.exp (b / 2 * x) := by
      simpa using (isLittleO_pow_exp_pos_mul_atTop 1 (half_pos hb)).isBigO
    have hm := hx.mul (ih (half_pos hb))
    have he : (fun x : ℝ => Real.exp (b / 2 * x) * Real.exp (b / 2 * x)) =
        fun x => Real.exp (b * x) := by
      funext x; rw [← Real.exp_add]; congr 1; ring
    rw [he] at hm
    exact hc.add hm

open Filter Asymptotics Topology in
theorem expPolynomial_isBigO (p : List ℚ) {r : ℝ} (hr : r < 0) :
    (fun x => polyEval p x * Real.exp (r * x)) =O[atTop] fun x => Real.exp (-(-r / 2) * x) := by
  have hp := polyEval_isBigO_exp p (show (0 : ℝ) < -r / 2 by linarith)
  have hm := hp.mul (isBigO_refl (fun x : ℝ => Real.exp (r * x)) atTop)
  have he : (fun x : ℝ => Real.exp (-r / 2 * x) * Real.exp (r * x)) =
      fun x => Real.exp (-(-r / 2) * x) := by
    funext x; rw [← Real.exp_add]; congr 1; ring
  rwa [he] at hm

open Filter Topology in
theorem expPolynomial_tendsto (p : List ℚ) {r : ℝ} (hr : r < 0) :
    Tendsto (fun x => polyEval p x * Real.exp (r * x)) atTop (𝓝 0) := by
  refine (expPolynomial_isBigO p hr).trans_tendsto ?_
  have hb : (0 : ℝ) < -r / 2 := by linarith
  have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hb)
  refine ht.congr (fun x => ?_)
  simp only [Function.comp_apply, id]
  congr 1; ring

theorem expPolynomial_integrableOn (p : List ℚ) {r : ℚ} (hr : (r : ℝ) < 0) (l : ℝ) :
    IntegrableOn (fun x => polyEval p x * Real.exp ((r : ℝ) * x)) (Ioi l) volume :=
  integrable_of_isBigO_exp_neg (show (0 : ℝ) < -(r : ℝ) / 2 by linarith)
    (expPolynomial_continuous p r).continuousOn (expPolynomial_isBigO p hr)

theorem expPrimitive_integral_Ioi {P p : List ℚ} {r s : ℚ} (h : expPrimitive P p r s = true)
    (hr : (r : ℝ) < 0) (l : ℝ) :
    ∫ x in Ioi l, polyEval p x * Real.exp ((r : ℝ) * x) =
      0 - polyEval P l * Real.exp ((s : ℝ) * l) := by
  have hs : s = r := by
    simp only [expPrimitive, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.symm
  have hs' : (s : ℝ) < 0 := by rw [hs]; exact hr
  exact integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => expPrimitive_deriv h x)
    (expPolynomial_integrableOn p hr l) (expPolynomial_tendsto P hs')

/-- The value below the mask of one lower bound and its integral. Every
antiderivative is strict in the bound, so a missing bound is missing in the
result without a mask. -/
inductive HalfLineTerms (a m : Option ℝ) : (ℝ → Option ℝ) → Option ℝ → Prop
  | pure {v : ℝ → Option ℝ} {G : Option ℝ → Option ℝ} {p P : List ℚ} {r s : ℚ}
      (hv : ExpPolynomial v p r) (hG : ExpPolynomial (fun t => G (some t)) P s)
      (h0 : G none = none) (hd : expPrimitive P p r s = true) (hr : decide (r < 0) = true) :
      HalfLineTerms a m v (Value.mul m (G a))
  | scaled {v : ℝ → Option ℝ} {G : Option ℝ → Option ℝ} {c : Option ℝ} {p P : List ℚ}
      {r s : ℚ} (hv : Scaled v c p r) (hG : ExpPolynomial (fun t => G (some t)) P s)
      (h0 : G none = none) (hd : expPrimitive P p r s = true) (hr : decide (r < 0) = true) :
      HalfLineTerms a m v (Value.mul c (Value.mul m (G a)))
  | add {v w : ℝ → Option ℝ} {s t : Option ℝ} :
      HalfLineTerms a m v s → HalfLineTerms a m w t →
      HalfLineTerms a m (fun x => Value.add (v x) (w x)) (Value.add s t)
  /-- A strict guard that does not mention the axis. -/
  | guard {v : ℝ → Option ℝ} {out : Option ℝ} (q : Option Bool) :
      HalfLineTerms a m v out →
      HalfLineTerms a m (fun x => Binding.guardValue q (v x)) (Binding.guardValue q out)
  /-- Any value that is integrable above every bound with an antiderivative
  that vanishes at infinity and is strict in the bound, and the same under a
  scale. -/
  | primitive {v : ℝ → Option ℝ} {G : Option ℝ → Option ℝ} {g F : ℝ → ℝ}
      (hv : ∀ x, v x = some (g x)) (hG : ∀ t, G (some t) = some (F t)) (h0 : G none = none)
      (hi : ∀ l, IntegrableOn g (Ioi l) volume) (hd : ∀ x, HasDerivAt F (g x) x)
      (ht : Filter.Tendsto F Filter.atTop (nhds 0)) :
      HalfLineTerms a m v (Value.mul m (G a))
  | scaledPrimitive {v : ℝ → Option ℝ} {G : Option ℝ → Option ℝ} {c : Option ℝ} {g F : ℝ → ℝ}
      (hv : ∀ x, v x = Value.mul c (some (g x))) (hG : ∀ t, G (some t) = some (F t))
      (h0 : G none = none) (hi : ∀ l, IntegrableOn g (Ioi l) volume)
      (hd : ∀ x, HasDerivAt F (g x) x) (ht : Filter.Tendsto F Filter.atTop (nhds 0)) :
      HalfLineTerms a m v (Value.mul c (Value.mul m (G a)))
  /-- Any value that is integrable above every bound, with its integral above
  this one, and the same under a scale. -/
  | value {v : ℝ → Option ℝ} {g : ℝ → ℝ} {out : Option ℝ} (hv : ∀ x, v x = some (g x))
      (hi : ∀ l, IntegrableOn g (Ioi l) volume) (h0 : a = none → out = none)
      (ho : ∀ l, a = some l → out = some (∫ x in Ioi l, g x)) : HalfLineTerms a m v out
  | scaledValue {v : ℝ → Option ℝ} {c : Option ℝ} {g : ℝ → ℝ} {out : Option ℝ}
      (hv : ∀ x, v x = Value.mul c (some (g x))) (hi : ∀ l, IntegrableOn g (Ioi l) volume)
      (h0 : a = none → out = none) (ho : ∀ l, a = some l → out = some (∫ x in Ioi l, g x)) :
      HalfLineTerms a m v (Value.mul c out)

theorem HalfLineTerms.missing {a m : Option ℝ} {v : ℝ → Option ℝ} {out : Option ℝ}
    (h : HalfLineTerms a m v out) (ha : a = none) : out = none := by
  subst ha
  induction h with
  | pure _ _ h0 _ _ => rw [h0]; cases m <;> rfl
  | @scaled v G c p P r s _ _ h0 _ _ => rw [h0]; cases m <;> cases c <;> rfl
  | add _ _ ih₁ _ => rw [ih₁]; rfl
  | guard q _ ih => rw [ih]; simp [Binding.guardValue]
  | primitive _ _ h0 _ _ _ => rw [h0]; cases m <;> rfl
  | @scaledPrimitive v G c g F _ _ h0 _ _ _ => rw [h0]; cases m <;> cases c <;> rfl
  | value _ _ h0 _ => exact h0 rfl
  | @scaledValue v c g out _ _ h0 _ => rw [h0 rfl]; cases c <;> rfl

theorem HalfLineTerms.sound {a m : Option ℝ} {v : ℝ → Option ℝ} {out : Option ℝ}
    (h : HalfLineTerms a m v out) (hm : m = some (-1 : ℝ)) {l : ℝ} (ha : a = some l) :
    (∃ g : ℝ → ℝ, IntegrableOn g (Ioi l) volume ∧ (∀ x, v x = some (g x)) ∧
        out = some (∫ x in Ioi l, g x)) ∨ ((∀ x, v x = none) ∧ out = none) := by
  subst hm ha
  induction h with
  | @pure v G p P r s hv hG _ hd hr =>
    have hr' : (r : ℝ) < 0 := by exact_mod_cast of_decide_eq_true hr
    refine Or.inl ⟨_, expPolynomial_integrableOn p hr' l, hv.equation, ?_⟩
    rw [expPrimitive_integral_Ioi hd hr', hG.equation l]
    simp only [Value.mul, Option.some.injEq]
    ring
  | @scaled v G c p P r s hv hG _ hd hr =>
    have hr' : (r : ℝ) < 0 := by exact_mod_cast of_decide_eq_true hr
    cases c with
    | none => exact Or.inr ⟨fun x => by rw [hv.equation x]; rfl, rfl⟩
    | some c =>
      refine Or.inl ⟨fun x => c * (polyEval p x * Real.exp ((r : ℝ) * x)),
        (expPolynomial_integrableOn p hr' l).const_mul c,
        fun x => by rw [hv.equation x]; rfl, ?_⟩
      rw [integral_const_mul, expPrimitive_integral_Ioi hd hr', hG.equation l]
      simp only [Value.mul, Option.some.injEq]
      ring
  | @add v w s t _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨g, hg, hv, hs⟩ | ⟨hv, hs⟩
    · rcases ih₂ with ⟨k, hk, hw, ht⟩ | ⟨hw, ht⟩
      · refine Or.inl ⟨fun x => g x + k x, hg.add hk, fun x => ?_, ?_⟩
        · show Value.add (v x) (w x) = _
          rw [hv x, hw x]; rfl
        · rw [hs, ht, integral_add hg hk]
          rfl
      · refine Or.inr ⟨fun x => ?_, by rw [hs, ht]; rfl⟩
        show Value.add (v x) (w x) = _
        rw [hv x, hw x]; rfl
    · refine Or.inr ⟨fun x => ?_, by rw [hs]; rfl⟩
      show Value.add (v x) (w x) = _
      rw [hv x]; rfl
  | @guard v out q _ ih =>
    by_cases hq : q = some true
    · subst hq
      exact ih
    · exact Or.inr ⟨fun x => by simp [Binding.guardValue, hq], by simp [Binding.guardValue, hq]⟩
  | @primitive v G g F hv hG _ hi hd ht =>
    refine Or.inl ⟨g, hi l, hv, ?_⟩
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hd x) (hi l) ht, hG l]
    simp only [Value.mul, Option.some.injEq]
    ring
  | @scaledPrimitive v G c g F hv hG _ hi hd ht =>
    cases c with
    | none => exact Or.inr ⟨fun x => by rw [hv x]; rfl, rfl⟩
    | some c =>
      refine Or.inl ⟨fun x => c * g x, (hi l).const_mul c, fun x => by rw [hv x]; rfl, ?_⟩
      rw [integral_const_mul, integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hd x) (hi l) ht,
        hG l]
      simp only [Value.mul, Option.some.injEq]
      ring
  | @value v g out hv hi _ ho => exact Or.inl ⟨g, hi l, hv, ho l rfl⟩
  | @scaledValue v c g out hv hi _ ho =>
    cases c with
    | none => exact Or.inr ⟨fun x => by rw [hv x]; rfl, rfl⟩
    | some c =>
      refine Or.inl ⟨fun x => c * g x, (hi l).const_mul c, fun x => by rw [hv x]; rfl, ?_⟩
      rw [ho l rfl, integral_const_mul]
      rfl

/-- The observation of a guarded value above one partial bound. -/
theorem halfline_integral (strict : Bool) (a m : Option ℝ)
    {f v : ℝ → Option ℝ} {out : Option ℝ} (hm : m = some (Numeric.denote (s := .real) (-1 : ℚ)))
    (hf : Masked f (fun x => compare strict a (some x)) v) (ht : HalfLineTerms a m v out) :
    partialIntegral volume f = out := by
  have hm : m = some (-1 : ℝ) := by rw [hm]; simp [Numeric.denote]
  have missing : ∀ y, f y = none → partialIntegral volume f = none := by
    intro y hy
    apply if_neg
    intro hd
    obtain ⟨r, hr⟩ := hd.1 y
    rw [hy] at hr
    cases hr
  cases a with
  | none =>
    rw [ht.missing rfl]
    exact missing 0 (by rw [hf.equation]; cases strict <;> rfl)
  | some l =>
    have hg : ∀ x, compare strict (some l) (some x) =
        some (decide (if strict = true then l < x else l ≤ x)) := compare_defined strict l
    rcases ht.sound hm rfl with ⟨g, hi, hv, ho⟩ | ⟨hv, ho⟩
    · have total : ∀ x, Value.Defined (f x) := by
        intro x
        rw [hf.equation, hg, hv, mask_decide]
        split_ifs <;> exact ⟨_, rfl⟩
      have he : (fun x => (f x).getD 0) =ᵐ[volume] (Ioi l).indicator g := by
        filter_upwards [ae_away [l]] with x hx
        have hl : x ≠ l := hx l (by simp)
        rw [hf.equation, hg, hv, mask_decide]
        by_cases hin : x ∈ Ioi l
        · have hc : (if strict = true then l < x else l ≤ x) := by
            split_ifs
            · exact hin
            · exact le_of_lt hin
          rw [if_pos hc, Set.indicator_of_mem hin, Option.getD_some]
        · have hc : ¬(if strict = true then l < x else l ≤ x) := by
            intro h
            apply hin
            split_ifs at h
            · exact h
            · exact lt_of_le_of_ne h (Ne.symm hl)
          rw [if_neg hc, Set.indicator_of_not_mem hin, Option.getD_some]
      have hint : Integrable ((Ioi l).indicator g) volume :=
        (integrable_indicator_iff measurableSet_Ioi).mpr hi
      rw [partialIntegral_valid volume f total ((integrable_congr he).mpr hint),
        integral_congr_ae he, integral_indicator measurableSet_Ioi, ho]
    · rw [ho]
      refine missing (l + 1) ?_
      rw [hf.equation, hg, hv, mask_decide]
      have hc : (if strict = true then l < l + 1 else l ≤ l + 1) := by
        split_ifs <;> linarith
      rw [if_pos hc]

/-- The value below the mask of one upper bound and its integral: the mirror
image of a lower bound. Every antiderivative vanishes at minus infinity and
is strict in the bound, so the result is its value there. -/
inductive UpperTerms (b : Option ℝ) : (ℝ → Option ℝ) → Option ℝ → Prop
  | add {v w : ℝ → Option ℝ} {s t : Option ℝ} :
      UpperTerms b v s → UpperTerms b w t →
      UpperTerms b (fun x => Value.add (v x) (w x)) (Value.add s t)
  /-- A strict guard that does not mention the axis. -/
  | guard {v : ℝ → Option ℝ} {out : Option ℝ} (q : Option Bool) :
      UpperTerms b v out →
      UpperTerms b (fun x => Binding.guardValue q (v x)) (Binding.guardValue q out)
  /-- Any value that is integrable below every bound with an antiderivative
  that vanishes at minus infinity and is strict in the bound, and the same
  under a scale. -/
  | primitive {v : ℝ → Option ℝ} {G : Option ℝ → Option ℝ} {g F : ℝ → ℝ}
      (hv : ∀ x, v x = some (g x)) (hG : ∀ t, G (some t) = some (F t)) (h0 : G none = none)
      (hi : ∀ u, IntegrableOn g (Iic u) volume) (hd : ∀ x, HasDerivAt F (g x) x)
      (ht : Filter.Tendsto F Filter.atBot (nhds 0)) :
      UpperTerms b v (G b)
  | scaledPrimitive {v : ℝ → Option ℝ} {G : Option ℝ → Option ℝ} {c : Option ℝ} {g F : ℝ → ℝ}
      (hv : ∀ x, v x = Value.mul c (some (g x))) (hG : ∀ t, G (some t) = some (F t))
      (h0 : G none = none) (hi : ∀ u, IntegrableOn g (Iic u) volume)
      (hd : ∀ x, HasDerivAt F (g x) x) (ht : Filter.Tendsto F Filter.atBot (nhds 0)) :
      UpperTerms b v (Value.mul c (G b))
  /-- Any value that is integrable below every bound, with its integral below
  this one, and the same under a scale. -/
  | value {v : ℝ → Option ℝ} {g : ℝ → ℝ} {out : Option ℝ} (hv : ∀ x, v x = some (g x))
      (hi : ∀ u, IntegrableOn g (Iic u) volume) (h0 : b = none → out = none)
      (ho : ∀ u, b = some u → out = some (∫ x in Iic u, g x)) : UpperTerms b v out
  | scaledValue {v : ℝ → Option ℝ} {c : Option ℝ} {g : ℝ → ℝ} {out : Option ℝ}
      (hv : ∀ x, v x = Value.mul c (some (g x))) (hi : ∀ u, IntegrableOn g (Iic u) volume)
      (h0 : b = none → out = none) (ho : ∀ u, b = some u → out = some (∫ x in Iic u, g x)) :
      UpperTerms b v (Value.mul c out)

theorem UpperTerms.missing {b : Option ℝ} {v : ℝ → Option ℝ} {out : Option ℝ}
    (h : UpperTerms b v out) (hb : b = none) : out = none := by
  subst hb
  induction h with
  | add _ _ ih₁ _ => rw [ih₁]; rfl
  | guard q _ ih => rw [ih]; simp [Binding.guardValue]
  | primitive _ _ h0 _ _ _ => exact h0
  | @scaledPrimitive v G c g F _ _ h0 _ _ _ => rw [h0]; cases c <;> rfl
  | value _ _ h0 _ => exact h0 rfl
  | @scaledValue v c g out _ _ h0 _ => rw [h0 rfl]; cases c <;> rfl

theorem UpperTerms.sound {b : Option ℝ} {v : ℝ → Option ℝ} {out : Option ℝ}
    (h : UpperTerms b v out) {u : ℝ} (hb : b = some u) :
    (∃ g : ℝ → ℝ, IntegrableOn g (Iic u) volume ∧ (∀ x, v x = some (g x)) ∧
        out = some (∫ x in Iic u, g x)) ∨ ((∀ x, v x = none) ∧ out = none) := by
  subst hb
  induction h with
  | @add v w s t _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨g, hg, hv, hs⟩ | ⟨hv, hs⟩
    · rcases ih₂ with ⟨k, hk, hw, ht⟩ | ⟨hw, ht⟩
      · refine Or.inl ⟨fun x => g x + k x, hg.add hk, fun x => ?_, ?_⟩
        · show Value.add (v x) (w x) = _
          rw [hv x, hw x]; rfl
        · rw [hs, ht, integral_add hg hk]
          rfl
      · refine Or.inr ⟨fun x => ?_, by rw [hs, ht]; rfl⟩
        show Value.add (v x) (w x) = _
        rw [hv x, hw x]; rfl
    · refine Or.inr ⟨fun x => ?_, by rw [hs]; rfl⟩
      show Value.add (v x) (w x) = _
      rw [hv x]; rfl
  | @guard v out q _ ih =>
    by_cases hq : q = some true
    · subst hq
      exact ih
    · exact Or.inr ⟨fun x => by simp [Binding.guardValue, hq], by simp [Binding.guardValue, hq]⟩
  | @primitive v G g F hv hG _ hi hd ht =>
    refine Or.inl ⟨g, hi u, hv, ?_⟩
    rw [integral_Iic_of_hasDerivAt_of_tendsto' (fun x _ => hd x) (hi u) ht, hG u, sub_zero]
  | @scaledPrimitive v G c g F hv hG _ hi hd ht =>
    cases c with
    | none => exact Or.inr ⟨fun x => by rw [hv x]; rfl, rfl⟩
    | some c =>
      refine Or.inl ⟨fun x => c * g x, (hi u).const_mul c, fun x => by rw [hv x]; rfl, ?_⟩
      rw [integral_const_mul, integral_Iic_of_hasDerivAt_of_tendsto' (fun x _ => hd x) (hi u) ht,
        hG u, sub_zero]
      rfl
  | @value v g out hv hi _ ho => exact Or.inl ⟨g, hi u, hv, ho u rfl⟩
  | @scaledValue v c g out hv hi _ ho =>
    cases c with
    | none => exact Or.inr ⟨fun x => by rw [hv x]; rfl, rfl⟩
    | some c =>
      refine Or.inl ⟨fun x => c * g x, (hi u).const_mul c, fun x => by rw [hv x]; rfl, ?_⟩
      rw [ho u rfl, integral_const_mul]
      rfl

/-- The observation of a guarded value below one partial bound. -/
theorem upper_integral (strict : Bool) (b : Option ℝ) {f v : ℝ → Option ℝ} {out : Option ℝ}
    (hf : Masked f (fun x => compare strict (some x) b) v) (ht : UpperTerms b v out) :
    partialIntegral volume f = out := by
  have missing : ∀ y, f y = none → partialIntegral volume f = none := by
    intro y hy
    apply if_neg
    intro hd
    obtain ⟨r, hr⟩ := hd.1 y
    rw [hy] at hr
    cases hr
  cases b with
  | none =>
    rw [ht.missing rfl]
    exact missing 0 (by rw [hf.equation]; cases strict <;> rfl)
  | some u =>
    have hg : ∀ x, compare strict (some x) (some u) =
        some (decide (if strict = true then x < u else x ≤ u)) := fun x => compare_defined strict x u
    rcases ht.sound rfl with ⟨g, hi, hv, ho⟩ | ⟨hv, ho⟩
    · have total : ∀ x, Value.Defined (f x) := by
        intro x
        rw [hf.equation, hg, hv, mask_decide]
        split_ifs <;> exact ⟨_, rfl⟩
      have he : (fun x => (f x).getD 0) =ᵐ[volume] (Iic u).indicator g := by
        filter_upwards [ae_away [u]] with x hx
        have hu : x ≠ u := hx u (by simp)
        rw [hf.equation, hg, hv, mask_decide]
        by_cases hin : x ∈ Iic u
        · have hc : (if strict = true then x < u else x ≤ u) := by
            split_ifs
            · exact lt_of_le_of_ne hin hu
            · exact hin
          rw [if_pos hc, Set.indicator_of_mem hin, Option.getD_some]
        · have hc : ¬(if strict = true then x < u else x ≤ u) := by
            intro h
            apply hin
            split_ifs at h
            · exact le_of_lt h
            · exact h
          rw [if_neg hc, Set.indicator_of_not_mem hin, Option.getD_some]
      have hint : Integrable ((Iic u).indicator g) volume :=
        (integrable_indicator_iff measurableSet_Iic).mpr hi
      rw [partialIntegral_valid volume f total ((integrable_congr he).mpr hint),
        integral_congr_ae he, integral_indicator measurableSet_Iic, ho]
    · rw [ho]
      refine missing (u - 1) ?_
      rw [hf.equation, hg, hv, mask_decide]
      have hc : (if strict = true then u - 1 < u else u - 1 ≤ u) := by
        split_ifs <;> linarith
      rw [if_pos hc]

/-! An observation that is not one of the forms above is given by the
integral of its mask. Under a strict guard that does not mention the axis it
is undefined where the guard fails: the mask holds somewhere, and there the
value is undefined. -/

theorem masked_guard_integral {g : ℝ → Option Bool} {v : ℝ → Option ℝ} {out : Option ℝ}
    (q : Option Bool) (hg : (∃ x, g x = some true) ∨ ∀ x, g x = none)
    (h : partialIntegral volume (fun x => Value.mask (g x) (v x)) = out) :
    partialIntegral volume (fun x => Value.mask (g x) (Binding.guardValue q (v x))) =
      Binding.guardValue q out := by
  by_cases hq : q = some true
  · subst hq
    exact h
  · have hv : ∀ x, Binding.guardValue q (v x) = none := fun x => by simp [Binding.guardValue, hq]
    have hout : Binding.guardValue q out = none := by simp [Binding.guardValue, hq]
    rw [hout]
    apply if_neg
    intro hd
    rcases hg with ⟨y, hy⟩ | hn
    · obtain ⟨r, hr⟩ := hd.1 y
      simp only [hy, hv] at hr
      cases hr
    · obtain ⟨r, hr⟩ := hd.1 0
      simp only [hn] at hr
      cases hr

/-- Above a bound that is defined the mask holds somewhere. -/
theorem compare_lower_cases (strict : Bool) (a : Option ℝ) :
    (∃ x : ℝ, compare strict a (some x) = some true) ∨ ∀ x : ℝ, compare strict a (some x) = none := by
  rcases a with _ | l
  · exact Or.inr fun x => by cases strict <;> rfl
  · exact Or.inl ⟨l + 1, by cases strict <;> simp [compare, Value.lt, Value.le]⟩

/-- So it does below one. -/
theorem compare_upper_cases (strict : Bool) (b : Option ℝ) :
    (∃ x : ℝ, compare strict (some x) b = some true) ∨ ∀ x : ℝ, compare strict (some x) b = none := by
  rcases b with _ | u
  · exact Or.inr fun x => by cases strict <;> rfl
  · exact Or.inl ⟨u - 1, by cases strict <;> simp [compare, Value.lt, Value.le]⟩

/-! A value that is undefined everywhere is observed as undefined between
bounds and beyond a single bound. -/

theorem IntervalTerms.undefined {a b m : Option ℝ} {v : ℝ → Option ℝ} (hv : ∀ x, v x = none) :
    IntervalTerms a b m v none :=
  .missing hv (fun _ _ _ _ _ => rfl)

theorem HalfLineTerms.undefined {a m : Option ℝ} {v : ℝ → Option ℝ} (hv : ∀ x, v x = none) :
    HalfLineTerms a m v none :=
  HalfLineTerms.scaledPrimitive (c := none) (G := fun o => o.map fun _ => 0) (g := fun _ => 0)
    (F := fun _ => 0) hv (fun _ => rfl) rfl (fun _ => integrableOn_zero)
    (fun x => hasDerivAt_const x 0) tendsto_const_nhds

theorem UpperTerms.undefined {b : Option ℝ} {v : ℝ → Option ℝ} (hv : ∀ x, v x = none) :
    UpperTerms b v none :=
  UpperTerms.scaledPrimitive (c := none) (G := fun o => o.map fun _ => 0) (g := fun _ => 0)
    (F := fun _ => 0) hv (fun _ => rfl) rfl (fun _ => integrableOn_zero)
    (fun x => hasDerivAt_const x 0) tendsto_const_nhds

/-! Observations that add. An integral is additive only where both parts
exist, and an observation is also missing where its density is defined but
not integrable. The observations between bounds are never missing for that
reason: their density is integrable, or undefined somewhere. -/

/-- An observation with its value, in a form that adds: the density is
defined everywhere and integrable with this integral, or it is undefined
somewhere and the value with it. -/
def Piece (f : ℝ → Option ℝ) (out : Option ℝ) : Prop :=
  ((∀ x, Value.Defined (f x)) ∧ Integrable (fun x => (f x).getD 0) volume ∧
      out = some (∫ x, (f x).getD 0)) ∨ ((∃ x, f x = none) ∧ out = none)

theorem Piece.integral {f : ℝ → Option ℝ} {out : Option ℝ} (h : Piece f out) :
    partialIntegral volume f = out := by
  rcases h with ⟨hd, hi, ho⟩ | ⟨⟨x, hx⟩, ho⟩
  · rw [ho]
    exact partialIntegral_valid volume f hd hi
  · rw [ho]
    apply if_neg
    intro hd
    obtain ⟨r, hr⟩ := hd.1 x
    rw [hx] at hr
    cases hr

/-- An observation that is missing only where its density is undefined
somewhere. -/
theorem Piece.of_integral {f : ℝ → Option ℝ} {out : Option ℝ}
    (h : partialIntegral volume f = out) (hu : out = none → ∃ x, f x = none) : Piece f out := by
  by_cases hc : (∀ x, Value.Defined (f x)) ∧ Integrable (fun x => (f x).getD 0) volume
  · exact Or.inl ⟨hc.1, hc.2, by rw [← h]; exact partialIntegral_valid volume f hc.1 hc.2⟩
  · have hn : out = none := by
      rw [← h]
      exact if_neg hc
    exact Or.inr ⟨hu hn, hn⟩

/-- The sum of two such observations is one, for every definedness pattern. -/
theorem Piece.add {f g : ℝ → Option ℝ} {s t : Option ℝ} (hf : Piece f s) (hg : Piece g t) :
    Piece (fun x => Value.add (f x) (g x)) (Value.add s t) := by
  rcases hf with ⟨hfd, hfi, hs⟩ | ⟨⟨x, hx⟩, hs⟩
  · rcases hg with ⟨hgd, hgi, ht⟩ | ⟨⟨x, hx⟩, ht⟩
    · have he : (fun x => (Value.add (f x) (g x)).getD 0) =
          fun x => (f x).getD 0 + (g x).getD 0 := by
        funext x
        obtain ⟨a, ha⟩ := hfd x
        obtain ⟨b, hb⟩ := hgd x
        rw [ha, hb]
        rfl
      refine Or.inl ⟨fun x => ?_, by rw [he]; exact hfi.add hgi, ?_⟩
      · obtain ⟨a, ha⟩ := hfd x
        obtain ⟨b, hb⟩ := hgd x
        exact ⟨a + b, by show Value.add (f x) (g x) = _; rw [ha, hb]; rfl⟩
      · rw [he, integral_add hfi hgi, hs, ht]
        rfl
    · refine Or.inr ⟨⟨x, ?_⟩, by rw [ht]; cases s <;> rfl⟩
      show Value.add (f x) (g x) = none
      rw [hx]
      cases f x <;> rfl
  · refine Or.inr ⟨⟨x, ?_⟩, by rw [hs]; rfl⟩
    show Value.add (f x) (g x) = none
    rw [hx]
    rfl

/-- Beside an observation that adds, the rest of a weight is observed by
itself, whatever it is: where the observation exists the sum is integrable
exactly where the rest is, and where it is missing the sum is undefined
somewhere. -/
theorem Piece.add_integral {f : ℝ → Option ℝ} {s : Option ℝ} (hf : Piece f s)
    (g : ℝ → Option ℝ) :
    partialIntegral volume (fun x => Value.add (f x) (g x)) =
      Value.add s (partialIntegral volume g) := by
  rcases hf with ⟨hfd, hfi, hs⟩ | ⟨⟨x, hx⟩, hs⟩
  · by_cases hc : (∀ x, Value.Defined (g x)) ∧ Integrable (fun x => (g x).getD 0) volume
    · have he : (fun x => (Value.add (f x) (g x)).getD 0) =
          fun x => (f x).getD 0 + (g x).getD 0 := by
        funext x
        obtain ⟨a, ha⟩ := hfd x
        obtain ⟨b, hb⟩ := hc.1 x
        rw [ha, hb]
        rfl
      have hd : ∀ x, Value.Defined (Value.add (f x) (g x)) := fun x => by
        obtain ⟨a, ha⟩ := hfd x
        obtain ⟨b, hb⟩ := hc.1 x
        exact ⟨a + b, by rw [ha, hb]; rfl⟩
      rw [partialIntegral_valid volume g hc.1 hc.2,
        partialIntegral_valid volume _ hd (by rw [he]; exact hfi.add hc.2), he,
        integral_add hfi hc.2, hs]
      rfl
    · have hg : partialIntegral volume g = none := if_neg hc
      have hgd : (∀ x, Value.Defined (Value.add (f x) (g x))) → ∀ x, Value.Defined (g x) :=
        fun hd x => by
          obtain ⟨r, hr⟩ := hd x
          cases hgx : g x with
          | none =>
            rw [hgx] at hr
            cases hfx : f x <;> rw [hfx] at hr <;> cases hr
          | some b => exact ⟨b, rfl⟩
      have hn : partialIntegral volume (fun x => Value.add (f x) (g x)) = none := by
        apply if_neg
        rintro ⟨hd, hi⟩
        refine hc ⟨hgd hd, ?_⟩
        have he : (fun x => (g x).getD 0) =
            fun x => (Value.add (f x) (g x)).getD 0 - (f x).getD 0 := by
          funext x
          obtain ⟨a, ha⟩ := hfd x
          obtain ⟨b, hb⟩ := hgd hd x
          rw [ha, hb]
          show b = a + b - a
          ring
        rw [he]
        exact hi.sub hfi
      rw [hn, hg, hs]
      rfl
  · have hn : partialIntegral volume (fun x => Value.add (f x) (g x)) = none := by
      apply if_neg
      rintro ⟨hd, _⟩
      obtain ⟨r, hr⟩ := hd x
      have hr' : Value.add (f x) (g x) = some r := hr
      rw [hx] at hr'
      cases hr'
    rw [hn, hs]
    rfl

/-- A weight as an observation that adds plus a rest: the summand that is the
rest, wherever it stands in the sum. -/
structure Apart (w f g : ℝ → Option ℝ) : Prop where
  equation : ∀ x, w x = Value.add (f x) (g x)

/-- The rest is the second summand. -/
theorem Apart.right (f g : ℝ → Option ℝ) : Apart (fun x => Value.add (f x) (g x)) f g :=
  ⟨fun _ => rfl⟩

/-- The rest is the first summand. -/
theorem Apart.left (f g : ℝ → Option ℝ) : Apart (fun x => Value.add (g x) (f x)) f g :=
  ⟨fun x => by cases g x <;> cases f x <;> simp [Value.add, add_comm]⟩

/-- The rest is in the first summand. -/
theorem Apart.inLeft {a f g : ℝ → Option ℝ} (h : Apart a f g) (b : ℝ → Option ℝ) :
    Apart (fun x => Value.add (a x) (b x)) (fun x => Value.add (f x) (b x)) g :=
  ⟨fun x => by
    show Value.add (a x) (b x) = _
    rw [h.equation]
    cases f x <;> cases g x <;> cases b x <;> simp [Value.add, add_right_comm]⟩

/-- The rest is in the second summand. -/
theorem Apart.inRight (a : ℝ → Option ℝ) {b f g : ℝ → Option ℝ} (h : Apart b f g) :
    Apart (fun x => Value.add (a x) (b x)) (fun x => Value.add (a x) (f x)) g :=
  ⟨fun x => by
    show Value.add (a x) (b x) = _
    rw [h.equation]
    cases a x <;> cases f x <;> cases g x <;> simp [Value.add, add_assoc]⟩

/-- Between two bounds a missing observation is undefined somewhere. -/
theorem interval_undefined (swap sl su : Bool) (a b m : Option ℝ) {f v : ℝ → Option ℝ}
    {out : Option ℝ} (hm : m = some (Numeric.denote (s := .real) (-1 : ℚ)))
    (hf : Masked f (intervalGuard swap sl su a b) v) (ht : IntervalTerms a b m v out)
    (hn : Value.mask (compare (sl || su) a b) out = none) : ∃ x, f x = none := by
  have hm : m = some (-1 : ℝ) := by rw [hm]; simp [Numeric.denote]
  cases a with
  | none =>
    cases b with
    | none =>
      exact ⟨0, by rw [hf.equation]; cases swap <;> cases sl <;> cases su <;> rfl⟩
    | some u =>
      refine ⟨u - 1, ?_⟩
      rw [hf.equation]
      cases swap <;> cases sl <;> cases su <;>
        simp [intervalGuard, compare, Value.and, Value.lt, Value.le, Value.mask]
  | some l =>
    cases b with
    | none =>
      refine ⟨l + 1, ?_⟩
      rw [hf.equation]
      cases swap <;> cases sl <;> cases su <;>
        simp [intervalGuard, compare, Value.and, Value.lt, Value.le, Value.mask]
    | some u =>
      have hg := guard_defined swap sl su l u
      rw [compare_defined, mask_decide] at hn
      by_cases hT : (if (sl || su) = true then l < u else l ≤ u)
      · rw [if_pos hT] at hn
        rcases ht.sound hm rfl rfl with ⟨g, _, _, ho⟩ | ⟨hv, _⟩
        · rw [ho] at hn
          cases hn
        · obtain ⟨x, hx⟩ := region_nonempty sl su hT
          exact ⟨x, by rw [hf.equation, hg, hv, mask_decide, if_pos hx]⟩
      · rw [if_neg hT] at hn
        cases hn

theorem interval_piece (swap sl su : Bool) (a b m : Option ℝ) {f v : ℝ → Option ℝ}
    {out : Option ℝ} (hm : m = some (Numeric.denote (s := .real) (-1 : ℚ)))
    (hf : Masked f (intervalGuard swap sl su a b) v) (ht : IntervalTerms a b m v out) :
    Piece f (Value.mask (compare (sl || su) a b) out) :=
  .of_integral (interval_integral swap sl su a b m hm hf ht)
    (interval_undefined swap sl su a b m hm hf ht)

/-- Above one bound a missing observation is undefined somewhere. -/
theorem halfline_undefined (strict : Bool) (a m : Option ℝ) {f v : ℝ → Option ℝ}
    {out : Option ℝ} (hm : m = some (Numeric.denote (s := .real) (-1 : ℚ)))
    (hf : Masked f (fun x => compare strict a (some x)) v) (ht : HalfLineTerms a m v out)
    (hn : out = none) : ∃ x, f x = none := by
  have hm : m = some (-1 : ℝ) := by rw [hm]; simp [Numeric.denote]
  cases a with
  | none => exact ⟨0, by rw [hf.equation]; cases strict <;> rfl⟩
  | some l =>
    rcases ht.sound hm rfl with ⟨g, _, _, ho⟩ | ⟨hv, _⟩
    · rw [ho] at hn
      cases hn
    · refine ⟨l + 1, ?_⟩
      rw [hf.equation, compare_defined, hv, mask_decide]
      have hc : (if strict = true then l < l + 1 else l ≤ l + 1) := by
        split_ifs <;> linarith
      rw [if_pos hc]

theorem halfline_piece (strict : Bool) (a m : Option ℝ) {f v : ℝ → Option ℝ} {out : Option ℝ}
    (hm : m = some (Numeric.denote (s := .real) (-1 : ℚ)))
    (hf : Masked f (fun x => compare strict a (some x)) v) (ht : HalfLineTerms a m v out) :
    Piece f out :=
  .of_integral (halfline_integral strict a m hm hf ht) (halfline_undefined strict a m hm hf ht)

/-- Below one bound a missing observation is undefined somewhere. -/
theorem upper_undefined (strict : Bool) (b : Option ℝ) {f v : ℝ → Option ℝ} {out : Option ℝ}
    (hf : Masked f (fun x => compare strict (some x) b) v) (ht : UpperTerms b v out)
    (hn : out = none) : ∃ x, f x = none := by
  cases b with
  | none => exact ⟨0, by rw [hf.equation]; cases strict <;> rfl⟩
  | some u =>
    rcases ht.sound rfl with ⟨g, _, _, ho⟩ | ⟨hv, _⟩
    · rw [ho] at hn
      cases hn
    · refine ⟨u - 1, ?_⟩
      rw [hf.equation, compare_defined, hv, mask_decide]
      have hc : (if strict = true then u - 1 < u else u - 1 ≤ u) := by
        split_ifs <;> linarith
      rw [if_pos hc]

theorem upper_piece (strict : Bool) (b : Option ℝ) {f v : ℝ → Option ℝ} {out : Option ℝ}
    (hf : Masked f (fun x => compare strict (some x) b) v) (ht : UpperTerms b v out) :
    Piece f out :=
  .of_integral (upper_integral strict b hf ht) (upper_undefined strict b hf ht)

end QSym.Distribution.StepSource

namespace QSym.Distribution.DensityProgram

/-- A product distributes over a sum, for every definedness pattern. -/
theorem _root_.QSym.Value.add_mul (a b c : Option ℝ) :
    Value.mul (Value.add a b) c = Value.add (Value.mul a c) (Value.mul b c) := by
  cases a <;> cases b <;> cases c <;> simp [Value.add, Value.mul, _root_.add_mul]

theorem _root_.QSym.Value.mul_add (a b c : Option ℝ) :
    Value.mul a (Value.add b c) = Value.add (Value.mul a b) (Value.mul a c) := by
  cases a <;> cases b <;> cases c <;> simp [Value.add, Value.mul, _root_.mul_add]

/-- A mask distributes over a sum: it is not strict, and the masked sum
vanishes where the masked summands do. -/
theorem _root_.QSym.Value.mask_add (g : Option Bool) (a b : Option ℝ) :
    Value.mask g (Value.add a b) = Value.add (Value.mask g a) (Value.mask g b) := by
  rcases g with _ | _ | _ <;> simp [Value.mask, Value.add]

/-- A partial value is the sum of its masks on the two sides of a point that
is defined: one of the two comparisons holds, and the other mask is zero. -/
theorem _root_.QSym.Value.split (v : Option ℝ) (x : ℝ) {p : Option ℝ} (q : ℚ)
    (hp : p = some (Numeric.denote (s := .real) q)) :
    v = Value.add (Value.mask (Value.lt (some x) p) v) (Value.mask (Value.le p (some x)) v) := by
  rw [hp]
  by_cases h : x < Numeric.denote (s := .real) q
  · have h' : ¬ Numeric.denote (s := .real) q ≤ x := not_le.2 h
    cases v <;> simp [Value.lt, Value.le, Value.mask, Value.add, h, h']
  · have h' : Numeric.denote (s := .real) q ≤ x := not_lt.1 h
    cases v <;> simp [Value.lt, Value.le, Value.mask, Value.add, h, h']

/-- The same at a point that is a term, where the term exists: nothing else
is asked of the point. -/
theorem _root_.QSym.Value.split_at (v : Option ℝ) (x : ℝ) {p : Option ℝ} (hp : Value.Defined p) :
    v = Value.add (Value.mask (Value.lt (some x) p) v) (Value.mask (Value.le p (some x)) v) := by
  obtain ⟨c, rfl⟩ := hp
  by_cases h : x < c
  · have h' : ¬ c ≤ x := not_le.2 h
    cases v <;> simp [Value.lt, Value.le, Value.mask, Value.add, h, h']
  · have h' : c ≤ x := not_lt.1 h
    cases v <;> simp [Value.lt, Value.le, Value.mask, Value.add, h, h']

/-- From a point on, a partial value is the sum of its masks up to a later
point and from there. -/
theorem _root_.QSym.Value.split_between (v : Option ℝ) (x : ℝ) {p r : Option ℝ} (q s : ℚ)
    (hp : p = some (Numeric.denote (s := .real) q)) (hr : r = some (Numeric.denote (s := .real) s))
    (h : decide (q ≤ s) = true) :
    Value.mask (Value.le p (some x)) v =
      Value.add (Value.mask (Value.and (Value.le p (some x)) (Value.lt (some x) r)) v)
        (Value.mask (Value.le r (some x)) v) := by
  rw [hp, hr]
  have hqs : Numeric.denote (s := .real) q ≤ Numeric.denote (s := .real) s := by
    have : (q : ℝ) ≤ s := by exact_mod_cast of_decide_eq_true h
    simpa [Numeric.denote] using this
  by_cases h1 : Numeric.denote (s := .real) q ≤ x
  · by_cases h2 : x < Numeric.denote (s := .real) s
    · have h3 : ¬ Numeric.denote (s := .real) s ≤ x := not_le.2 h2
      cases v <;> simp [Value.lt, Value.le, Value.and, Value.mask, Value.add, h1, h2, h3]
    · have h3 : Numeric.denote (s := .real) s ≤ x := not_lt.1 h2
      cases v <;> simp [Value.lt, Value.le, Value.and, Value.mask, Value.add, h1, h2, h3]
  · have h3 : ¬ Numeric.denote (s := .real) s ≤ x := fun h3 => h1 (hqs.trans h3)
    cases v <;> simp [Value.lt, Value.le, Value.and, Value.mask, Value.add, h1, h3]

/-- Summands, some under the guard of their domain: the sum, the guards in
order, and the sum of the bare summands. -/
inductive GuardedSum : Option ℝ → List (Option Bool) → Option ℝ → Prop
  | bare (v : Option ℝ) : GuardedSum v [] v
  | guard (d : Option Bool) (v : Option ℝ) : GuardedSum (Binding.guardValue d v) [d] v
  | add {a b x y : Option ℝ} {ds es : List (Option Bool)} (ha : GuardedSum a ds x)
      (hb : GuardedSum b es y) : GuardedSum (Value.add a b) (ds ++ es) (Value.add x y)

theorem foldr_guard (ds : List (Option Bool)) (x : Option ℝ) :
    ds.foldr Binding.guardValue x = if ∀ d ∈ ds, d = some true then x else none := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [List.foldr_cons, ih]
    by_cases hd : d = some true
    · subst hd
      by_cases hr : ∀ d ∈ ds, d = some true
      · simp [Binding.guardValue, hr]
      · simp [Binding.guardValue, hr]
    · have hn : ¬ ∀ e ∈ d :: ds, e = some true := fun h => hd (h d (List.mem_cons_self))
      rw [if_neg hn]
      rcases d with _ | _ | _
      · rfl
      · rfl
      · exact absurd rfl hd

/-- The guards leave a sum together: it is missing where one of them fails. -/
theorem GuardedSum.sound {a x : Option ℝ} {ds : List (Option Bool)} (h : GuardedSum a ds x) :
    a = ds.foldr Binding.guardValue x := by
  induction h with
  | bare v => rfl
  | guard d v => rfl
  | add ha hb iha ihb =>
    rw [iha, ihb, foldr_guard, foldr_guard, foldr_guard]
    rename_i ds es
    by_cases h1 : ∀ d ∈ ds, d = some true
    · by_cases h2 : ∀ d ∈ es, d = some true
      · have h3 : ∀ d ∈ ds ++ es, d = some true := fun d hd =>
          (List.mem_append.1 hd).elim (h1 d) (h2 d)
        rw [if_pos h1, if_pos h2, if_pos h3]
      · have h3 : ¬ ∀ d ∈ ds ++ es, d = some true := fun h =>
          h2 fun d hd => h d (List.mem_append.2 (Or.inr hd))
        rw [if_pos h1, if_neg h2, if_neg h3]
        rename_i x y
        cases x <;> rfl
    · have h3 : ¬ ∀ d ∈ ds ++ es, d = some true := fun h =>
        h1 fun d hd => h d (List.mem_append.2 (Or.inl hd))
      rw [if_neg h1, if_neg h3]
      rfl

/-- Weights that agree at every point have the same mass. -/
theorem mass_pointwise {w v : ℝ → Option ℝ} (h : ∀ x, w x = v x) :
    massValue (DensityProgram.weight w .lebesgue).presentation =
      massValue (DensityProgram.weight v .lebesgue).presentation := by
  rw [funext h]

/-- The mass of a weight that is such an observation, as of a sum of them. -/
theorem presentation_mass_pieces {w f : ℝ → Option ℝ} {out : Option ℝ}
    (h : StepSource.Piece f out) (hw : ∀ x, w x = f x) :
    massValue (DensityProgram.weight w .lebesgue).presentation = out := by
  rw [mass_bridge, DensityProgram.mass, Model.densityMassValue_eq]
  have he : (DensityProgram.weight w .lebesgue).density = f := by
    funext x
    simp only [DensityProgram.density, Value.mul_one_left, hw x]
  rw [he]
  exact h.integral

/-- The mass of a weight that is such an observation plus a rest: the value
of the observation plus the mass of the rest, for every definedness pattern
and whether the rest is integrable or not. -/
theorem presentation_mass_rest {w v f g : ℝ → Option ℝ} {out : Option ℝ}
    (h : StepSource.Piece f out) (ha : StepSource.Apart v f g) (hw : ∀ x, w x = v x) :
    massValue (DensityProgram.weight w .lebesgue).presentation =
      Value.add out (massValue (DensityProgram.weight g .lebesgue).presentation) := by
  rw [mass_bridge, mass_bridge, DensityProgram.mass, DensityProgram.mass,
    Model.densityMassValue_eq, Model.densityMassValue_eq]
  have he : (DensityProgram.weight w .lebesgue).density = fun x => Value.add (f x) (g x) := by
    funext x
    simp only [DensityProgram.density, Value.mul_one_left, hw x, ha.equation x]
  have hg : (DensityProgram.weight g .lebesgue).density = g := by
    funext x
    simp only [DensityProgram.density, Value.mul_one_left]
  rw [he, hg]
  exact h.add_integral g

/-- The domain of a value under a guard: where the condition exists and holds,
and the value under it exists. -/
theorem domain_guard {α : Type} {p : Option Bool} {x : Option α} {dp dx : Option Bool}
    (hp : Domain.Correct p dp) (hx : Domain.Correct x dx) :
    Domain.Correct (Binding.guardValue p x) (Value.and (Value.and dp p) dx) := by
  rw [hp, hx]
  rcases p with _ | _ | _ <;> rfl

/-- The domain of a value after another: where both exist. -/
theorem domain_after {α β : Type} {x : Option α} {y : Option β} {dx dy : Option Bool}
    (hx : Domain.Correct x dx) (hy : Domain.Correct y dy) :
    Domain.Correct (x.bind fun _ => y) (Value.and dx dy) := by
  rw [hx, hy]
  cases x <;> rfl

/-- The domain of a sum: where both summands exist. -/
theorem domain_add {α : Type} [Add α] {x y : Option α} {dx dy : Option Bool}
    (hx : Domain.Correct x dx) (hy : Domain.Correct y dy) :
    Domain.Correct (Value.add x y) (Value.and dx dy) := by
  rw [hx, hy]
  cases x <;> cases y <;> rfl

/-- An observation of any kind is one that adds, where its value exists
wherever its weight exists at a point: a value that is missing then has a
weight that is undefined there. The domain `d` of the weight at the point and
the domain `e` of the value have normal forms; that of `d` is that of `d ∧ e`. -/
theorem observed_piece {f : ℝ → Option ℝ} {out : Option ℝ}
    (h : massValue (DensityProgram.weight f .lebesgue).presentation = out) (x₀ : ℝ)
    {d e X : Option Bool} (hd : Domain.Correct (f x₀) d) (he : Domain.Correct out e)
    (h1 : Value.Refines d X) (h2 : Value.Refines (Value.and d e) X) : StepSource.Piece f out := by
  rw [mass_bridge, DensityProgram.mass, Model.densityMassValue_eq] at h
  have hf : (DensityProgram.weight f .lebesgue).density = f := by
    funext x
    simp only [DensityProgram.density, Value.mul_one_left]
  rw [hf] at h
  refine StepSource.Piece.of_integral h fun hn => ⟨x₀, ?_⟩
  cases hx : f x₀ with
  | none => rfl
  | some v =>
    have hdt : d = some true := by rw [hd, hx]; rfl
    have hef : e = some false := by rw [he, hn]; rfl
    have hX := h1 true hdt
    have hY := h2 false (by rw [hdt, hef]; rfl)
    rw [hX] at hY
    cases hY

/-- The same with the value under the guard of its domain, which says nothing:
it holds wherever the value exists. -/
theorem observed_piece_guarded {f : ℝ → Option ℝ} {out : Option ℝ}
    (h : massValue (DensityProgram.weight f .lebesgue).presentation = out) (x₀ : ℝ)
    {d e X G : Option Bool} (hd : Domain.Correct (f x₀) d) (he : Domain.Correct out e)
    (h1 : Value.Refines d X) (h2 : Value.Refines (Value.and d e) X) (h3 : Value.Refines e G) :
    StepSource.Piece f (Binding.guardValue G out) := by
  have hg : Binding.guardValue G out = out := by
    cases ho : out with
    | none => unfold Binding.guardValue; split <;> rfl
    | some v => rw [h3 true (by rw [he, ho]; rfl)]; rfl
  rw [hg]
  exact observed_piece h x₀ hd he h1 h2

/-- An observation of any kind is one that adds where a condition `g` holds
and its value exists wherever `g` holds and its weight exists at a point:
the normal form of `g ∧ d` is that of `(g ∧ d) ∧ e`. So it is under a guard
by `g`, where the domain of the weight alone does not make the value
exist: a Gaussian whose curvature is a term, under the guard that the
variance is positive. -/
theorem observed_piece_given {g : Option Bool} (hg : g = some true) {f : ℝ → Option ℝ}
    {out : Option ℝ}
    (h : massValue (DensityProgram.weight f .lebesgue).presentation = out) (x₀ : ℝ)
    {d e X : Option Bool} (hd : Domain.Correct (f x₀) d) (he : Domain.Correct out e)
    (h1 : Value.Refines (Value.and g d) X) (h2 : Value.Refines (Value.and (Value.and g d) e) X) :
    StepSource.Piece f out := by
  subst hg
  exact observed_piece h x₀ hd he h1 h2

/-- The same with the value under the guard of its domain. -/
theorem observed_piece_given_guarded {g : Option Bool} (hg : g = some true)
    {f : ℝ → Option ℝ} {out : Option ℝ}
    (h : massValue (DensityProgram.weight f .lebesgue).presentation = out) (x₀ : ℝ)
    {d e X G : Option Bool} (hd : Domain.Correct (f x₀) d) (he : Domain.Correct out e)
    (h1 : Value.Refines (Value.and g d) X) (h2 : Value.Refines (Value.and (Value.and g d) e) X)
    (h3 : Value.Refines e G) : StepSource.Piece f (Binding.guardValue G out) := by
  subst hg
  exact observed_piece_guarded h x₀ hd he h1 h2 h3

/-- The mass of a density that is a mask of a value, by the integral of the
mask. -/
theorem presentation_mass_direct (p : DensityProgram) {g : ℝ → Option Bool}
    {v : ℝ → Option ℝ} {out : Option ℝ} (hf : StepSource.Masked p.density g v)
    (h : partialIntegral MeasureTheory.volume (fun x => Value.mask (g x) (v x)) = out) :
    massValue p.presentation = out := by
  rw [mass_bridge, DensityProgram.mass, Model.densityMassValue_eq]
  show partialIntegral MeasureTheory.volume p.density = out
  rw [show p.density = fun x => Value.mask (g x) (v x) from funext hf.equation]
  exact h

theorem presentation_mass_upper (p : DensityProgram) (strict : Bool) (b : Option ℝ)
    {v : ℝ → Option ℝ} {out : Option ℝ}
    (hf : StepSource.Masked p.density (fun x => StepSource.compare strict (some x) b) v)
    (ht : StepSource.UpperTerms b v out) :
    massValue p.presentation = out := by
  rw [mass_bridge, DensityProgram.mass, Model.densityMassValue_eq]
  exact StepSource.upper_integral strict b hf ht

theorem presentation_mass_halfline (p : DensityProgram) (strict : Bool) (a m : Option ℝ)
    {v : ℝ → Option ℝ} {out : Option ℝ} (hm : m = some (Numeric.denote (s := .real) (-1 : ℚ)))
    (hf : StepSource.Masked p.density (fun x => StepSource.compare strict a (some x)) v)
    (ht : StepSource.HalfLineTerms a m v out) :
    massValue p.presentation = out := by
  rw [mass_bridge, DensityProgram.mass, Model.densityMassValue_eq]
  exact StepSource.halfline_integral strict a m hm hf ht

theorem presentation_mass_interval (p : DensityProgram) (swap sl su : Bool) (a b m : Option ℝ)
    {v : ℝ → Option ℝ} {out : Option ℝ} (hm : m = some (Numeric.denote (s := .real) (-1 : ℚ)))
    (hf : StepSource.Masked p.density (StepSource.intervalGuard swap sl su a b) v)
    (ht : StepSource.IntervalTerms a b m v out) :
    massValue p.presentation = Value.mask (StepSource.compare (sl || su) a b) out := by
  rw [mass_bridge, DensityProgram.mass, Model.densityMassValue_eq]
  exact StepSource.interval_integral swap sl su a b m hm hf ht

/-- A guard that does not mention the axis leaves the observation. The mask
is not strict, so this is an equation even where the inner observation is
missing: a false guard hides it on both sides. -/
theorem mass_guard (p : Option Bool) {w r : ℝ → Option ℝ}
    (h : ∀ x, w x = Value.mask p (r x)) :
    massValue (DensityProgram.weight w .lebesgue).presentation =
      Value.mask p (massValue (DensityProgram.weight r .lebesgue).presentation) := by
  rw [mass_bridge, mass_bridge, DensityProgram.mass, DensityProgram.mass,
    Model.densityMassValue_eq, Model.densityMassValue_eq]
  have hw : (DensityProgram.weight w .lebesgue).density = w := by
    funext x; simp only [density, Value.mul_one_left]
  have hr : (DensityProgram.weight r .lebesgue).density = r := by
    funext x; simp only [density, Value.mul_one_left]
  rw [hw, hr, Option.some_bind, Option.some_bind]
  rcases p with _ | _ | _
  · show partialIntegral MeasureTheory.volume w = none
    apply if_neg
    intro hd
    obtain ⟨v, hv⟩ := hd.1 0
    rw [h 0] at hv
    cases hv
  · rw [StepSource.zero_integral w (fun x => h x)]
    rfl
  · have he : w = r := funext h
    rw [he]
    rfl

/-- The first function is the second under a strict guard. -/
def Hoists (g : Option Bool) (w w' : ℝ → Option ℝ) : Prop :=
  ∀ x, w x = Binding.guardValue g (w' x)

theorem Hoists.here (g : Option Bool) (f : ℝ → Option ℝ) :
    Hoists g (fun x => Binding.guardValue g (f x)) f := fun _ => rfl

/-- A product is strict: it passes the guard of a factor on. -/
theorem Hoists.left {g : Option Bool} {u u' : ℝ → Option ℝ} (v : ℝ → Option ℝ)
    (h : Hoists g u u') :
    Hoists g (fun x => Value.mul (u x) (v x)) (fun x => Value.mul (u' x) (v x)) :=
  fun x => by
    show Value.mul (u x) (v x) = Binding.guardValue g (Value.mul (u' x) (v x))
    rw [h x]
    unfold Binding.guardValue
    split <;> rfl

theorem Hoists.right {g : Option Bool} {v v' : ℝ → Option ℝ} (u : ℝ → Option ℝ)
    (h : Hoists g v v') :
    Hoists g (fun x => Value.mul (u x) (v x)) (fun x => Value.mul (u x) (v' x)) :=
  fun x => by
    show Value.mul (u x) (v x) = Binding.guardValue g (Value.mul (u x) (v' x))
    rw [h x]
    unfold Binding.guardValue
    split
    · rfl
    · cases u x <;> rfl

/-- One weight of the first program is that of the second under a guard. -/
inductive Guarded (g : Option Bool) : DensityProgram → DensityProgram → Prop
  | here {w w' : ℝ → Option ℝ} (h : Hoists g w w') (p : DensityProgram) :
      Guarded g (.weight w p) (.weight w' p)
  | there (w : ℝ → Option ℝ) {p q : DensityProgram} (h : Guarded g p q) :
      Guarded g (.weight w p) (.weight w q)

theorem Guarded.density {g : Option Bool} {p q : DensityProgram} (h : Guarded g p q) (x : ℝ) :
    p.density x = Binding.guardValue g (q.density x) := by
  induction h with
  | here h p =>
    show Value.mul (p.density x) _ = Binding.guardValue g (Value.mul (p.density x) _)
    rw [h x]
    unfold Binding.guardValue
    split
    · rfl
    · cases p.density x <;> rfl
  | there w h ih =>
    show Value.mul _ (w x) = Binding.guardValue g (Value.mul _ (w x))
    rw [ih]
    unfold Binding.guardValue
    split <;> rfl

/-- A strict guard that does not mention the axis leaves the observation:
where it does not hold the density is undefined everywhere, and so is the
observation. Unlike a mask it needs nothing of the inner observation. -/
theorem mass_strict_guard {g : Option Bool} {p q : DensityProgram} (h : Guarded g p q) :
    massValue p.presentation = Binding.guardValue g (massValue q.presentation) := by
  rw [mass_bridge, mass_bridge, DensityProgram.mass, DensityProgram.mass,
    Model.densityMassValue_eq, Model.densityMassValue_eq, Option.some_bind, Option.some_bind]
  have hd : p.density = fun x => Binding.guardValue g (q.density x) := funext h.density
  rw [hd]
  by_cases hg : g = some true
  · subst hg
    rfl
  · have hn : ∀ v : Option ℝ, Binding.guardValue g v = none := fun v => by
      unfold Binding.guardValue
      rw [if_neg]
      simpa using hg
    rw [hn]
    apply if_neg
    intro hdef
    obtain ⟨v, hv⟩ := hdef.1 0
    have hz : Binding.guardValue g (q.density 0) = some v := hv
    rw [hn] at hz
    cases hz

end QSym.Distribution.DensityProgram
