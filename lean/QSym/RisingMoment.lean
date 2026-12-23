import QSym.RisingSeries
import QSym.GeometricMomentsExact

/-! Evaluate an affine score against a rising factorial series. This is a
scalar equality, valid under binders and in partial higher-order programs.
In particular the score need not be a probability or a normalized weight. -/
noncomputable section
namespace QSym.Distribution.Rising

theorem affine_sum (r q a b : ℝ) (hr : 0 ≤ r) (hq : 0 ≤ q) (hc : q < 1)
    {row : ℕ → Option ℝ} {z : Option ℝ}
    (hrow : ∀ i, row i = some ((a + b*i) * coeff r i * q^i))
    (hz : z = some ((a + b*r*q/(1-q)) * (1-q)^(-r))) :
    Summation.value norm (some row) = z := by
  have h := ((total hr hq hc).mul_left a).add ((first hr hq hc).mul_left b)
  rw [hz]
  have hp := sub_pos.mpr hc
  have hp' := Real.rpow_pos_of_pos hp r
  rw [show (a + b*r*q/(1-q)) * (1-q)^(-r) =
      a*((1-q)^r)⁻¹ + b*(r*q*((1-q)^(r+1))⁻¹) by
    rw [Real.rpow_neg hp.le, Real.rpow_add hp, Real.rpow_one]
    field_simp
    ring]
  refine Summation.of_hasSum _ _ _ _ ?_ h.summable.norm h
  intro i
  rw [hrow]
  congr 1
  ring

#qsym_check_axioms affine_sum

theorem pascal (i k : ℕ) (r : ℝ) (h : r = k+1) :
    coeff r i = ((i+k).choose k : ℝ) := by
  rw [h, ← Nat.cast_add_one]
  exact rising_choose k i

open GeometricMoments (SampledPolynomial NatTest ExactTest ExactScalar)

/-- A row of summands: a polynomial of the index, times the rising coefficient
of the shape `r` and times the power of the rate `q`, or without them. -/
def Row (r q : ℚ) (f : ℕ → Option ℝ) (p : SampledPolynomial) (rising power : Bool) : Prop :=
  ∀ i, f i = some (p.poly.eval (i : ℝ) * (if rising then coeff r i else 1) * (if power then (q : ℝ)^i else 1))

namespace Row
variable {r q : ℚ}

theorem real {f : ℕ → Option ℝ} {p : SampledPolynomial} (h : NatTest f p) : Row r q f p false false := by
  intro i; simp [h i]

theorem exact (s : ExactScalar) {f : ℕ → Option s.carrier} {p : SampledPolynomial} (h : ExactTest s f p) :
    Row r q (fun n => s.embed (f n)) p false false := real h

theorem mul {f g : ℕ → Option ℝ} {p p' : SampledPolynomial} {a b a' b' : Bool} (hf : Row r q f p a b)
    (hg : Row r q g p' a' b') (h : (!(a && a') && !(b && b')) = true) :
    Row r q (fun n => Value.mul (f n) (g n)) (p.mul p') (a || a') (b || b') := by
  intro i
  simp only [hf i, hg i, Value.mul, SampledPolynomial.mul, Polynomial.eval_mul]
  refine congrArg some ?_
  cases a <;> cases a' <;> cases b <;> cases b' <;> simp at h ⊢ <;> ring

theorem mulExact (s : ExactScalar) {f g : ℕ → Option s.carrier} {p p' : SampledPolynomial} {a b a' b' : Bool}
    (hf : Row r q (fun n => s.embed (f n)) p a b) (hg : Row r q (fun n => s.embed (g n)) p' a' b')
    (h : (!(a && a') && !(b && b')) = true) :
    Row r q (fun n => s.embed (s.mul (f n) (g n))) (p.mul p') (a || a') (b || b') := by
  intro i
  show s.embed (s.mul (f i) (g i)) = _
  rw [s.embed_mul]
  exact mul hf hg h i

theorem powerR {v : Option ℝ} (h : v = some (q : ℝ)) :
    Row r q (fun n => Functions.powRN.apply v (some n)) (.constant 1) false true := by
  intro i; simp [h, GeometricMoments.Newton.powerR, SampledPolynomial.constant]

theorem powerQ {v : Option ℚ} (h : v = some q) :
    Row r q (fun n => ExactScalar.rational.embed (Functions.powQN.apply v (some n))) (.constant 1) false true := by
  intro i
  show Functions.castQR.apply (Functions.powQN.apply v (some i)) = _
  rw [h, GeometricMoments.Newton.powerQR]
  simp [SampledPolynomial.constant, Functions.castQR, Function1.apply]

/-- A sum of a constant and the index, or a multiple of it. -/
def affine (a b : ℚ) : SampledPolynomial :=
  (SampledPolynomial.constant a).add ((SampledPolynomial.constant b).mul .index)

theorem affine_eval {p : SampledPolynomial} {a b : ℚ} (h : GeometricMoments.Newton.sameSamples p (affine a b) = true)
    (x : ℝ) : p.poly.eval x = a + b * x := by
  rw [GeometricMoments.Newton.samples_equal h]
  simp [affine, SampledPolynomial.add, SampledPolynomial.mul, SampledPolynomial.constant, SampledPolynomial.index]

/-- A natural whose polynomial is `n+k` is `n+k`. -/
private theorem shifted {top : ℕ → Option ℕ} {p : SampledPolynomial} (h : ExactTest .natural top p) {k : ℕ}
    (hp : GeometricMoments.Newton.sameSamples p (affine k 1) = true) (n : ℕ) : top n = some (n+k) := by
  have hn := h n
  rw [affine_eval hp] at hn
  cases ht : top n with
  | none => simp [ht, ExactScalar.embed, Functions.castQR, Functions.castZQ, Functions.castNZ, Function1.apply] at hn
  | some t =>
    simp [ht, ExactScalar.embed, Functions.castQR, Functions.castZQ, Functions.castNZ, Function1.apply] at hn
    refine congrArg some ?_
    have : (t : ℝ) = ((n + k : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this

private theorem choose_value {v : Option ℕ} {n k : ℕ} (hv : v = some ((n+k).choose k)) (hr : r = k + 1) :
    ExactScalar.natural.embed v = some (((SampledPolynomial.constant 1).poly.eval (n : ℝ)) * coeff r n) := by
  have hc : coeff r n = ((n+k).choose k : ℝ) := pascal n k r (by rw [hr]; push_cast; rfl)
  simp [hv, hc, ExactScalar.embed, Functions.castQR, Functions.castZQ, Functions.castNZ, Function1.apply,
    SampledPolynomial.constant]

/-- The coefficient `n+k` over `n`, and over `k`. -/
theorem choose_index (k : ℕ) {top : ℕ → Option ℕ} {p : SampledPolynomial} (h : ExactTest .natural top p)
    (hp : GeometricMoments.Newton.sameSamples p (affine k 1) = true) (hr : decide (r = k + 1) = true) :
    Row r q (fun n => ExactScalar.natural.embed (Binding.chooseValue (top n) (some n))) (.constant 1) true false := by
  intro n
  have hv : Binding.chooseValue (top n) (some n) = some ((n+k).choose k) := by
    rw [shifted h hp n]
    exact congrArg some (Nat.choose_symm_add (a := n) (b := k))
  simpa using choose_value hv (of_decide_eq_true hr)

theorem choose_fixed (k : ℕ) {top : ℕ → Option ℕ} {p : SampledPolynomial} (h : ExactTest .natural top p)
    (hp : GeometricMoments.Newton.sameSamples p (affine k 1) = true) (hr : decide (r = k + 1) = true) {v : Option ℕ}
    (hk : v = some k) :
    Row r q (fun n => ExactScalar.natural.embed (Binding.chooseValue (top n) v)) (.constant 1) true false := by
  intro n
  have hv : Binding.chooseValue (top n) v = some ((n+k).choose k) := by rw [shifted h hp n, hk]; rfl
  simpa using choose_value hv (of_decide_eq_true hr)

/-- The product of the quotients `(j+r)/(j+1)` below the index, as the recursion
that has the literal `one` as the empty product. -/
theorem product {top bottom : ℕ → Option ℝ} {p s : SampledPolynomial} (ht : NatTest top p) (hb : NatTest bottom s)
    (h : (GeometricMoments.Newton.sameSamples p (affine r 1) && GeometricMoments.Newton.sameSamples s (affine 1 1)) = true)
    {one : Option ℝ} (h1 : one = some 1) :
    Row r q (fun n => (Recursion.fixedValue (some fun f => some fun k =>
      Binding.conditionalValue (Functions.nonzeroN.apply (some k))
        (Value.mul ((Functions.subN.apply (some k) (some 1)).bind f)
          ((Functions.subN.apply (some k) (some 1)).bind fun j => Value.mul (top j) (Value.inv (bottom j)))) one)).bind
      fun f => f n) (.constant 1) true false := by
  subst h1
  simp only [Bool.and_eq_true] at h
  have hg (j : ℕ) : Value.mul (top j) (Value.inv (bottom j)) = some (((r : ℝ) + j) / (j + 1 : ℝ)) := by
    have hj : ((1 : ℚ) : ℝ) + ((1 : ℚ) : ℝ) * (j : ℝ) ≠ 0 := by push_cast; positivity
    rw [ht j, hb j, affine_eval h.1, affine_eval h.2, AffineRecurrence.inv_some _ hj]
    refine congrArg some ?_
    push_cast
    rw [div_eq_mul_inv, one_mul, add_comm (1 : ℝ)]
  intro n
  exact (congrArg (fun v : Option (ℕ → Option ℝ) => v.bind fun f => f n) (Rising.product (r : ℝ) hg)).trans
    (by simp [SampledPolynomial.constant])

theorem product_swap {top bottom : ℕ → Option ℝ} {p s : SampledPolynomial} (ht : NatTest top p) (hb : NatTest bottom s)
    (h : (GeometricMoments.Newton.sameSamples p (affine r 1) && GeometricMoments.Newton.sameSamples s (affine 1 1)) = true)
    {one : Option ℝ} (h1 : one = some 1) :
    Row r q (fun n => (Recursion.fixedValue (some fun f => some fun k =>
      Binding.conditionalValue (Functions.nonzeroN.apply (some k))
        (Value.mul ((Functions.subN.apply (some k) (some 1)).bind f)
          ((Functions.subN.apply (some k) (some 1)).bind fun j => Value.mul (Value.inv (bottom j)) (top j))) one)).bind
      fun f => f n) (.constant 1) true false := by
  have e : (fun j => Value.mul (Value.inv (bottom j)) (top j)) = fun j => Value.mul (top j) (Value.inv (bottom j)) :=
    funext fun j => by cases Value.inv (bottom j) <;> cases top j <;> simp [Value.mul, mul_comm]
  rw [e]
  exact product ht hb h h1
end Row

/-- The sum of such a row whose polynomial is the affine score `a+b·n`, as the
literals `c`, `z` and `s` of the result. -/
theorem moment (r q a b : ℚ) {row : ℕ → Option ℝ} {p : SampledPolynomial} (h : Row r q row p true true)
    (hp : GeometricMoments.Newton.sameSamples p (Row.affine a b) = true) {c z s : ℚ}
    (check : (decide (0 ≤ r) && decide (0 ≤ q) && decide (q < 1) && decide (z = 1 - q) && decide (s = -r) &&
      decide (c = a + b*r*q/(1-q))) = true)
    {C Z S : Option ℝ} (hc : C = some (c : ℝ)) (hz : Z = some (z : ℝ)) (hs : S = some (s : ℝ)) :
    Summation.value norm (some row) = Value.mul C (Functions.powerR.apply Z S) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at check
  obtain ⟨⟨⟨⟨⟨hr, hq⟩, h1⟩, ez⟩, es⟩, ec⟩ := check
  have hq1 : (q : ℝ) < 1 := by exact_mod_cast h1
  have hz0 : (0 : ℝ) < 1 - q := sub_pos.mpr hq1
  refine affine_sum r q a b (by exact_mod_cast hr) (by exact_mod_cast hq) hq1 (fun i => ?_) ?_
  · rw [h i, Row.affine_eval hp]; simp
  · subst hc hz hs ez es ec
    push_cast
    simp [Function2.apply, Functions.powerR, Value.mul, hz0]

#qsym_check_axioms moment

end QSym.Distribution.Rising
