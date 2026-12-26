import QSym.RisingMoment

/-! Rising factorials computed with exact rational arithmetic. Push the
embedding only across the individual quotient, preserving its domain. -/
noncomputable section
namespace QSym.Distribution.Rising.Row
open GeometricMoments (SampledPolynomial ExactTest)
open Functions

private theorem castInverse (y : Option ℚ) :
    castQR.apply (invQ.apply y) = Value.inv (castQR.apply y) := by
  cases y with
  | none => rfl
  | some y =>
    by_cases hy : y = 0 <;> simp [invQ, castQR, Function1.apply, Value.inv, hy]

private theorem castTimes (x y : Option ℚ) :
    castQR.apply (mulQ.apply x y) = Value.mul (castQR.apply x) (castQR.apply y) :=
  GeometricMoments.ExactScalar.embed_mul .rational x y

variable {r q : ℚ} {top bottom : ℕ → Option ℚ} {p s : SampledPolynomial}
variable (ht : ExactTest .rational top p) (hb : ExactTest .rational bottom s)
variable (h : (GeometricMoments.Newton.sameSamples p (affine r 1) &&
  GeometricMoments.Newton.sameSamples s (affine 1 1)) = true)
variable {one : Option ℝ} (h1 : one = some 1)

include ht hb h h1 in
theorem productQ :
    Row r q (fun n => (Recursion.fixedValue (some fun f => some fun k =>
      Binding.conditionalValue (nonzeroN.apply (some k))
        (Value.mul ((subN.apply (some k) (some 1)).bind f)
          ((subN.apply (some k) (some 1)).bind fun j =>
            castQR.apply (mulQ.apply (top j) (invQ.apply (bottom j))))) one)).bind
      fun f => f n) (.constant 1) true false := by
  simp only [castTimes, castInverse]
  exact product ht hb h h1

include ht hb h h1 in
theorem productQ_swap :
    Row r q (fun n => (Recursion.fixedValue (some fun f => some fun k =>
      Binding.conditionalValue (nonzeroN.apply (some k))
        (Value.mul ((subN.apply (some k) (some 1)).bind f)
          ((subN.apply (some k) (some 1)).bind fun j =>
            castQR.apply (mulQ.apply (invQ.apply (bottom j)) (top j)))) one)).bind
      fun f => f n) (.constant 1) true false := by
  simp only [castTimes, castInverse]
  exact product_swap ht hb h h1

#qsym_check_axioms productQ
#qsym_check_axioms productQ_swap
end QSym.Distribution.Rising.Row
