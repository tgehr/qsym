import QSym.GammaVariance
import QSym.KnownValue
import QSym.RawObservation

/-! Read a scale weight as a product of constants, powers of √t and
exponentials. The product tree need not have any particular bracketing.
All real roots and powers are checked only inside the support mask. -/
noncomputable section
namespace QSym.Distribution.Gaussian.GammaVariance
open Real

def Factor (t a : ℝ) (x : Option ℝ) (c : ℝ) (j k : ℕ) : Prop :=
  x = some (c * (√t)^j * (exp (-a*t))^k)

namespace Factor

variable {t a : ℝ} {x y : Option ℝ}

theorem const (t a : ℝ) {c : ℝ} (h : x = some c) : Factor t a x c 0 0 := by
  simpa [Factor] using h

theorem times {c d : ℝ} {i j k l : ℕ} (h : Factor t a x c i j) (g : Factor t a y d k l) :
    Factor t a (Value.mul x y) (c*d) (i+k) (j+l) := by
  unfold Factor at *
  rw [Known.mul h g, pow_add, pow_add]
  congr 1
  ring

theorem bell (t a : ℝ) (h : x = some (-a*t)) :
    Factor t a (Functions.expR.apply x) 1 0 1 := by
  unfold Factor
  rw [Known.apply Functions.expR h True.intro]
  simp [Functions.expR]

theorem root (a : ℝ) (ht : 0 ≤ t) :
    Factor t a (Functions.sqrtR.apply (some t)) 1 1 0 := by
  unfold Factor
  rw [Known.apply Functions.sqrtR rfl ht]
  simp [Functions.sqrtR]

theorem variableAt (a : ℝ) (ht : 0 ≤ t) : Factor t a (some t) 1 2 0 := by
  simp [Factor, sq_sqrt ht]

theorem power (a : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    Factor t a ((some t).map fun x => x^n) 1 (2*n) 0 := by
  simp [Factor, pow_mul, sq_sqrt ht]

theorem halfPower (a : ℝ) (ht : 0 ≤ t) (n : ℕ) (h : x = some ((n:ℝ)/2)) :
    Factor t a (Functions.powerR.apply (some t) x) 1 n 0 := by
  have hp : Functions.powerR.domain t ((n:ℝ)/2) :=
    ht.eq_or_lt.elim (fun e => .inr (.inl ⟨e.symm, by positivity⟩)) .inl
  unfold Factor
  rw [Known.apply₂ Functions.powerR rfl h hp]
  simp only [Functions.powerR, one_mul, pow_zero, mul_one, sqrt_eq_rpow,
    ← rpow_mul_natCast ht, one_div, div_eq_mul_inv, mul_comm (2:ℝ)⁻¹]
  rfl

theorem masked (t a c : ℝ) (n : ℕ) {p : Option Bool}
    (hp : p = some (decide (0 ≤ t))) (hx : 0 ≤ t → Factor t a x c (2*n+1) 1) :
    Value.mask p x = some (if 0 ≤ t then prior a c n t else 0) := by
  by_cases ht : 0 ≤ t
  · have h := hx ht
    unfold Factor at h
    rw [hp, h]
    simp [ht, Value.mask, prior, pow_succ, pow_mul, sq_sqrt ht, mul_assoc]
  · simp [hp, ht, Value.mask]

end Factor

theorem reported {d : Option (D (D ℝ))} (c m : ℝ) (n : ℕ) {a v : ℝ}
    (ha : 0 < a) (hv : 0 < v) {s : Set ℝ} (hs : MeasurableSet s)
    (h : NullRows.Agree NullRows.markers d (model a c v m n s)) :
    MarkedBoundedEq d (withFailure (Convolution.law (s.indicator (marginal a c v m n))) 0) :=
  fun f hf hb => (h.total f).trans (law c m n ha hv hs f hf hb)

/-- A bounded observation can identify the law, but the first moment
requires its own integrability and column proofs. -/
theorem integral {d : Option (D (D ℝ))} (c m : ℝ) (n : ℕ) {a v : ℝ}
    (ha : 0 < a) (hv : 0 < v) {s : Set ℝ} (hs : MeasurableSet s)
    (h : NullRows.Agree NullRows.markers d (model a c v m n s))
    {z : ℝ} (hz : MeasureTheory.Integrable (fun x => s.indicator (marginal a c v m n) x * x) ∧
      (∫ x, s.indicator (marginal a c v m n) x * x) = z) :
    RawIntegral (bindValue d (some some)) (fun x => x) z := by
  apply NullRows.moment h.successes
  rw [RawIntegral, MixtureObservation.bind_test]
  exact (moment c m n ha hv hs hz.1).trans (congrArg some hz.2)

#qsym_check_axioms integral
#qsym_check_axioms Factor.masked
#qsym_check_axioms reported
end QSym.Distribution.Gaussian.GammaVariance
