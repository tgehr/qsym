import QSym.DrawImage
import QSym.DistributionGaussianSymbolic
import QSym.GaussianConvolution
import QSym.UniformLaw

/-! Integrate one polynomial score at a time. Its coefficients may
depend on previously bound coordinates. Each power of the current
coordinate uses one raw moment of the original density. -/
noncomputable section
namespace QSym.Distribution.RowImage
open MeasureTheory Set

/-- A density integrates a score absolutely with the stated value. -/
def Integrates (p f : ℝ → ℝ) (r : ℝ) :=
  Integrable (fun x => p x * f x) ∧ (∫ x, p x * f x) = r

theorem empty (p : ℝ → ℝ) : Integrates p (fun _ => 0) 0 := by
  simp [Integrates]

theorem addPower {p : ℝ → ℝ} (n : ℕ) (a u : ℝ) {f : ℝ → ℝ} {b : ℝ}
    (hu : Integrates p (fun x => x^n) u) (hf : Integrates p f b) :
    Integrates p (fun x => a*x^n + f x) (a*u + b) := by
  have split (x : ℝ) : p x * (a*x^n + f x) = a*(p x*x^n) + p x*f x := by ring
  unfold Integrates
  simp_rw [split]
  exact ⟨(hu.1.const_mul _).add hf.1, by
    rw [integral_add (hu.1.const_mul _) hf.1, integral_const_mul, hu.2, hf.2]⟩

theorem polynomial {α : Type} {p g : ℝ → ℝ} {v : ℝ}
    {k : ℝ → Option (D α)} {f : α → ℝ}
    (hg : Integrates p g v) (h : ∀ x, RawIntegral (k x) f (g x)) :
    RawIntegral (bindValue (Convolution.law p) (some k)) f v := by
  refine SampleTrace.step ?_
  change SampleTrace.run (Convolution.law p)
    (fun x => SampleTrace.run (k x) (fun t => some (f t))) = _
  unfold RawIntegral at h
  unfold SampleTrace.run
  rw [funext h]
  change partialIntegral volume (fun x => some (p x * g x)) = _
  rw [Convolution.partial_of_integrable hg.1, hg.2]

theorem uniformPower {a b : ℝ} (hab : a < b) (n : ℕ) {u : ℝ}
    (he : (b^(n+1)-a^(n+1))/((n+1 : ℕ) : ℝ)/(b-a) = u) :
    Integrates (Uniform.pdf a b) (fun x => x^n) u := by
  refine ⟨?_, ?_⟩
  · let g := fun x : ℝ => x^n
    change Integrable (fun x => (Icc a b).indicator (fun _ => (b-a)⁻¹) x * g x)
    simp_rw [← indicator_mul_left]
    exact (integrable_indicator_iff measurableSet_Icc).mpr
      ((continuous_const.mul (continuous_id.pow n)).integrableOn_Icc)
  · rw [Uniform.pairing hab.le, integral_pow, ← he, Nat.cast_succ, div_eq_mul_inv _ (b-a), mul_comm]

/-- Keep two consecutive moments so deriving the next one only needs
a single occurrence of the previous certificate. -/
def Consecutive (m v : ℝ) (n : ℕ) (x y : ℝ) :=
  0 < v ∧ (∫ z, Gaussian.pdf m v z * z^n) = x ∧
    (∫ z, Gaussian.pdf m v z * z^(n+1)) = y

private theorem expanded (m v : ℝ) (n : ℕ) (x : ℝ) :
    Gaussian.pdf m v x * x^n = (Real.sqrt (2 * Real.pi * v))⁻¹ *
      (x^n * Real.exp (-(2*v)⁻¹*m^2 + (2*m*(2*v)⁻¹)*x + (-(2*v)⁻¹)*x^2)) := by
  unfold Gaussian.pdf
  rw [show -(2*v)⁻¹ * (x-m)^2 =
      -(2*v)⁻¹*m^2 + (2*m*(2*v)⁻¹)*x + (-(2*v)⁻¹)*x^2 by ring]
  ring

private theorem recurrence (m : ℝ) {v : ℝ} (hv : 0 < v) (n : ℕ) :
    (∫ x, Gaussian.pdf m v x * x^(n+1)) =
      m * (∫ x, Gaussian.pdf m v x * x^n) +
      n * v * (∫ x, Gaussian.pdf m v x * x^(n-1)) := by
  have h := StepSource.pow_gaussian_recurrence (-(2*v)⁻¹*m^2) (2*m*(2*v)⁻¹)
    (show -(2*v)⁻¹ < 0 by simp [hv]) n
  simp_rw [expanded, integral_const_mul]
  have step (a b c r : ℝ) (e : (n:ℝ)*a + (2*m*(2*v)⁻¹)*b + 2*(-(2*v)⁻¹)*c = 0) :
      r*c = m*(r*b) + (n:ℝ)*v*(r*a) := by
    field_simp at e
    linear_combination -(r/2) * e
  exact step _ _ _ _ h

theorem normalStart (m : ℝ) {v : ℝ} (hv : 0 < v) : Consecutive m v 0 1 m := by
  refine ⟨hv, by simp [Gaussian.integral m hv], ?_⟩
  rw [recurrence m hv]
  simp [Gaussian.integral m hv]

theorem normalStep {m v x y : ℝ} {n : ℕ} (z : ℝ)
    (h : Consecutive m v n x y) (he : m*y + ((n+1 : ℕ) : ℝ)*v*x = z) :
    Consecutive m v (n+1) y z := by
  refine ⟨h.1, h.2.2, ?_⟩
  rw [recurrence m h.1, Nat.add_sub_cancel, h.2.1, h.2.2, he]

theorem normalPower {m v x y : ℝ} {n : ℕ} (h : Consecutive m v n x y) :
    Integrates (Gaussian.pdf m v) (fun z => z^(n+1)) y := by
  refine ⟨?_,h.2.2⟩
  simp_rw [expanded]
  have hv := h.1
  exact (StepSource.pow_gaussian_integrable _ _ (show -(2*v)⁻¹ < 0 by simp [hv]) _).const_mul _

theorem powerZero {p : ℝ → ℝ} (h : massValue (Convolution.law p) = some 1) :
    Integrates p (fun x => x^0) 1 := by
  change partialIntegral volume (fun x => some (p x * 1)) = some 1 at h
  simp only [pow_zero]
  have hi : Integrable (fun x => p x * 1) := ((partialIntegral_defined_iff _ _).mp ⟨_,h⟩).2
  rw [Convolution.partial_of_integrable hi] at h
  exact ⟨hi,Option.some.inj h⟩

#qsym_check_axioms polynomial
#qsym_check_axioms addPower
#qsym_check_axioms powerZero
#qsym_check_axioms uniformPower
#qsym_check_axioms normalStart
#qsym_check_axioms normalStep
#qsym_check_axioms normalPower
end QSym.Distribution.RowImage
