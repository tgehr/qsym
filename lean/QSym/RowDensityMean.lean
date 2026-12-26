import QSym.RowDensityEvidence
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! Coordinate tests of independent real densities. The polynomially
weighted exponential is an Erlang density up to scale. Symmetry then
handles the two tails of a shifted Laplace law. -/
noncomputable section
namespace QSym.Distribution.IndependentProduct.StagedRow
open MeasureTheory Set

/-- A scalar first moment transfers through all other independent draws.
Only indices that actually occur need a unit-mass proof. -/
theorem densityCoordinate (n : ℕ) (p : ℕ → ℝ → ℝ)
    (unit : ∀ j < n, massValue (some (realFactor (p j))) = some 1)
    (i : Fin n) {v : ℝ} (m : RawIntegral (some (realFactor (p i))) (fun x => x) v) :
    RawIntegral (independent n (fun j => realFactor (p j)) realRow) (realAt i) v := by
  refine independent_coordinate n _ realRow i (realAt i) (fun x => x) _ unit ?_ m
  intro xs x _ hx
  change (xs[i.val]?).getD 0 = x
  rw [hx]
  rfl

private theorem unitDensity {p : ℝ → ℝ} (h : massValue (some (realFactor p)) = some 1) :
    Integrable p ∧ (∫ x, p x) = 1 := by
  change partialIntegral volume (fun x => some (p x * 1)) = some 1 at h
  simp only [mul_one] at h
  simp only [partialIntegral, Option.getD_some] at h
  split at h
  · rename_i test
    exact ⟨test.2, Option.some.inj h⟩
  · cases h

private theorem exponentialIntegral {a : ℝ} (ha : 0 < a) :
    Integrable (fun x => exponential a x * x) ∧ (∫ x, exponential a x * x) = a⁻¹ := by
  have g : (∫ x : ℝ in Ioi 0, Real.exp (-x) * x) = 1 := by
    simpa using
      (Real.Gamma_eq_integral (show 0 < ((1 : ℕ) : ℝ) + 1 by positivity)).symm.trans
        (Real.Gamma_nat_eq_factorial 1)
  have eq : (fun x => exponential a x * x) =
      (Ici 0).indicator (fun x => Real.exp (-(a*x)) * (a*x)) := by
    funext x
    by_cases hx : 0 ≤ x
    · simp [exponential, indicator, hx, neg_mul]
      ring
    · simp [exponential, indicator, hx]
  have v : (∫ x, exponential a x * x) = a⁻¹ := by
    rw [eq, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
      integral_comp_mul_left_Ioi (fun x => Real.exp (-x) * x) 0 ha, mul_zero, g, smul_eq_mul, mul_one]
  refine ⟨?_,v⟩
  by_contra hi
  exact (inv_ne_zero ha.ne') (v.symm.trans (integral_undef hi))

private theorem laplaceIntegral (m : ℝ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun x => laplace m a x * x) ∧ (∫ x, laplace m a x * x) = m := by
  obtain ⟨hi, hm⟩ := unitDensity (laplace_mass m ha)
  obtain ⟨he, -⟩ := exponentialIntegral ha
  let tail := fun t => exponential a t * t
  let centered := fun t => laplace 0 a t * t
  have hc : Integrable centered := by
    have eq : centered = fun t => (1/2 : ℝ) * (tail t - tail (-t)) := by
      funext t
      rcases lt_trichotomy 0 t with h|h|h
      · simp [centered, tail, laplace, exponential, not_le.mpr h, h.le, abs_of_pos h]
        ring
      · subst t; simp [centered, tail]
      · simp [centered, tail, laplace, exponential, not_le.mpr h, h.le, abs_of_neg h]
        ring
    rw [eq]
    exact (he.sub he.comp_neg).const_mul _
  have zero : (∫ t, centered t) = 0 := by
    apply eq_zero_of_neg_eq
    simpa only [centered, laplace, sub_zero, abs_neg, mul_neg, integral_neg] using
      integral_neg_eq_self centered volume
  have h : (fun x => laplace m a x * x) = fun x => centered (x-m) + laplace m a x * m := by
    funext x
    simp only [centered, laplace, sub_zero]
    ring
  have h1 := hc.comp_sub_right m
  have h2 := hi.mul_const m
  rw [h, integral_add h1 h2, integral_sub_right_eq_self centered m, zero, integral_mul_const, hm]
  exact ⟨h1.add h2, by ring⟩

theorem gaussianCoordinate (n : ℕ) (m v : ℚ) (hv : decide (0 < v) = true) (i : Fin n) :
    RawIntegral (independent n (fun _ => realFactor (Gaussian.pdf m v)) realRow) (realAt i) m :=
  densityCoordinate n (fun _ => Gaussian.pdf m v) (fun _ _ => Gaussian.mass_one _ (Rat.cast_pos.2 (of_decide_eq_true hv)))
    i (Gaussian.first_moment _ (Rat.cast_pos.2 (of_decide_eq_true hv)))

theorem laplaceCoordinate (n : ℕ) (m a : ℚ) (ha : decide (0 < a) = true) (i : Fin n) :
    RawIntegral (independent n (fun _ => realFactor (laplace m a)) realRow) (realAt i) m := by
  have hp : 0 < (a : ℝ) := Rat.cast_pos.2 (of_decide_eq_true ha)
  refine densityCoordinate n (fun _ => laplace m a) (fun _ _ => laplace_mass _ hp) i ?_
  change partialIntegral volume (fun x => some (laplace m a x * x)) = some (m : ℝ)
  obtain ⟨hi, h⟩ := laplaceIntegral m hp
  rw [Convolution.partial_of_integrable hi, h]

theorem exponentialCoordinate (n : ℕ) (a : ℚ) (ha : decide (0 < a) = true) (i : Fin n) :
    RawIntegral (independent n (fun _ => realFactor (exponential a)) realRow) (realAt i) ((a⁻¹ : ℚ) : ℝ) := by
  have hp : 0 < (a : ℝ) := Rat.cast_pos.2 (of_decide_eq_true ha)
  refine densityCoordinate n (fun _ => exponential a) (fun _ _ => exponential_mass hp) i ?_
  change partialIntegral volume (fun x => some (exponential a x * x)) = some ((a⁻¹ : ℚ) : ℝ)
  obtain ⟨hi, h⟩ := exponentialIntegral hp
  rw [Convolution.partial_of_integrable hi, h, Rat.cast_inv]

#qsym_check_axioms densityCoordinate
#qsym_check_axioms gaussianCoordinate
#qsym_check_axioms laplaceCoordinate
#qsym_check_axioms exponentialCoordinate
end QSym.Distribution.IndependentProduct.StagedRow
