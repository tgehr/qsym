import QSym.StagedRow
import QSym.DensityProduct
import QSym.OpenValue

/-!
A unit mass density for every position in a row. The input is the exact
partial weight of the draw. Polynomial certificates compare the exponent,
affine shift and amplitude independently of the order of arithmetic.
-/
noncomputable section
namespace QSym.Distribution.IndependentProduct.StagedRow
open RealTerm (Term)

theorem densityFactors (n : ℕ) {f : ℕ → ℝ → Option ℝ} {p : ℕ → ℝ → ℝ}
    (he : ∀ i < n, ∀ t, f i t = some (p i t))
    (hu : ∀ i < n, massValue (some (realFactor (p i))) = some 1) :
    Factors n (fun i => weightValue (some (f i)) lebesgueValue) (fun i => realFactor (p i)) :=
  ⟨fun i hi => Convolution.weight_law (he i hi), hu⟩

variable {f : ℝ → Option ℝ}

theorem gaussianFactors (n : ℕ) (m v c : ℚ) (root phase scale : Term)
    (ok : (decide (0 < v) && decide (0 < c) &&
      root.same (.mul (.rat (2*v*c^2)) (.atom 0)) &&
      phase.same (.mul (.rat (-(2*v)⁻¹)) (.pow (.sub (.atom 0) (.rat m)) 2)) &&
      scale.same (.mul (.mul (.rat c) (.inv (.atom 0))) (.atom 1))) = true)
    (hw : ∀ t, f t = some (scale.denote [Real.sqrt (root.denote [Real.pi]), Real.exp (phase.denote [t])])) :
    Factors n (fun _ => weightValue (some f) lebesgueValue) (fun _ => realFactor (Gaussian.pdf m v)) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨hv, hc⟩, hr⟩, hp⟩, hs⟩ := ok
  have pos : 0 < (c : ℝ) := Rat.cast_pos.2 hc
  refine densityFactors (p := fun _ => Gaussian.pdf m v) (f := fun _ => f) n ?_
    (fun _ _ => Gaussian.mass_one _ (Rat.cast_pos.2 hv))
  intro i hi t
  dsimp only
  rw [hw, RealTerm.equal _ _ _ hs, RealTerm.equal _ _ _ hr, RealTerm.equal _ _ _ hp]
  simp only [Gaussian.pdf, Term.denote, RealTerm.atomAt, Rat.cast_mul, Rat.cast_pow, Rat.cast_inv,
    Rat.cast_neg, Rat.cast_ofNat]
  have eq : (2 : ℝ) * v * (c : ℝ)^2 * Real.pi = (c : ℝ)^2 * (2 * Real.pi * v) := by ring
  rw [eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq pos.le, mul_inv, ← mul_assoc,
    mul_inv_cancel₀ pos.ne', one_mul]

theorem laplaceFactors (n : ℕ) (m a : ℚ) (center phase scale : Term)
    (ok : (decide (0 < a) && center.same (.sub (.atom 0) (.rat m)) &&
      phase.same (.mul (.rat (-a)) (.atom 0)) && scale.same (.mul (.rat (a/2)) (.atom 0))) = true)
    (hw : ∀ t, f t = some (scale.denote [Real.exp (phase.denote [|center.denote [t]|])])) :
    Factors n (fun _ => weightValue (some f) lebesgueValue) (fun _ => realFactor (laplace m a)) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨ha, hc⟩, hp⟩, hs⟩ := ok
  refine densityFactors (p := fun _ => laplace m a) (f := fun _ => f) n ?_
    (fun _ _ => laplace_mass _ (Rat.cast_pos.2 ha))
  intro i hi t
  dsimp only
  rw [hw, RealTerm.equal _ _ _ hs, RealTerm.equal _ _ _ hp, RealTerm.equal _ _ _ hc]
  simp only [laplace, Term.denote, RealTerm.atomAt, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat]

theorem exponentialFactors (n : ℕ) (a : ℚ) (lo phase scale : Term)
    (ok : (decide (0 < a) && lo.same .zero &&
      phase.same (.mul (.rat (-a)) (.atom 0)) && scale.same (.mul (.rat a) (.atom 0))) = true)
    (hw : ∀ t, f t = some (if decide (lo.denote [t] ≤ t) = true then
      scale.denote [Real.exp (phase.denote [t])] else 0)) :
    Factors n (fun _ => weightValue (some f) lebesgueValue) (fun _ => realFactor (exponential a)) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨ha, hl⟩, hp⟩, hs⟩ := ok
  refine densityFactors (p := fun _ => exponential a) (f := fun _ => f) n ?_
    (fun _ _ => exponential_mass (Rat.cast_pos.2 ha))
  intro i hi t
  dsimp only
  rw [hw]
  simp only [RealTerm.equal _ _ _ hs, RealTerm.equal _ _ _ hp, RealTerm.equal _ _ _ hl, exponential,
    Term.denote, RealTerm.atomAt, Rat.cast_neg, decide_eq_true_eq]

#qsym_check_axioms gaussianFactors
#qsym_check_axioms laplaceFactors
#qsym_check_axioms exponentialFactors
end QSym.Distribution.IndependentProduct.StagedRow
