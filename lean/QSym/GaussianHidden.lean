import QSym.GaussianLatent

/-! Eliminate Gaussian draws hidden from the result but shared by two
comparisons. At each step the returned point is fixed and its weight is a
bivariate normal probability. Integrate that weight in source order. -/
noncomputable section
namespace QSym.Distribution.Gaussian.Orthant
open MeasureTheory Partition Projected Comparison

variable {α : Type} {x : α} {d : Option (D α)} {k : ℝ → Option (D α)}
  {p : ℝ → Option ℝ}

theorem independentPoint (v u : ℝ) (hv : 0 < v) (hu : 0 < u) (m n : ℝ)
    (h : Comparison.Point d x (cdf m v 0 * (cdf n u 0 * 1))) :
    Comparison.Point d x (Joint.eval ⟨v,0,u,hv,hu⟩ m n) := by
  rw [base_eval]
  simpa only [mul_one] using h

theorem shiftJoint {j : Joint} {m n : ℝ} (r t : ℝ) (hr : m = r) (ht : n = t)
    (h : Comparison.Point d x (j.eval r t)) : Comparison.Point d x (j.eval m n) := hr.symm ▸ ht.symm ▸ h

theorem hidden (q s : ℝ) (hs : 0 < s) (m n a b : ℝ) (j : Joint)
    (hp : ∀ z, p z = some (pdf q s z))
    (h : ∀ z, Comparison.Point (k z) x (j.eval (m+a*(z-q)) (n+b*(z-q)))) :
    Comparison.Point (bindValue (weightValue (some p) lebesgueValue) (some k)) x
      ((j.add a b s hs).eval m n) := by
  obtain ⟨hi,he⟩ := j.integrate m n a b s hs
  rw [Convolution.weight_law hp, ← he]
  intro f
  rw [pairing]
  simp_rw [fun z => h z f]
  change partialIntegral volume
    (fun z => some (pdf q s z * (j.eval (m+a*(z-q)) (n+b*(z-q)) * f x))) = _
  have eq (z : ℝ) : pdf q s z = pdf 0 s (z-q) := by simp [pdf]
  simp_rw [eq, ← mul_assoc]
  rw [Convolution.partial_of_integrable ((hi.mul_const (f x)).comp_sub_right q),
    integral_sub_right_eq_self (fun z => pdf 0 s z * j.eval (m+a*z) (n+b*z) * f x) q,
    integral_mul_const]

#qsym_check_axioms independentPoint
#qsym_check_axioms shiftJoint
#qsym_check_axioms hidden
end QSym.Distribution.Gaussian.Orthant
