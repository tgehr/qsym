import QSym.GaussianChi
import QSym.GaussianConvolution

/-! Quotient pushforwards. The denominator ranges over the positive
half-line. The scaling by its reciprocal is performed before exchanging
the two integrations. -/
noncomputable section
namespace QSym.Distribution.Gaussian.Ratio
open MeasureTheory

def mixture (v c r : ℝ) :=
  ∫ q, chi v q * (q / |c| * pdf 0 v (q/c*r))

/-- Conditional density change on a positive denominator row. -/
theorem scaled {c q : ℝ} (hc : c ≠ 0) (hq : 0 < q) (g f : ℝ → ℝ) :
    (∫ x, g x * f (c*x/q)) = ∫ r, q / |c| * g (q/c*r) * f r := by
  let h (x : ℝ) := g x * f (c*x/q)
  have cancel (r : ℝ) : c*(q/c*r)/q = r := by field_simp
  have he (r : ℝ) : q / |c| * g (q/c*r) * f r = q / |c| * h (q/c*r) := by
    unfold h
    rw [mul_assoc, cancel]
  simp_rw [he]
  rw [integral_const_mul, Measure.integral_comp_mul_left h, smul_eq_mul, abs_inv, abs_div,
    abs_of_pos hq, ← mul_assoc, mul_inv_cancel₀ (div_ne_zero hq.ne' (abs_ne_zero.mpr hc)), one_mul]

/-- A signed joint weight after the change of variables (q,x) ↦ (q,c*x/q). -/
def kernel (p g : ℝ → ℝ) (c : ℝ) (z : ℝ × ℝ) :=
  p z.1 * (z.1 / |c| * g (z.1/c*z.2))

variable {c : ℝ} {p g : ℝ → ℝ}

/-- Absolute integrability follows from the original two factors. The
Jacobian cancels in each row, so no inverse moment of p is needed. -/
theorem kernel_integrable (hc : c ≠ 0)
    (hp : Integrable p) (mp : Measurable p) (sp : ∀ q, q ≤ 0 → p q = 0)
    (hg : Integrable g) (mg : Measurable g) :
    Integrable (kernel p g c) (volume.prod volume) := by
  have mk : Measurable (kernel p g c) := by unfold kernel; fun_prop
  refine (integrable_prod_iff mk.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · refine Filter.Eventually.of_forall fun q => ?_
    by_cases hq : 0 < q
    · have hi := (integrable_comp_mul_left_iff g (div_ne_zero hq.ne' hc)).mpr hg
      exact (hi.const_mul (q / |c|)).const_mul (p q)
    · simp [kernel, sp q (not_lt.mp hq)]
  refine (hp.norm.mul_const (∫ x, ‖g x‖)).congr (Filter.Eventually.of_forall fun q => ?_)
  by_cases hq : 0 < q
  · have row := scaled hc hq (fun x => ‖g x‖) (fun _ => 1)
    simp only [mul_one] at row
    simp only [kernel, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ q/|c|),
      integral_const_mul] at row ⊢
    rw [← row]
  · simp [kernel, sp q (not_lt.mp hq)]

theorem quotient_image (hc : c ≠ 0)
    (hp : Integrable p) (mp : Measurable p) (sp : ∀ q, q ≤ 0 → p q = 0)
    (hg : Integrable g) (mg : Measurable g)
    (f : ℝ → ℝ) (hm : Measurable f) {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C) :
    (∫ q, p q * ∫ x, g x * f (c*x/q)) = ∫ r, (∫ q, kernel p g c (q,r)) * f r := by
  have hi := kernel_integrable hc hp mp sp hg mg
  let j (z : ℝ × ℝ) := kernel p g c z * f z.2
  have hj : Integrable j (volume.prod volume) :=
    (hi.bdd_mul (hm.comp measurable_snd).aestronglyMeasurable
      ⟨C, fun z => hb z.2⟩).congr (Filter.Eventually.of_forall fun z => mul_comm _ _)
  have row (q : ℝ) : p q * (∫ x, g x * f (c*x/q)) = ∫ r, j (q,r) := by
    by_cases hq : 0 < q
    · rw [scaled hc hq]
      simp only [j, kernel, mul_assoc, integral_const_mul]
    · simp [j, kernel, sp q (not_lt.mp hq)]
  simp_rw [row]
  rw [← integral_prod j hj, integral_prod_symm j hj]
  simp only [j, integral_mul_const]

private theorem support (v q : ℝ) (hq : q ≤ 0) : chi v q = 0 := by
  rw [chi, if_neg (not_lt.mpr hq)]

theorem mixture_integrable {v c : ℝ} (hv : 0 < v) (hc : c ≠ 0) :
    Integrable (mixture v c) :=
  (kernel_integrable hc (chi_integrable hv) (chi_measurable v) (support v)
    (integrable 0 hv) (by unfold pdf; fun_prop)).integral_prod_right

theorem image {v c : ℝ} (hv : 0 < v) (hc : c ≠ 0) (f : ℝ → ℝ)
    (hm : Measurable f) {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C) :
    (∫ q, chi v q * ∫ x, pdf 0 v x * f (c*x/q)) = ∫ r, mixture v c r * f r :=
  quotient_image hc (chi_integrable hv) (chi_measurable v) (support v)
    (integrable 0 hv) (by unfold pdf; fun_prop) f hm hb

#qsym_check_axioms quotient_image
#qsym_check_axioms mixture_integrable
#qsym_check_axioms image
end QSym.Distribution.Gaussian.Ratio
