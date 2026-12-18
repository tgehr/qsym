import QSym.UniformProduct
import QSym.UniformPartition
import QSym.GaussianConvolution

/-! Unit-mass scalar densities for the general independent product law. -/
noncomputable section
namespace QSym.Distribution.IndependentProduct

macro "qsym_gaussian_product " n:term:max m:term:max v:term:max : tactic => `(tactic| (
  qsym_real_product $n (fun _ : ℕ => Gaussian.pdf $m $v)
  · intro x
    try simp only [Expr.eval_productR, Expr.eval_sumR, Region.fold, Positive.repeat, Expr.eval, Value.add]
    qsym_gauss_weight
  all_goals intro i hi; exact Gaussian.mass_one _ (by norm_num)
))


open MeasureTheory Set

def exponential (a x : ℝ) : ℝ := if 0 ≤ x then a * Real.exp (-a*x) else 0

def laplace (m a x : ℝ) : ℝ := a/2 * Real.exp (-a*|x-m|)

private theorem exponential_density {a : ℝ} (ha : 0 < a) :
    Integrable (exponential a) ∧ (∫ x, exponential a x) = 1 := by
  have h : exponential a = (Ici (0 : ℝ)).indicator (fun x => a * Real.exp (-a*x)) := by
    ext x; simp [exponential, indicator]
  rw [h, integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi,
    integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi, integral_const_mul,
    integral_exp_mul_Ioi (neg_neg_of_pos ha)]
  refine ⟨(integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0).const_mul a, ?_⟩
  simp [ha.ne']

private theorem density_mass {p : ℝ → ℝ} (hi : Integrable p) (h : (∫ x, p x) = 1) :
    massValue (some (realFactor p)) = some 1 := by
  change partialIntegral volume (fun x => some (p x * 1)) = some 1
  simp only [mul_one]
  rw [Convolution.partial_of_integrable hi, h]

theorem exponential_mass {a : ℝ} (ha : 0 < a) :
    massValue (some (realFactor (exponential a))) = some 1 := by
  exact density_mass (exponential_density ha).1 (exponential_density ha).2

/-- The symmetric density is a half mixture of opposite exponentials,
translated by m. The shared endpoint is counted twice only on a null set. -/
theorem laplace_mass (m : ℝ) {a : ℝ} (ha : 0 < a) :
    massValue (some (realFactor (laplace m a))) = some 1 := by
  obtain ⟨hi, hm⟩ := exponential_density ha
  let p (x : ℝ) := (1/2 : ℝ) * (exponential a x + exponential a (-x))
  have symm : p =ᵐ[volume] laplace 0 a := by
    have nz : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by simp [ae_iff]
    filter_upwards [nz] with x hx
    rcases lt_or_gt_of_ne hx with h|h
    · simp [p, exponential, laplace, not_le.mpr h, h.le, abs_of_neg h]
      ring
    · simp [p, exponential, laplace, not_le.mpr h, h.le, abs_of_pos h]
      ring
  have hmem := ((hi.add hi.comp_neg).const_mul (1/2 : ℝ)).congr symm
  have hmass : (∫ x, laplace 0 a x) = 1 := by
    rw [← integral_congr_ae symm]
    unfold p
    rw [integral_const_mul, integral_add hi hi.comp_neg, integral_neg_eq_self, hm]
    norm_num
  have e : laplace m a = fun x => laplace 0 a (x-m) := by ext; simp [laplace]
  rw [e]
  apply density_mass (hmem.comp_sub_right m)
  rw [integral_sub_right_eq_self, hmass]

#qsym_check_axioms exponential_mass
#qsym_check_axioms laplace_mass

macro "qsym_exponential_product " n:term:max a:term:max : tactic => `(tactic| (
  qsym_real_product $n (fun _ : ℕ => exponential $a)
  · intro x
    by_cases h : 0 ≤ x
    all_goals norm_num [exponential, Uniform.Partition.mask_value, h, Bool.cond_eq_ite,
      Functions.castQR, Functions.castZQ, Functions.castNZ, Functions.expR, Function1.apply,
      Value.mul, Value.le]
    all_goals ring_nf
  all_goals intro i hi; exact exponential_mass (by norm_num)
))

macro "qsym_laplace_product " n:term:max m:term:max a:term:max : tactic => `(tactic| (
  qsym_real_product $n (fun _ : ℕ => laplace $m $a)
  · intro x
    norm_num [laplace, Functions.castQR, Functions.castZQ, Functions.castNZ, Functions.expR,
      Function1.apply, Value.abs, Value.add, Value.mul]
    all_goals ring
  all_goals intro i hi; exact laplace_mass _ (by norm_num)
))

end QSym.Distribution.IndependentProduct
