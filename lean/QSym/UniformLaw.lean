import QSym.Convolution
import QSym.Collected
import Mathlib.Analysis.SpecialFunctions.Integrals

/-! Uniform laws, deterministic affine pushforwards, and sums of independent
uniforms. The density of a sum is the overlap length of two intervals. -/
namespace QSym.Distribution.Uniform
noncomputable section
open MeasureTheory Set

def pdf (a b : ℝ) : ℝ → ℝ := (Icc a b).indicator (fun _ => (b-a)⁻¹)

theorem integrable (a b : ℝ) : Integrable (pdf a b) :=
  (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const.mpr (Or.inr measure_Icc_lt_top))

theorem measurable (a b : ℝ) : Measurable (pdf a b) :=
  measurable_const.indicator measurableSet_Icc

theorem pairing {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    (∫ x, pdf a b x * f x) = (b-a)⁻¹ * ∫ x in a..b, f x := by
  unfold pdf
  simp_rw [← indicator_mul_left]
  rw [integral_indicator measurableSet_Icc, integral_const_mul,
    integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hab]

theorem mass_one {a b : ℝ} (hab : a < b) :
    massValue (Convolution.law (pdf a b)) = some 1 := by
  change partialIntegral volume (fun x => some (pdf a b x * 1)) = some 1
  rw [Convolution.partial_of_integrable ((integrable a b).mul_const 1), pairing hab.le,
    intervalIntegral.integral_const, smul_eq_mul, mul_one, inv_mul_cancel₀ (sub_ne_zero.mpr hab.ne')]

theorem normalized {a b : ℝ} (hab : a < b) :
    Normalized (Convolution.law (pdf a b)) (Convolution.law (pdf a b)) := by
  refine ⟨1, one_pos, mass_one hab, ?_⟩
  intro f
  change Value.mul (some (1:ℝ)⁻¹) _ = _
  rw [inv_one, Value.mul_one_left]
  rfl

theorem shift_mean {a b : ℝ} (hab : a < b) (t : ℝ) :
    partialIntegral volume (fun x => some (pdf a b x * (x+t))) = some ((a+b)/2+t) := by
  have hi : Integrable (fun x => pdf a b x * (x+t)) := by
    let g : ℝ → ℝ := fun x => x+t
    change Integrable (fun x => (Icc a b).indicator (fun _ => (b-a)⁻¹) x * g x)
    simp_rw [← indicator_mul_left]
    exact (integrable_indicator_iff measurableSet_Icc).mpr
      ((continuous_const.mul (continuous_id.add continuous_const)).integrableOn_Icc)
  rw [Convolution.partial_of_integrable hi, pairing hab.le,
    intervalIntegral.integral_add (f := fun x => x) (continuous_id.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), integral_id, intervalIntegral.integral_const,
      smul_eq_mul]
  congr 1
  have h := sub_ne_zero.mpr hab.ne'
  field_simp
  ring

theorem mean {a b : ℝ} (hab : a < b) :
    ConditionalMean (Convolution.law (pdf a b)) (fun x => x) ((a+b)/2) := by
  apply (normalized hab).mean
  simpa only [add_zero] using shift_mean hab 0

theorem affine {a b : ℝ} (hab : a < b) {c : ℝ} (hc : c ≠ 0) (d : ℝ) :
    BoundedEq (GraphFibre.realBindValue (Convolution.law (pdf a b))
      (some fun x => some (.dirac (c*x+d))))
      (Convolution.law (pdf (min (c*a+d) (c*b+d)) (max (c*a+d) (c*b+d)))) := by
  intro f hf hb
  have hi (u v : ℝ) (g : ℝ → ℝ) (hg : Measurable g) : Integrable (fun x => pdf u v x * f (g x)) := by
    obtain ⟨C,hC⟩ := hb
    exact ((integrable u v).bdd_mul (hf.comp hg).aestronglyMeasurable
      ⟨C, fun x => hC (g x)⟩).congr (Filter.Eventually.of_forall fun x => mul_comm _ _)
  rw [GraphFibre.realBind_total]
  change partialIntegral volume (fun x => some (pdf a b x * f (c*x+d))) =
    partialIntegral volume (fun x => some (pdf _ _ x * f x))
  rw [Convolution.partial_of_integrable (hi a b (fun x => c*x+d) (by fun_prop)),
    Convolution.partial_of_integrable (hi _ _ (fun x => x) measurable_id), pairing hab.le,
    pairing (min_le_max), intervalIntegral.integral_comp_mul_add f hc d, smul_eq_mul]
  congr 1
  rcases lt_or_gt_of_ne hc with h | h
  · have rev := add_le_add_right (mul_le_mul_of_nonpos_left hab.le h.le) d
    rw [min_eq_right rev, max_eq_left rev, intervalIntegral.integral_symm (c*b+d) (c*a+d)]
    rw [show c*a+d-(c*b+d) = -(c*(b-a)) by ring, inv_neg, mul_inv]
    ring
  · have dir := add_le_add_right (mul_le_mul_of_nonneg_left hab.le h.le) d
    rw [min_eq_left dir, max_eq_right dir]
    rw [show c*b+d-(c*a+d) = c*(b-a) by ring, mul_inv]
    ring

/-- The height is the length of the overlap, divided by the area of the rectangle. -/
def sumPdf (a b c d z : ℝ) : ℝ :=
  max (min b (z-c) - max a (z-d)) 0 / ((b-a)*(d-c))

theorem convolution (a b c d z : ℝ) :
    (∫ x, pdf a b x * pdf c d (z-x)) = sumPdf a b c d z := by
  have integrand (x : ℝ) :
      pdf a b x * pdf c d (z-x) =
      (Icc (max a (z-d)) (min b (z-c))).indicator
        (fun _ => (b-a)⁻¹ * (d-c)⁻¹) x := by
    have hx : x ∈ Icc (max a (z-d)) (min b (z-c)) ↔ x ∈ Icc a b ∧ z-x ∈ Icc c d := by
      simp only [mem_Icc, max_le_iff, le_min_iff]
      constructor <;> rintro ⟨⟨_,_⟩,⟨_,_⟩⟩ <;> exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
    by_cases h : x ∈ Icc a b <;> by_cases g : z-x ∈ Icc c d <;> simp [pdf, indicator, hx, h, g]
  simp_rw [integrand]
  rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc, smul_eq_mul]
  unfold sumPdf
  rw [div_eq_mul_inv, mul_inv]

theorem sum_integrable (a b c d : ℝ) : Integrable (sumPdf a b c d) := by
  have cont : Continuous (sumPdf a b c d) := by unfold sumPdf; fun_prop
  have hs : (Icc (a+c) (b+d)).indicator (sumPdf a b c d) = sumPdf a b c d := by
    funext z
    by_cases hz : z ∈ Icc (a+c) (b+d)
    · exact indicator_of_mem hz _
    rw [indicator_of_not_mem hz, sumPdf, max_eq_right, zero_div]
    simp only [mem_Icc] at hz
    apply sub_nonpos.mpr
    by_cases h : a+c ≤ z
    · exact (min_le_left _ _).trans (le_max_of_le_right (by linarith [not_le.mp (fun k => hz ⟨h,k⟩)]))
    · exact (min_le_right _ _).trans (le_max_of_le_left (by linarith [not_le.mp h]))
  exact hs ▸ (integrable_indicator_iff measurableSet_Icc).mpr cont.integrableOn_Icc

theorem sum (a b c d : ℝ) :
    BoundedEq (Convolution.sumLaw (pdf a b) (pdf c d)) (Convolution.law (sumPdf a b c d)) :=
  Convolution.sum_eq (integrable a b) (integrable c d) (sum_integrable a b c d)
    (measurable a b) (measurable c d) (convolution a b c d)

theorem sum_mass_one {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    massValue (Convolution.law (sumPdf a b c d)) = some 1 := by
  rw [← (sum a b c d).mass]
  exact Convolution.sum_mass_one (mass_one hab) (mass_one hcd)

theorem report (a b : ℝ) {p : ℝ → Option ℝ} (hab : a < b)
    (hp : ∀ x, p x = some (pdf a b x)) :
    Normalized (weightValue (some p) lebesgueValue) (Convolution.law (pdf a b)) := by
  rw [Convolution.weight_law hp]
  exact normalized hab

theorem report_mean (a b : ℝ) {p : ℝ → Option ℝ} {v : ℝ} (hab : a < b)
    (hv : (a+b)/2 = v) (hp : ∀ x, p x = some (pdf a b x)) :
    ConditionalMean (weightValue (some p) lebesgueValue) (fun x => x) v := by
  rw [Convolution.weight_law hp, ← hv]
  exact mean hab

theorem report_sum (a b c d : ℝ)
    {p q : ℝ → Option ℝ} {k : ℝ → ℝ → Option (D ℝ)}
    (hp : ∀ x, p x = some (pdf a b x)) (hq : ∀ y, q y = some (pdf c d y))
    (hk : ∀ x y, k x y = some (.dirac (x + y))) :
    BoundedEq (GraphFibre.realBindValue (weightValue (some p) lebesgueValue) (some fun x =>
      GraphFibre.realBindValue (weightValue (some q) lebesgueValue) (some (k x))))
      (Convolution.law (sumPdf a b c d)) := by
  rw [Convolution.weight_law hp, Convolution.weight_law hq,
    show k = (fun x y => some (.dirac (x + y))) from funext (fun x => funext (hk x))]
  exact sum a b c d

theorem report_sum_mean (a b c d : ℝ) {v : ℝ}
    {p q : ℝ → Option ℝ} {k : ℝ → ℝ → Option (D ℝ)}
    (hab : a < b) (hcd : c < d) (hv : (a+b)/2 + (c+d)/2 = v)
    (hp : ∀ x, p x = some (pdf a b x)) (hq : ∀ y, q y = some (pdf c d y))
    (hk : ∀ x y, k x y = some (.dirac (x + y))) :
    ConditionalMean (GraphFibre.realBindValue (weightValue (some p) lebesgueValue) (some fun x =>
      GraphFibre.realBindValue (weightValue (some q) lebesgueValue) (some (k x))))
      (fun x => x) v := by
  rw [Convolution.weight_law hp, Convolution.weight_law hq, ← hv,
    show k = (fun x y => some (.dirac (x + y))) from funext (fun x => funext (hk x))]
  exact Convolution.sum_mean (mass_one hab) (mass_one hcd) (shift_mean hab) (shift_mean hcd)

macro "qsym_uniform_eval" : tactic => `(tactic| (
  simp only [Binding.Expr.evalDirect_eq, Convolution.eval_mul, Convolution.eval_add,
    Binding.Expr.eval, Binding.Env.cons, Binding.definedValue, Binding.guardValue, diracValue,
    Value.add, Value.mul, Option.map_some, Option.isSome,
    Expr.eval_productR, Expr.eval_sumR, Region.fold, Positive.repeat, Expr.eval]
))

macro "qsym_uniform_weight " a:term:max b:term:max : tactic => `(tactic| (
  intro x
  by_cases l : ($a : ℝ) ≤ x <;> by_cases h : x ≤ ($b : ℝ) <;>
    (try simp only [neg_div] at l h) <;>
    norm_num [Functions.castQR, Functions.castZQ, Functions.castNZ, Function1.apply,
      Value.le, Value.and, Value.mask, l, h, pdf, Set.indicator]
))

macro "qsym_uniform " a:term:max b:term:max : tactic => `(tactic| (
  qsym_uniform_eval
  first
  | refine report $a $b (by norm_num) ?_
  | refine report_mean $a $b (by norm_num) (by norm_num) ?_
  qsym_uniform_weight $a $b
))

macro "qsym_uniform_sum " a:term:max b:term:max c:term:max d:term:max : tactic => `(tactic| (
  qsym_uniform_eval
  first
  | apply report_sum $a $b $c $d
  | apply report_sum_mean $a $b $c $d (by norm_num) (by norm_num) (by norm_num)
  · qsym_uniform_weight $a $b
  · qsym_uniform_weight $c $d
  · intro x y
    first | rfl | simp [add_comm]
))

end
end QSym.Distribution.Uniform
