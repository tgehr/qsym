import QSym.GaussianComparison
import QSym.SpecialIntegrals

/-! A Gaussian score can be projected independently of the law carrying it.
A single test needs only an affine marginal. For correlated tests, evaluating
a sector under a Gaussian gives the centered bivariate orthant probability. -/
noncomputable section
namespace QSym.Distribution.Gaussian.Pair
open MeasureTheory Set Partition Affine

variable {v : ℝ}

private theorem angle {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (r : ℝ) :
    Real.arctan ((r/t / √(2*s)) / √((2*t)⁻¹)) =
      Real.arcsin (r / √(t*s+r^2)) := by
  have h : r/t / √(2*s) / √((2*t)⁻¹) = r / √(t*s) := by
    rw [div_div, div_div, ← Real.sqrt_mul (by positivity)]
    congr 1
    conv_lhs => lhs; rw [← Real.sqrt_sq ht.le]
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
    ring
  rw [h, Real.arctan_eq_arcsin, div_div]
  congr 1
  rw [← Real.sqrt_mul (by positivity), div_pow, Real.sq_sqrt (by positivity)]
  congr 1
  field_simp

theorem sector {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (r : ℝ) :
    (∫ y in Ioi (0:ℝ), pdf 0 t y * cdf (-(r/t*y)) s 0) =
      1/4 + Real.arcsin (r / √(t*s+r^2)) / (2*Real.pi) := by
  let a := (2*t)⁻¹
  let b := r/t / √(2*s)
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨hi, he⟩ := Special.sector ha b
  have eq (y : ℝ) : pdf 0 t y * cdf (-(r/t*y)) s 0 =
      pdf 0 t y * (1/2) + ((√(2*Real.pi*t))⁻¹ * (1/2)) *
        (Real.exp (-(a * y^2)) * Functions.erfR.value (b * y)) := by
    unfold cdf primitive pdf b a
    rw [zero_sub, neg_neg, div_mul_eq_mul_div, sub_zero, neg_mul]
    ring
  simp_rw [eq]
  rw [integral_add ((integrable 0 ht).integrableOn.mul_const _) (hi.const_mul _),
    integral_mul_const, Partition.upper 0 ht, cdf_center, integral_const_mul, he,
    angle ht hs r]
  dsimp [a]
  rw [Real.sqrt_inv, show 2*Real.pi*t = (2*t)*Real.pi by ring, Real.sqrt_mul (by positivity)]
  field_simp
  ring_nf
  rw [Real.sq_sqrt Real.pi_pos.le]
  ring

theorem cdf_measurable (w : ℝ) : Measurable (fun x => cdf x w 0) := by
  have ce : Continuous Functions.erfR.value :=
    continuous_iff_continuousAt.mpr fun x => (StepSource.erf_hasDerivAt x).continuousAt
  unfold cdf primitive
  exact (continuous_const.add (continuous_const.mul
    (ce.comp ((continuous_const.sub continuous_id').div_const _)))).measurable

theorem cdf_bound (x w : ℝ) : ‖cdf x w 0‖ ≤ 1 := by
  unfold cdf primitive
  rw [Real.norm_eq_abs, abs_le]
  obtain ⟨l,h⟩ := abs_le.mp (StepSource.erf_abs_le ((0-x)/√(2*w)))
  constructor <;> linarith

theorem cdf_bounds (m : ℝ) {v : ℝ} (hv : 0 < v) :
    0 < cdf m v 0 ∧ cdf m v 0 ≤ 1 := by
  refine ⟨?_, le_trans (le_abs_self _) (Real.norm_eq_abs _ ▸ cdf_bound _ _)⟩
  have pos (x : ℝ) : 0 < pdf m v x := by unfold pdf; positivity
  rw [← lower m hv, integral_pos_iff_support_of_nonneg (fun x => (pos x).le)
    (integrable m hv).integrableOn]
  rw [show Function.support (pdf m v) = Set.univ from
    Set.eq_univ_of_forall fun x => (pos x).ne', Measure.restrict_apply_univ]
  exact Real.volume_Iic ▸ by simp

theorem half (m : ℝ) (hv : 0 < v) :
    Gaussian.Affine.predict m v (some ∘ (Iic (0:ℝ)).indicator (fun _ => (1:ℝ))) = some (cdf m v 0) := by
  rw [Gaussian.Affine.predict, if_neg hv.ne']
  change partialIntegral volume (fun x => some
    (pdf m v x * (Iic 0).indicator (fun _ => (1:ℝ)) x)) = _
  simp_rw [← indicator_mul_right, mul_one]
  rw [Convolution.partial_of_integrable ((integrable m hv).indicator measurableSet_Iic),
    integral_indicator measurableSet_Iic, lower m hv]

open Projected
variable {α : Type} {d e : Option (D α)} {f : ℝ → ℝ} {m : ℝ}

/-- Keep only the affine score needed to compute the mass. The actual
distribution, including every retained coordinate, is left untouched. -/
def Score (d : Option (D α)) (f : ℝ → ℝ) (m v : ℝ) :=
  Measurable f ∧ (∃ C, ∀ x, ‖f x‖ ≤ C) ∧
    pair d (fun _ => 1) = predict m v (some ∘ f)

theorem step {k : ℝ → Option (D α)} (m v a b u : ℝ)
    (hv : 0 < v) (hu : 0 ≤ u) {r t : ℝ} (hr : a*m+b = r) (ht : a^2*v+u = t)
    (h : ∀ z, Score (k z) f (a*z+b) u) :
    Score (bindValue (Convolution.law (pdf m v)) (some k)) f r t := by
  subst r t
  refine ⟨(h 0).1,(h 0).2.1,?_⟩
  rw [pairing]
  simp_rw [fun z => (h z).2.2]
  exact Affine.fold m a b hv hu f (h 0).1 (h 0).2.1

theorem single (m w : ℝ) (hw : 0 < w) {r : ℝ} (hr : m = r) (x : α) :
    Score (some (.scale (cdf m w 0 * 1) (.dirac x))) (Comparison.atom (Iic 0)) r w := by
  subst r
  refine ⟨measurable_const.indicator measurableSet_Iic, ⟨1,fun y => ?_⟩,?_⟩
  · by_cases hy : y ∈ Iic (0:ℝ) <;> simp [Comparison.atom,hy]
  · rw [mul_one]
    change some (cdf m w 0 * 1) = _
    rw [mul_one]
    exact (half m hw).symm

theorem normalizeSingle (m v : ℝ) (hv : 0 < v)
    (h : TotalEq d e) (p : Score e (Comparison.atom (Iic 0)) m v) :
    Normalized d (scaleValue (some (cdf m v 0)⁻¹) e) := by
  refine ⟨_, ?_, h.mass.trans (p.2.2.trans (half m hv)), rescale _ h⟩
  exact (cdf_bounds m hv).1

#qsym_check_axioms sector
#qsym_check_axioms single
#qsym_check_axioms step
#qsym_check_axioms normalizeSingle
end QSym.Distribution.Gaussian.Pair
