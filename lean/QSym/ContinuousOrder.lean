import QSym.GaussianOrder
import QSym.UniformLaw

/-! Densities of numbers that are compared, with the probability that one
is below a bound. -/
noncomputable section
namespace QSym.Distribution.Selector
open MeasureTheory Set Gaussian.Order

structure Profile where
  pdf : ℝ → ℝ
  cdf : ℝ → ℝ

structure Valid (p : Profile) : Prop where
  measurable : Measurable p.pdf
  integrable : Integrable p.pdf
  mass : (∫ x, p.pdf x) = 1
  lower : ∀ t, (∫ x in Iic t, p.pdf x) = p.cdf t

theorem Valid.upper {p : Profile} (h : Valid p) (t : ℝ) :
    (∫ y in Ioi t, p.pdf y) = 1 - p.cdf t := by
  have e := integral_add_compl (s := Iic t) measurableSet_Iic h.integrable
  rw [compl_Iic, h.mass, h.lower] at e
  linarith

def box (l u : ℝ) : Profile :=
  ⟨Uniform.pdf l u, fun t => max (min t u - l) 0 * (u-l)⁻¹⟩

theorem boxValid (l u : ℝ) (h : l < u) : Valid (box l u) := by
  refine ⟨Uniform.measurable _ _, Uniform.integrable _ _, ?_, ?_⟩
  · change (∫ x, Uniform.pdf l u x) = 1
    rw [Uniform.pdf, integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc_of_le h.le, smul_eq_mul,
      mul_inv_cancel₀ (sub_ne_zero.mpr h.ne')]
  intro t
  dsimp only [box]
  rw [← integral_indicator measurableSet_Iic, Uniform.pdf, indicator_indicator,
    show Iic t ∩ Icc l u = Icc l (min t u) by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc, le_min_iff]; tauto,
    integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc, smul_eq_mul]

def bell (m v : ℝ) : Profile := ⟨Gaussian.pdf m v, Gaussian.Partition.cdf m v⟩

theorem bellValid (m v : ℝ) (h : 0 < v) : Valid (bell m v) := by
  refine ⟨?_, Gaussian.integrable m h, Gaussian.integral m h, Gaussian.Partition.lower m h⟩
  change Measurable (fun x => Gaussian.pdf m v x)
  simp only [Gaussian.pdf]
  fun_prop

def fraction (top : Bool) (p : Profile) (x : ℝ) :=
  if top then p.cdf x else 1 - p.cdf x

end QSym.Distribution.Selector
