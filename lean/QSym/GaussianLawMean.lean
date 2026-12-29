import QSym.LawMean
import QSym.GaussianQuotientReport
import QSym.GaussianQuotientMean
import QSym.GaussianStudentReport

/-! The ordinary expectation of a probability law determined by bounded
source probes. The unbounded pointwise source integral is a different,
stronger claim, which is not made here. -/
noncomputable section
namespace QSym.Distribution.Gaussian
open MeasureTheory

namespace Ratio

theorem density_nonneg {v c : ℝ} (hv : 0 < v) (hc : c ≠ 0) (r : ℝ) : 0 ≤ density v c r := by
  rw [← closed hv hc]
  apply integral_nonneg
  intro q
  by_cases h : 0 < q
  · exact mul_nonneg (chi_nonneg hv q) (by unfold pdf; positivity)
  · simp [chi,h]

theorem expected {s v c : ℝ} {d : Option (D (D ℝ))}
    (h : SampleTrace.Same d (model s v c)) (hs : s = v/2) (hv : 0 < v) (hc : c ≠ 0) :
    LawMean (bindValue d (some some)) 0 := by
  have k := law hs hv hc
  have a := h.success (support s v c) k
  have unit := a.mass.trans (Marks.mass.symm.trans (k.mass.symm.trans (mass hs hv)))
  exact lawMean a unit (funext (closed hv hc) ▸ mixture_integrable hv hc)
    (density_nonneg hv hc) (lawFirst hv hc)

end Ratio

namespace Student

theorem expected {v : ℝ} {d : Option (D (D ℝ))}
    (h : SampleTrace.Same d (model v)) (hv : 0 < v) :
    LawMean (bindValue d (some some)) 0 := by
  have k := law hv
  have a := h.success (support v) k
  have unit := a.mass.trans (Marks.mass.symm.trans (k.mass.symm.trans (mass hv)))
  exact lawMean a unit density_integrable (fun r => by unfold density; positivity) lawFirst

end Student

#qsym_check_axioms Ratio.expected
#qsym_check_axioms Student.expected
end QSym.Distribution.Gaussian
