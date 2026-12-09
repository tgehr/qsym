import QSym.DistributionAcceptedRay
import QSym.AxiomCheck
open QSym QSym.Distribution MeasureTheory
namespace AcceptedRayTests
noncomputable section

private def uniformSource (x : ℝ) : ℝ := if 0 ≤ x ∧ x ≤ 1 then 1 else 0
example : densityAt (AcceptedRay.chart (1/2) uniformSource) (1/4) = some 1 := by
  rw [AcceptedRay.density]
  norm_num [uniformSource]
example : densityAt (AcceptedRay.chart (1/2) uniformSource) (1/2) = some 0 := by
  rw [AcceptedRay.density]
  norm_num
example : densityAt (AcceptedRay.chart (1/2) uniformSource) 1 = some 0 := by
  rw [AcceptedRay.density]
  norm_num
example : integrate (AcceptedRay.chart 1 (fun _ => 0))
    (fun y => if y = 1 then none else some 2) = some 0 := by
  rw [AcceptedRay.test]
  have eqv : (fun y : ℝ => if y<1 then Value.mul (some (0:ℝ)) (if y=1 then none else some 2) else some 0)
      = fun _ => some 0 := by
    funext y
    by_cases hy : y < 1 <;> simp [hy, ne_of_lt, Value.mul, *]
  rw [eqv]
  simp [partialIntegral, Value.Defined]
example : integrate (AcceptedRay.chart 1 (fun _ => 0))
    (fun y => if y = 0 then none else some 2) = none := by
  rw [AcceptedRay.test]
  apply Option.eq_none_iff_forall_not_mem.mpr
  intro v hv
  have defn := (partialIntegral_defined_iff ..).mp ⟨v,hv⟩
  simpa [Value.Defined,Value.mul] using defn.1 0

/-- An old ordered integral queried the density of each Dirac separately.
The accepted diagonal is singular there even in the interior of the ray. -/
example (b y : ℝ) (h : y < b) :
    densityAt (.integral (fun x => if x < b then .dirac x else .zero)) y = none := by
  change ite ((0:ℝ) = 0) (partialIntegral volume _) none = _
  rw [if_pos rfl]
  apply Option.eq_none_iff_forall_not_mem.mpr
  intro v hv
  have defined := ((partialIntegral_defined_iff ..).mp ⟨v,hv⟩).1 y
  simp [h,realFibre,RealDensityFibre.density,Value.Defined] at defined

/-- A row with two outcomes requires the ordered integral even when the
other rows all return their own parameter. -/
example (rows : ℝ → D ℝ) (h : rows 0 = .add (.dirac 0) (.dirac 1)) :
    GraphFibre.realIntegralRows rows = .integral rows := by
  apply GraphFibre.realIntegralRows_of_unsupported (r := 0)
  · rw [h]; rfl
  · rw [h]; intro he; cases he

#qsym_check_axioms AcceptedRay.real_bind_test
#qsym_check_axioms AcceptedRay.density_weighted_bind
#qsym_check_axioms GraphFibre.IdentityRay.unique
end
end AcceptedRayTests
