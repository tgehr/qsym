import QSym.DistributionMovedAxis
import QSym.DistributionGraphRange
import QSym.DistributionBindObservation

/-! Real charts whose accepted parameters form an open half-line. Rejection
skips the continuation at every other point, even where its test is missing.
The map `s ↦ b − exp s` covers just the accepted half-line. -/
noncomputable section
namespace QSym.Distribution
open MeasureTheory Set

namespace AcceptedRay

def coordinate (b s : ℝ) : ℝ := b - Real.exp s

theorem range_coordinate (b : ℝ) : Set.range (coordinate b) = Iio b := by
  ext y
  constructor
  · rintro ⟨s,rfl⟩
    exact sub_lt_self _ (Real.exp_pos _)
  · intro hy
    refine ⟨Real.log (b-y), ?_⟩
    simp [coordinate,Real.exp_log (sub_pos.mpr hy)]

def chart (b : ℝ) (w : ℝ → ℝ) : D ℝ :=
  .density (fun s => some (Real.exp s * w (coordinate b s))) (fun s => some (coordinate b s))

/-- Every partial scalar test sees precisely the original accepted rows.
Both integrability and pointwise definedness are preserved. -/
theorem test (b : ℝ) (w : ℝ → ℝ) (h : ℝ → Option ℝ) :
    integrate (chart b w) h =
      partialIntegral volume (fun y => if y < b then Value.mul (some (w y)) (h y) else some 0) := by
  let g := fun y => if y < b then Value.mul (some (w y)) (h y) else some 0
  have hz : ∀ x : ℝ, x ≤ 0 → g (b-x) = some 0 := by
    intro x hx
    simp [g, show ¬ b-x < b by linarith]
  refine Eq.trans ?_ ((StepSource.partialIntegral_exponential (fun x => g (b-x)) hz).trans
    (StepSource.partialIntegral_reflect b g))
  apply congrArg (partialIntegral volume)
  funext s
  change Value.mul (some (Real.exp s * w (coordinate b s))) (h (coordinate b s)) =
    Value.mul (some (Real.exp s)) (g (b-Real.exp s))
  have hs : b-Real.exp s < b := sub_lt_self _ (Real.exp_pos _)
  simp only [g, hs, if_true, coordinate]
  exact Value.mul_assoc (some (Real.exp s)) (some (w (b-Real.exp s))) _

/-- The original checked bind may also return a different type or a
stochastic value. The accepted-ray chart is an interchangeable source for
all observations of that continuation, including partial ones. -/
theorem bind_test (b : ℝ) (w : ℝ → ℝ) (k : ℝ → Option (D α)) (h : α → Option ℝ) :
    (bind (chart b w) k).bind (fun d => integrate d h) =
      (bind (.density (fun y => some (w y)) some)
        (fun y => if y < b then k y else some .zero)).bind (fun d => integrate d h) := by
  rw [integrate_bind, integrate_bind, test]
  apply congrArg (partialIntegral volume)
  funext y
  by_cases hy : y < b
  · simp [hy]
  · simp [hy, integrate, Value.mul]

/-- The existing real-valued bind on the conditional source also reconstructs
these strict scalar tests. A rejected row forces its source to keep the
ordered integral. This equality of tests imposes no pointwise density
identity on that ordered integral. -/
theorem real_bind_test (b : ℝ) (w : ℝ → ℝ) (k : ℝ → Option (D ℝ)) (h : ℝ → Option ℝ) :
    (GraphFibre.realBind (.density (fun y => some (w y)) some)
      (fun y => if y < b then k y else some .zero)).bind (fun d => integrate d h) =
    (bind (chart b w) k).bind (fun d => integrate d h) := by
  rw [bind_test]
  apply congrArg (fun v : Option (D ℝ) => v.bind (fun d => integrate d h))
  apply congrArg some
  apply GraphFibre.realIntegralRows_of_missing (r := b)
  simp [scaleValue,GraphFibre.atomRow]

/-- The pointwise density is the source coefficient on the open ray and
zero everywhere else. We can test the chart at the boundary while the
integrator never evaluates the continuation there. -/
theorem density (b : ℝ) (w : ℝ → ℝ) (y : ℝ) :
    densityAt (chart b w) y = some (if y < b then w y else 0) := by
  let f := coordinate b
  let v := fun s => some (Real.exp s * w (f s))
  let active := {s | v s ≠ some 0}
  have meas : Measurable f := measurable_const.sub Real.measurable_exp
  have inject : Function.Injective f := fun x z h => Real.exp_injective (by simpa [f,coordinate] using h)
  have obs := GraphFibre.activeObservation v f meas y
  rw [GraphFibre.coordinates_density] at obs
  refine obs.trans ?_
  change (GraphFibre.fibreOn active f y).bind (fun atoms => GraphFibre.observe atoms v) = _
  by_cases hy : y < b
  · rw [if_pos hy]
    let s := Real.log (b-y)
    have ex : Real.exp s = b-y := Real.exp_log (sub_pos.mpr hy)
    have root : f s = y := by simp [f,coordinate,ex]
    by_cases hw : w y = 0
    · have outside : y ∉ f '' active := by
        rintro ⟨x,hx,e⟩
        apply hx
        simp [v,e,hw]
      rw [GraphFibre.fibreOn_of_notMem_image outside,hw]
      rfl
    · have inside : s ∈ active := by
        simp [active,v,root,Real.exp_ne_zero,hw]
      have deriv : HasStrictDerivAt f (-Real.exp s) s := by
        simpa [f,coordinate] using (hasStrictDerivAt_const s b).sub (Real.hasStrictDerivAt_exp s)
      have fibre := GraphFibre.fibreOn_of_injOn inject.injOn inside deriv (neg_ne_zero.mpr (Real.exp_ne_zero s))
      rw [root] at fibre
      rw [fibre]
      simp [GraphFibre.observe,v,root,Value.mul,Value.add,abs_of_pos (Real.exp_pos _),Real.exp_ne_zero]
  · have outside : y ∉ f '' active := by
      rintro ⟨x,_,rfl⟩
      exact hy (sub_lt_self b (Real.exp_pos x))
    rw [GraphFibre.fibreOn_of_notMem_image outside, if_neg hy]
    rfl

end AcceptedRay
end QSym.Distribution
