import QSym.Distribution
import QSym.IntegrationAxisChange

noncomputable section
namespace QSym.Distribution.AcceptedRay
open MeasureTheory Set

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
  cases h (b-Real.exp s) <;> simp [Value.mul, mul_assoc]

end QSym.Distribution.AcceptedRay
