import QSym.DistributionBindObservation
import QSym.DistributionSquareReconstruction
import QSym.DistributionMixture

/-! Retaining an arbitrary stochastic result while observing a real coordinate.
A chart supplies the inverse fibre of the observation. Reweight and bind act
on that fibre, so the retained type needs no reference measure or topology. -/
noncomputable section
namespace QSym.Distribution.GraphFibre
open MeasureTheory

/-- A pointwise inverse fibre reconstructs the joint graph for every strict,
possibly signed test. For multi-sheet charts this hypothesis can require
separate sheet integrability and a critical-point test. -/
def Reconstructs (p : ℝ → Option Bool) (f : ℝ → ℝ) (fibre : ℝ → Option (D ℝ)) : Prop :=
  ∀ h : ℝ → ℝ → Option ℝ,
    partialIntegral volume (fun x => Value.mul (Value.mask (p x) (some 1)) (h x (f x))) =
    partialIntegral volume (fun y => (fibre y).bind (fun d => integrate d (fun x => h x y)))

/-- Keep the conditional distribution of the continuation rather than just
its mass. Both score and continuation can depend on source and observation. -/
def retain (fibre : ℝ → Option (D ℝ)) (score : ℝ → ℝ → Option ℝ)
    (k : ℝ → ℝ → Option (D β)) (y : ℝ) : Option (D β) :=
  bindValue (weightValue (some fun x => score x y) (fibre y)) (some fun x => k x y)

/-- Every fibre test is evaluated on the original inverse points, in order. -/
theorem retain_test (fibre : ℝ → Option (D ℝ)) (score : ℝ → ℝ → Option ℝ)
    (k : ℝ → ℝ → Option (D β)) (y : ℝ) (t : β → Option ℝ) :
    (retain fibre score k y).bind (fun d => integrate d t) =
      (fibre y).bind (fun d => integrate d (fun x =>
        Value.mul (score x y) ((k x y).bind (fun b => integrate b t)))) := by
  rw [← mass_weight_test]
  unfold retain
  rw [mass_weight_bind, mass_two_weights, mass_weight_test]
  simp only [mass_weight_test]

/-- Disintegrating before a signed score and a stochastic continuation
preserves their full joint pairing with a partial observation-dependent test. -/
theorem Reconstructs.retain {p : ℝ → Option Bool} {f : ℝ → ℝ} {fibre : ℝ → Option (D ℝ)}
    (chart : Reconstructs p f fibre) (score : ℝ → ℝ → Option ℝ)
    (k : ℝ → ℝ → Option (D β)) (t : ℝ → β → Option ℝ) :
    partialIntegral volume (fun x => Value.mul (Value.mask (p x) (some 1))
      (Value.mul (score x (f x)) ((k x (f x)).bind (fun b => integrate b (t (f x)))))) =
    partialIntegral volume (fun y => (GraphFibre.retain fibre score k y).bind
      (fun d => integrate d (t y))) := by
  simp only [retain_test]
  exact chart (fun x y => Value.mul (score x y) ((k x y).bind (fun b => integrate b (t y))))

/-- A joint built by one weighted real parameter and a stochastic continuation,
retaining both its observed coordinate and its result. -/
def chartJoint (p : ℝ → Option Bool) (f : ℝ → ℝ) (score : ℝ → ℝ → Option ℝ)
    (k : ℝ → ℝ → Option (D β)) : Option (D (ℝ × β)) :=
  bindValue (pushforwardOnValue (some p) (some some)) (some fun x =>
    scaleValue (score x (f x)) (bindValue (k x (f x))
      (some fun b => diracValue (some (f x, b)))) )

private theorem attach_test (d : Option (D β)) (y : ℝ) (t : ℝ × β → Option ℝ) :
    (bindValue d (some fun b => diracValue (some (y,b)))).bind (fun v => integrate v t) =
      d.bind (fun v => integrate v (fun b => t (y,b))) := by
  cases d with
  | none => rfl
  | some d => exact integrate_bind d _ t

/-- Integrating the joint produced by the program is exactly integrating
the retained conditional kernel against the observed coordinate. -/
theorem Reconstructs.chartJoint {p : ℝ → Option Bool} {f : ℝ → ℝ} {fibre : ℝ → Option (D ℝ)}
    (chart : Reconstructs p f fibre) (score : ℝ → ℝ → Option ℝ)
    (k : ℝ → ℝ → Option (D β)) (t : ℝ × β → Option ℝ) :
    (GraphFibre.chartJoint p f score k).bind (fun d => integrate d t) =
      partialIntegral volume (fun y => (GraphFibre.retain fibre score k y).bind
        (fun d => integrate d (fun b => t (y,b)))) := by
  refine Eq.trans ?_ (chart.retain score k (fun y b => t (y,b)))
  unfold GraphFibre.chartJoint
  rw [← mass_weight_test, mass_weight_bind, mass_weight_test]
  change partialIntegral volume (fun x => Value.mul (Value.mask (p x) (some 1)) _) = _
  apply congrArg (partialIntegral volume)
  funext x
  apply congrArg (Value.mul (Value.mask (p x) (some 1)))
  dsimp only [Option.some_bind]
  rw [mass_weight_test, integrate_scaleValue, attach_test]

theorem affine_reconstructs (p : ℝ → Option Bool) (a b : ℝ) (ha : a ≠ 0) :
    Reconstructs p (fun x => a*x+b)
      (fun y => (maskedKernel (some p) (some fun x => some (a*x+b))).bind (fun k => k y)) := by
  intro h
  simpa only [Option.bind_assoc] using masked_affine_disintegrates p a b ha h

/-- On the finite atomic inverse fibre, the specialized real-output bind is
the very same presentation as the arbitrary-output bind. This covers partial
and signed scores and kernels, including at zero-weight points. -/
theorem realBind_weighted_atoms (atoms : List (ℝ × ℝ)) (w : ℝ → Option ℝ)
    (k : ℝ → Option (D ℝ)) :
    realBindValue (weightValue (some w) (some (presentation atoms))) (some k) =
      bindValue (weightValue (some w) (some (presentation atoms))) (some k) := by
  have atom (x c : ℝ) : realBindValue
      (weightValue (some w) (scaleValue (some c) (diracValue (some x)))) (some k) =
    bindValue (weightValue (some w) (scaleValue (some c) (diracValue (some x)))) (some k) := by
    simp only [weight_scaleValue, weight_diracValue, realBind_scaleValue, bind_scaleValue,
      realBind_diracValue, bind_diracValue]
  induction atoms with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨x,c⟩ := a
    cases xs with
    | nil => exact atom x c
    | cons b rest =>
      let d := scaleValue (some c) (diracValue (some x))
      let ds := some (presentation (b :: rest))
      change realBindValue (weightValue (some w) (addValue d ds)) (some k) =
        bindValue (weightValue (some w) (addValue d ds)) (some k)
      rw [weight_addValue, realBind_addValue, bind_addValue]
      exact congrArg₂ addValue (atom x c) ih

/-- The real-valued PSI continuation therefore admits every strict partial
test covered by the source chart, not just total tests of a changed chart. -/
theorem realBind_weighted_masked (p : ℝ → Option Bool) (f : ℝ → ℝ) (hf : Measurable f)
    (y : ℝ) (w : ℝ → Option ℝ) (k : ℝ → Option (D ℝ)) :
    let fibre := (maskedKernel (some p) (some fun x => some (f x))).bind (fun g => g y)
    realBindValue (weightValue (some w) fibre) (some k) =
      bindValue (weightValue (some w) fibre) (some k) := by
  rw [maskedKernel_total p f hf]
  dsimp only [Option.some_bind]
  cases h : maskedAtoms p f y with
  | none => rfl
  | some atoms => exact realBind_weighted_atoms atoms w k

/-- Scalar pairings of a kernel restricted to either inverse sheet. The
restriction precedes evaluation of the score and kernel. -/
private theorem sheet_test (fibre : ℝ → Option (D ℝ)) (s : ℝ → Bool)
    (score : ℝ → ℝ → Option ℝ) (k : ℝ → ℝ → Option (D β)) (y : ℝ) (t : β → Option ℝ) :
    (bindValue (fibre y) (some fun x => if s x then scaleValue (score x y) (k x y) else zeroValue)).bind
      (fun d => integrate d t) =
    (fibre y).bind (fun d => integrate d (fun x => if s x then
      Value.mul (score x y) ((k x y).bind (fun e => integrate e t)) else some 0)) := by
  rw [← mass_weight_test, mass_weight_bind, mass_weight_test]
  apply congrArg ((fibre y).bind)
  funext d
  apply congrArg (integrate d)
  funext x
  cases hs : s x <;> simp only [hs, Bool.false_eq_true, ↓reduceIte, mass_weight_test]
  · rfl
  · exact integrate_scaleValue _ _ _

/-- Reconstruct the weighted stochastic result on the square chart without
assuming the two signed inverse-sheet integrals exist after cancellation.
The original critical-point test enforces strict definedness at zero. -/
theorem square_retain (p : ℝ → Option Bool) (score : ℝ → ℝ → Option ℝ)
    (k : ℝ → ℝ → Option (D β)) (t : ℝ → β → Option ℝ) :
    let h := fun x y => Value.mul (score x y) ((k x y).bind (fun d => integrate d (t y)))
    let fibre := fun y => (maskedKernel (some p) (some fun x => some (square x))).bind (fun g => g y)
    let branch := fun (s : ℝ → Bool) y => (bindValue (fibre y)
      (some fun x => if s x then scaleValue (score x y) (k x y) else zeroValue)).bind
      (fun d => integrate d (t y))
    partialIntegral volume (fun x => Value.mul (Value.mask (p x) (some 1)) (h x (square x))) =
      (partialIntegral volume (fun y => if 0 < y then do
        let neg ← branch (fun x => decide (x < 0)) y
        let pos ← branch (fun x => decide (0 < x)) y
        return (neg,pos)
      else if y = 0 then (Value.mul (Value.mask (p 0) (some 1)) (h 0 0)).map (fun _ => 0)
        else some 0)).map (fun v => v.1 + v.2) := by
  intro h fibre branch
  rw [masked_square_disintegrates p h]
  apply congrArg (Option.map _)
  apply congrArg (partialIntegral volume)
  funext y
  change squareReconstructionRows _ fibre h y = _
  unfold squareReconstructionRows
  by_cases hy : 0 < y
  · simp only [hy, ↓reduceIte, branch, sheet_test fibre, decide_eq_true_eq]
    cases fibre y <;> rfl
  · simp only [hy, ↓reduceIte]

end QSym.Distribution.GraphFibre
