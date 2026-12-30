import QSym.FilteredKernel
import QSym.DistributionRange

/-! Common support composes pointwise, including when an individual
row or an integral is undefined. No exchange of infinite sums is needed.
The final mass is a separate premise of TestsAt.common. -/
namespace QSym.Distribution.TestsAt
variable {α : Type} {x : α}

private theorem row {d : Option (D α)} (h : TestsAt x d) (f g : α → ℝ) (he : f x = g x) :
    integrate (d.getD .invalid) (fun y => some (f y)) =
    integrate (d.getD .invalid) (fun y => some (g y)) := by
  cases d with
  | none => rfl
  | some d => exact h f g he

theorem integers (k : ℤ → Option (D α)) (h : ∀ i, TestsAt x (k i)) :
    TestsAt x (sumValue (some k)) := by
  intro f g he
  exact congrArg partialSum (funext fun i => row (h i) f g he)

theorem naturals (k : ℕ → Option (D α)) (h : ∀ i, TestsAt x (k i)) :
    TestsAt x (sumNatValue (some k)) := by
  intro f g he
  change partialSum (fun i => integrate (if 0 ≤ i then (k i.toNat).getD .invalid else .zero)
    (fun y => some (f y))) = partialSum (fun i => integrate
      (if 0 ≤ i then (k i.toNat).getD .invalid else .zero) (fun y => some (g y)))
  apply congrArg partialSum
  funext i
  split
  · exact row (h _) f g he
  · rfl

theorem reals (k : ℝ → Option (D α)) (h : ∀ i, TestsAt x (k i)) :
    TestsAt x (integralValue (some k)) := by
  intro f g he
  exact congrArg (partialIntegral MeasureTheory.volume) (funext fun i => row (h i) f g he)

theorem bounded (n : Option ℕ) (k : ℕ → Option (D α)) (h : ∀ i, TestsAt x (k i)) :
    TestsAt x (rangeValue n (some k)) := by
  cases n with
  | none => exact fun _ _ _ => rfl
  | some n =>
    change TestsAt x (rangeRows k n)
    induction n with
    | zero => exact reject
    | succ n ih =>
      cases n with
      | zero => exact h 0
      | succ n => exact add (scale _ ih) (h (n+1))

/-- Conditioning removes the common weight of a single successful outcome.
    An impossible observation has no positive mass witness. -/
theorem checkedConditional {a : Option (D (D α))} {x : Option α} {z : ℝ}
    (hm : massValue a = some z) (hz : 0 < z) (hx : massValue (diracValue x) = some 1)
    (hs : ∀ y, x = some y → TestsAt (.dirac y) a) :
    Normalized a (withFailure (diracValue x) 0) := by
  cases x with
  | none => contradiction
  | some y =>
    obtain ⟨w, hp, hw, he⟩ := normalized (.dirac y) z hz hm (hs y rfl)
    exact ⟨w, hp, hw, fun f => (he f).trans ((checkedPoint (x := some y) rfl).2 f)⟩

#qsym_check_axioms checkedConditional
#qsym_check_axioms integers
#qsym_check_axioms naturals
#qsym_check_axioms reals
#qsym_check_axioms bounded
end QSym.Distribution.TestsAt
