import QSym.DistributionForwardReturn
import Mathlib.Algebra.Order.Floor.Div

/-! The first reachable counter above a threshold for a fixed positive stride. -/
noncomputable section
namespace QSym.Distribution.Atomic

def crossingSteps (cut stride x : ℕ) : ℕ := (cut - x) ⌈/⌉ stride

def crossingCounter (cut stride x : ℕ) : ℕ := x + crossingSteps cut stride x * stride

theorem crossingSteps_le (cut stride x i : ℕ) (pos : 0 < stride) :
    crossingSteps cut stride x ≤ i ↔ cut ≤ x + i * stride := by
  rw [crossingSteps, ceilDiv_le_iff_le_smul pos]
  change cut - x ≤ stride * i ↔ _
  rw [Nat.mul_comm stride i]
  omega

theorem crossingCounter_of_ge {cut x : ℕ} (stride : ℕ) (pos : 0 < stride) (h : cut ≤ x) :
    crossingCounter cut stride x = x := by
  have steps := (crossingSteps_le cut stride x 0 pos).mpr (by simpa using h)
  simp [crossingCounter, Nat.eq_zero_of_le_zero steps]

/-- The first reachable state can overshoot the boundary. Its full return
presentation is recovered by a finite trace, including when the return is missing. -/
theorem functionValue_forward_crossing (cut stride : ℕ) (pos : 0 < stride) (done : ℕ → Option (D α))
    {f : (ℕ → Option (D α)) → Option (ℕ → Option (D α))}
    (source : ∀ k, f k = some (fun x => if x < cut then k (x+stride) else done x)) :
    functionValue (some f) = some (fun x => done (crossingCounter cut stride x)) := by
  let p : Recursion.Program ℕ (D α) (D α) := .branch (.constant (fun x => some (decide (x < cut))))
    (.call (.constant (fun x => some (x+stride)))) (.constant done)
  have row (k : ℕ → Option (D α)) (x : ℕ) : p.eval k x = if x < cut then k (x+stride) else done x := by
    by_cases h : x < cut <;> simp [p, Recursion.Program.eval, h]
  rw [functionValue_program p _ (fun k => (source k).trans (congrArg some (funext fun x => (row k x).symm)))]
  apply congrArg some
  funext x
  apply ForwardTrace.value
  let n := crossingSteps cut stride x
  have reached : cut ≤ x+n*stride := (crossingSteps_le cut stride x n pos).mp le_rfl
  have trace (i : ℕ) (hi : i ≤ n) : ForwardTrace p (x+i*stride) (done (crossingCounter cut stride x)) := by
    apply Nat.decreasingInduction (motive := fun j _ => ForwardTrace p (x+j*stride) (done (crossingCounter cut stride x))) _ _ hi
    · intro j hj rest
      have below : x+j*stride < cut := lt_of_not_ge (fun h => (Nat.not_le_of_gt hj) ((crossingSteps_le cut stride x j pos).mpr h))
      exact .step (fun k => (row k _).trans (by simp [below, Nat.succ_mul, Nat.add_assoc])) rest
    · exact .stop (fun k => (row k _).trans (by simp [Nat.not_lt.mpr reached, crossingCounter, n]))
  simpa using trace 0 (Nat.zero_le _)

/-- This is the qsym natural arithmetic used on the continuation branch. -/
def crossingInput (cut : Option ℕ) (stride x : ℕ) : Option ℕ :=
  let gap := Functions.subN.apply cut (some x)
  let rounded := Functions.addN.apply gap (some (stride-1))
  let count := Functions.divN.apply rounded (some stride)
  Functions.addN.apply (some x) (Functions.mulN.apply count (some stride))

theorem crossingInput_below {cut x : ℕ} (stride : ℕ) (pos : 0 < stride) (below : x < cut) :
    crossingInput (some cut) stride x = some (crossingCounter cut stride x) := by
  have same : cut - x + (stride-1) = cut - x + stride - 1 := by omega
  change _ = some (x + ((cut-x+stride-1)/stride)*stride)
  simp [crossingInput, Functions.subN, Functions.addN, Functions.divN, Functions.mulN, Function2.apply,
    below.le, Nat.ne_of_gt pos, same]
  rfl

theorem functionValue_forward_strided_threshold (cut : Option ℕ) (stride : ℕ) (pos : 0 < stride)
    (done replacement : ℕ → Option (D α))
    (sampled : ∀ x y, crossingInput cut stride x = some y → replacement x = done y)
    {f : (ℕ → Option (D α)) → Option (ℕ → Option (D α))}
    (source : ∀ k, f k = some (fun x => returnChoice false (cut.map (fun c => decide (x < c))) (done x) (k (x+stride)))) :
    functionValue (some f) = some (fun x => returnChoice false (cut.map (fun c => decide (x < c))) (done x) (replacement x)) := by
  cases cut with
  | none =>
    rw [functionValue_forward_return false (fun _ => none) done (fun x => some (x+stride)) (fun _ h => nomatch h) source]
    rfl
  | some c =>
    have body (k : ℕ → Option (D α)) : f k = some (fun x => if x < c then k (x+stride) else done x) := by
      rw [source k]
      apply congrArg some
      funext x
      by_cases h : x < c <;> simp [returnChoice, Binding.conditionalValue, h]
    rw [functionValue_forward_crossing c stride pos done body]
    apply congrArg some
    funext x
    by_cases h : x < c
    · simpa [h, returnChoice, Binding.conditionalValue] using (sampled x _ (crossingInput_below stride pos h)).symm
    · simp [crossingCounter_of_ge stride pos (Nat.le_of_not_gt h), returnChoice, Binding.conditionalValue, h]

end QSym.Distribution.Atomic
