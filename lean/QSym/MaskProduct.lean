import QSym.Distribution
import QSym.SummationNaturalTails

namespace QSym.Distribution

/-- Move a factor into an indicator only when the factor is defined
everywhere. Strict multiplication still checks it outside the support. -/
theorem masked_product (right : Bool) (p : ℝ → Option Bool) (w f : ℝ → Option ℝ)
    (hf : ∀ x, Value.Defined (f x)) :
    massValue (weightValue (some (fun x =>
      if right then Value.mul (f x) (Value.mask (p x) (w x))
      else Value.mul (Value.mask (p x) (w x)) (f x))) lebesgueValue) =
    massValue (weightValue (some (fun x =>
      Value.mask (p x) (Value.mul (w x) (f x)))) lebesgueValue) := by
  apply congrArg massValue
  apply congrArg (fun v => weightValue (some v) lebesgueValue)
  funext x
  obtain ⟨v, hv⟩ := hf x
  rw [hv]
  cases right <;> rcases p x with _ | _ | _ <;> cases w x <;>
    simp [Value.mask, Value.mul, mul_comm]

end QSym.Distribution

namespace QSym.Summation

/-- No assumption about the value at zero, or even convergence of the
tail. Reindexing preserves both definedness and the sum. -/
theorem tail_nonzero {α : Type} [AddCommMonoid α] [TopologicalSpace α] [T2Space α]
    (weight : α → ℝ) (hw : weight 0 = 0) (f : Option ℕ → Option α) :
    value weight (some (fun i => Value.mask (Functions.nonzeroN.apply (some i)) (f (some i)))) =
      value weight (some (fun i => f (Functions.addN.apply (some i) (some 1)))) := by
  have ha (i : ℕ) : Functions.addN.apply (some i) (some 1) = some (i+1) := by
    simp [Functions.addN, Function2.apply]
  simp only [ha]
  refine Eq.trans ?_ (tail_nat weight hw (fun i => f (some i)) 1)
  congr 2
  funext i
  cases i <;> simp [Functions.nonzeroN, Function1.apply, Value.mask]

end QSym.Summation
