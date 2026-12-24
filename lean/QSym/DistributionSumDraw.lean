import QSym.Binding

/-! A sum over all naturals, or all integers, whose terms call a recursion is the
draw of the number summed, with the weight of its term where that has one, composed
with the values there: the two presentations have the same nodes. -/
namespace QSym.Distribution

theorem sum_test_bind {β : Type} (t : ℕ → Option Bool) (X : ℕ → Option (D β)) :
    sumNatValue (some fun k => Binding.conditionalValue (t k) (X k) zeroValue) =
      bindValue (sumNatValue (some fun k => Binding.conditionalValue (t k) (diracValue (some k)) zeroValue))
        (some X) := by
  change some (Presentation.sum _) = some (Presentation.sum _)
  congr 2
  funext i
  beta_reduce
  by_cases hi : 0 ≤ i
  · rw [if_pos hi, if_pos hi]
    cases ht : t i.toNat with
    | none => rfl
    | some b => cases b <;> rfl
  · rw [if_neg hi, if_neg hi]
    rfl

theorem sum_scaled_bind {β : Type} (t : ℕ → Option Bool) (w : ℕ → Option ℝ) (X : ℕ → Option (D β)) :
    sumNatValue (some fun k => Binding.conditionalValue (t k) (scaleValue (w k) (X k)) zeroValue) =
      bindValue (sumNatValue (some fun k => Binding.conditionalValue (t k) (scaleValue (w k) (diracValue (some k))) zeroValue))
        (some X) := by
  change some (Presentation.sum _) = some (Presentation.sum _)
  congr 2
  funext i
  beta_reduce
  by_cases hi : 0 ≤ i
  · rw [if_pos hi, if_pos hi]
    cases ht : t i.toNat with
    | none => rfl
    | some b =>
      cases b with
      | false => rfl
      | true => cases hw : w i.toNat <;> rfl
  · rw [if_neg hi, if_neg hi]
    rfl

theorem sum_test_bindZ {β : Type} (t : ℤ → Option Bool) (X : ℤ → Option (D β)) :
    sumValue (some fun k => Binding.conditionalValue (t k) (X k) zeroValue) =
      bindValue (sumValue (some fun k => Binding.conditionalValue (t k) (diracValue (some k)) zeroValue))
        (some X) := by
  change some (Presentation.sum _) = some (Presentation.sum _)
  congr 2
  funext i
  beta_reduce
  cases ht : t i with
  | none => rfl
  | some b => cases b <;> rfl

theorem sum_scaled_bindZ {β : Type} (t : ℤ → Option Bool) (w : ℤ → Option ℝ) (X : ℤ → Option (D β)) :
    sumValue (some fun k => Binding.conditionalValue (t k) (scaleValue (w k) (X k)) zeroValue) =
      bindValue (sumValue (some fun k => Binding.conditionalValue (t k) (scaleValue (w k) (diracValue (some k))) zeroValue))
        (some X) := by
  change some (Presentation.sum _) = some (Presentation.sum _)
  congr 2
  funext i
  beta_reduce
  cases ht : t i with
  | none => rfl
  | some b =>
    cases b with
    | false => rfl
    | true => cases hw : w i <;> rfl

/-- Without a test, by computation. -/
example {β : Type} (w : ℕ → Option ℝ) (X : ℕ → Option (D β)) :
    sumNatValue (some fun k => scaleValue (w k) (X k)) =
      bindValue (sumNatValue (some fun k => scaleValue (w k) (diracValue (some k)))) (some X) :=
  sum_scaled_bind (fun _ => some true) w X

end QSym.Distribution
