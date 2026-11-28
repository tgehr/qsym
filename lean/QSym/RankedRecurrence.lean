import QSym.Binding
import QSym.Recursion

noncomputable section
namespace QSym.Recursion

/-- A source row can be evaluated using the proposed value at smaller
indices whenever its source-checkable predicate succeeds. -/
def RankedRow (candidate : Option ℝ) (step : (ℕ → Option ℝ) → ℕ → Option ℝ)
    (test : ℕ → Option Bool) (value : ℕ → Option ℝ) : Prop :=
  ∀ n k, (∀ j, j < n → k j = candidate) → test n = some true → step k n = value n

namespace RankedRow
variable {c : Option ℝ} {a b : (ℕ → Option ℝ) → ℕ → Option ℝ}
  {p q : ℕ → Option Bool} {u v : ℕ → Option ℝ}

theorem constant (f : ℕ → Option ℝ) : RankedRow c (fun _ => f) (fun _ => some true) f :=
  fun _ _ _ _ => rfl

theorem sub (c : Option ℝ) (s : ℕ) (pos : 0 < s) :
    RankedRow c (fun k n => (Functions.subN.apply (some n) (some s)).bind k)
      (fun n => Binding.definedValue (Functions.subN.apply (some n) (some s))) (fun _ => c) := by
  intro n k ih h
  by_cases fits : s ≤ n
  · simpa [Functions.subN, Function2.apply, fits] using ih (n-s) (by omega)
  · simp [Functions.subN, Function2.apply, fits, Binding.definedValue] at h

private theorem both {a b : Option Bool} (h : Value.and a b = some true) : a = some true ∧ b = some true := by
  cases a with
  | none => cases h
  | some v => cases v <;> simp_all [Value.and]

theorem binary (f : Option ℝ → Option ℝ → Option ℝ) (left : RankedRow c a p u) (right : RankedRow c b q v) :
    RankedRow c (fun k n => f (a k n) (b k n)) (fun n => Value.and (p n) (q n)) (fun n => f (u n) (v n)) :=
  fun n k ih h => congrArg₂ f (left n k ih (both h).1) (right n k ih (both h).2)

theorem expect (row : RankedRow c a p u) :
    RankedRow c a (fun n => Value.and (p n) (Value.not (Value.nonzero
      (Value.add (u n) (Value.mul (some ((-1 : ℤ) : ℝ)) c))))) (fun _ => c) := by
  intro n k ih h
  obtain ⟨ok, eq⟩ := both h
  rw [row n k ih ok]
  cases hc : c <;> cases hu : u n <;>
    simp_all [Value.not, Value.nonzero, Value.add, Value.mul, ← sub_eq_add_neg, sub_eq_zero]

/-- A captured terminal may itself be missing. Compare its full optional
value with the row at the proposed continuation. -/
theorem expectPartial (row : RankedRow c a p u) :
    RankedRow c a (fun n => Value.and (p n) (Binding.conditionalValue (Binding.definedValue c)
      (Value.not (Value.nonzero (Value.add (u n) (Value.mul (some ((-1 : ℤ) : ℝ)) c))))
      (Value.not (Binding.definedValue (u n))))) (fun _ => c) := by
  intro n k ih h
  obtain ⟨ok, eq⟩ := both h
  rw [row n k ih ok]
  cases hc : c <;> cases hu : u n <;>
    simp_all [Binding.conditionalValue, Binding.definedValue, Value.not, Value.nonzero,
      Value.add, Value.mul, ← sub_eq_add_neg, sub_eq_zero]

/-- Only the selected branch has to meet its recurrence obligations. -/
theorem select (test : ℕ → Option Bool) (yes : RankedRow c a p (fun _ => c)) (no : RankedRow c b q (fun _ => c)) :
    RankedRow c (fun k n => Binding.conditionalValue (test n) (a k n) (b k n))
      (fun n => Binding.conditionalValue (test n) (p n) (q n)) (fun _ => c) := by
  intro n k ih h
  cases ht : test n with
  | none => simp [Binding.conditionalValue, ht] at h
  | some t =>
    cases t
    · simpa [Binding.conditionalValue, ht] using no n k ih (by simpa [Binding.conditionalValue, ht] using h)
    · simpa [Binding.conditionalValue, ht] using yes n k ih (by simpa [Binding.conditionalValue, ht] using h)

theorem masks (reverse : Bool) (test : ℕ → Option Bool)
    (yes : RankedRow c a p (fun _ => c)) (no : RankedRow c b q (fun _ => c)) :
    RankedRow c (fun k n =>
      let l := Value.mask (test n) (a k n)
      let r := Value.mask (Value.not (test n)) (b k n)
      if reverse then Value.add r l else Value.add l r)
      (fun n => Binding.conditionalValue (test n) (p n) (q n)) (fun _ => c) := by
  intro n k ih h
  have chosen := select test yes no n k ih h
  change Binding.conditionalValue (test n) (a k n) (b k n) = c at chosen
  rw [Binding.conditional_numeric Value.add rfl] at chosen
  cases reverse
  · exact chosen
  · have comm (x y : Option ℝ) : Value.add x y = Value.add y x := by
      cases x <;> cases y <;> simp [Value.add, add_comm]
    exact (comm _ _).trans chosen

theorem solution (p : Program ℕ ℝ ℝ) (g : Option (ℕ → Option ℝ)) (source : g = some (FixedPoint.value p.functional))
    {step : (ℕ → Option ℝ) → ℕ → Option ℝ} (body : ∀ k, some (step k) = some (fun n => p.eval k n))
    (c : Option ℝ) {test : ℕ → Option Bool} (row : RankedRow c step test (fun _ => c))
    (checked : some test = some (fun _ => some true)) : g = some (fun _ => c) := by
  rw [source]
  apply congrArg some
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [← p.unfold n, ← congrFun (Option.some.inj (body _)) n]
    exact row n _ ih (congrFun (Option.some.inj checked) n)

end RankedRow
end QSym.Recursion
