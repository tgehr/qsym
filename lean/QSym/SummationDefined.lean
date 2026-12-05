import QSym.Summation

/-! A finite sum is defined where its bound is, when every term is defined. -/

namespace QSym.Summation
open scoped BigOperators

theorem range_defined {α : Type} [AddCommMonoid α] (g : ℕ → Option α) (n : Option ℕ)
    (hd : ∀ i, Binding.definedValue (g i) = some true) :
    Binding.definedValue (rangeValue (some g) n) = Binding.definedValue n := by
  classical
  cases n with
  | none => rfl
  | some N =>
    have hall : ∀ i ∈ Finset.range N, (g i).isSome := fun i _ => by
      have h := hd i
      simp only [Binding.definedValue, Option.some.injEq] at h
      exact h
    simp only [rangeValue, Option.some_bind, finite, if_pos hall, Binding.definedValue, Option.isSome_some]

end QSym.Summation
