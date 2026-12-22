import QSym.Tensor

/-! Sums and products of tuples and matrices of literal sizes, component by
component, as a recursion that reads its values through them is solved. -/

namespace QSym.Recursion

/-- What holds where the first operand is missing, where the second one is, and
at any two that are there holds of all operands. -/
theorem tensor_cases {α β : Type} {P : Option α → Option β → Prop} (first : ∀ y, P none y)
    (second : ∀ a, P (some a) none) (both : ∀ a b, P (some a) (some b)) : ∀ x y, P x y
  | none, y => first y
  | some a, none => second a
  | some a, some b => both a b

end QSym.Recursion
