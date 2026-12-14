import QSym.Binding

/-! An outer branch decides any immediate repetition of its test, even
when the test is partial. If it is undefined, the outer test stays strict. -/
namespace QSym.Binding

theorem conditional_decided {α : Type} (p : Option Bool) (outer inner right : Bool)
    (x y z : Option α) :
    let test := if outer then Value.not p else p
    let arm := conditionalValue (if inner then Value.not p else p) x y
    let chosen := if (outer != inner) == right then x else y
    conditionalValue test (if right then z else arm) (if right then arm else z) =
      conditionalValue test (if right then z else chosen) (if right then chosen else z) := by
  cases p with
  | none => cases outer <;> rfl
  | some b => cases b <;> cases outer <;> cases inner <;> cases right <;> rfl

end QSym.Binding
