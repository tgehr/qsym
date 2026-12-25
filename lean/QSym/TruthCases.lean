import QSym.Binding

/-! Functions of a truth value that agree at both of them. -/

namespace QSym.Binding

theorem truth_cases {α : Type} {f g : Bool → Option α} (yes : f true = g true) (no : f false = g false) :
    ∀ b, f b = g b
  | true => yes
  | false => no

end QSym.Binding
