import QSym.Binding

/-! A choice between two functions by a test that is there, as the function of
the choices between their values. -/
namespace QSym.Binding.ChoiceFunction

theorem pointwise {A B : Type} {p : Option Bool} (h : definedValue p = some true) (f g : A → Option B) :
    conditionalValue p (some f) (some g) = some (fun x => conditionalValue p (f x) (g x)) := by
  rcases p with _ | _ | _
  · exact absurd h (by simp [definedValue])
  · rfl
  · rfl

end QSym.Binding.ChoiceFunction
