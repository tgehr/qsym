import QSym.Binding

/-! A condition inside a function that the condition around the function implies. -/

noncomputable section
namespace QSym.GuardInside

variable {β : Type} {c d e : Option Bool}

private theorem told (h : Value.or (Value.not c) d = some true) (hc : c = some true) : d = some true := by
  subst hc; cases d <;> simp_all [Value.or, Value.not]

theorem whole (h : Value.or (Value.not c) d = some true) (hc : c = some true) (x : Option β) : Binding.guardValue d x = x := by
  rw [told h hc]; rfl

theorem first (h : Value.or (Value.not c) d = some true) (hc : c = some true) (x : Option β) :
    Binding.guardValue (Value.and d e) x = Binding.guardValue e x := by
  rw [told h hc]; cases e <;> rfl

theorem second (h : Value.or (Value.not c) d = some true) (hc : c = some true) (x : Option β) :
    Binding.guardValue (Value.and e d) x = Binding.guardValue e x := by
  rw [told h hc]; cases e with
  | none => rfl
  | some e => cases e <;> rfl

end QSym.GuardInside
