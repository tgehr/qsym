import QSym.Binding

/-! A natural less a literal is defined where the natural is defined and the
literal does not exceed it: the test written through the bound, as the kernel
tests of a draw read it where they open the argument. -/

namespace QSym.Binding

theorem defined_sub_literal (a : Option ℕ) {b : Option ℕ} {k : ℕ} (hb : b = some k) :
    definedValue (Functions.subN.apply a b) = Value.and (definedValue a) (Functions.leN.apply b a) := by
  subst hb
  cases a with
  | none => simp [Function2.apply, Functions.subN, Functions.leN, definedValue, Value.and]
  | some v =>
    by_cases h : k ≤ v <;> simp [Function2.apply, Functions.subN, Functions.leN, definedValue, Value.and, h]

end QSym.Binding
