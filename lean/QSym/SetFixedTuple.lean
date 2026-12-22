import QSym.SetFixed
import QSym.Tensor

/-! The domains of rows that are tuples: a tuple is there where its components
are, a component where its tuple is, and a choice where the chosen one is. -/

namespace QSym.SetFixed

theorem defined_pair {α β : Type} (a : Option α) (b : Option β) :
    Value.Defined (Tensor.pairValue a b) ↔ Value.Defined a ∧ Value.Defined b := by
  cases a <;> cases b <;> simp [Tensor.pairValue, Value.Defined]

theorem defined_pair_last {α : Type} (a : Option α) :
    Value.Defined (Tensor.pairValue a (some ())) ↔ Value.Defined a := by
  cases a <;> simp [Tensor.pairValue, Value.Defined]

theorem defined_cons {α : Type} {n : ℕ} (a : Option α) (b : Option (Fin n → α)) :
    Value.Defined (Tensor.consValue a b) ↔ Value.Defined a ∧ Value.Defined b := by
  cases a <;> cases b <;> simp [Tensor.consValue, Value.Defined]

theorem defined_cons_last {α : Type} (a : Option α) :
    Value.Defined (Tensor.consValue a Tensor.nilValue) ↔ Value.Defined a := by
  cases a <;> simp [Tensor.consValue, Tensor.nilValue, Value.Defined]

theorem defined_first {α β : Type} (a : Option (α × β)) : Value.Defined (a.map Prod.fst) ↔ Value.Defined a := by
  cases a <;> simp [Value.Defined]

theorem defined_rest {α β : Type} (a : Option (α × β)) : Value.Defined (a.map Prod.snd) ↔ Value.Defined a := by
  cases a <;> simp [Value.Defined]

theorem defined_get {α : Type} {n : ℕ} (a : Option (Fin n → α)) {i : Option ℕ} {k : ℕ} (hi : i = some k) (hk : k < n) :
    Value.Defined (Tensor.getValue a i) ↔ Value.Defined a := by
  subst hi
  cases a <;> simp [Tensor.getValue, Value.Defined, hk]

theorem defined_choice {α : Type} (p : Option Bool) (a b : Option α) :
    Value.Defined (Binding.conditionalValue p a b) ↔
      (p = some true ∧ Value.Defined a) ∨ (p = some false ∧ Value.Defined b) := by
  cases p with
  | none => simp [Binding.conditionalValue, Value.Defined]
  | some p => cases p <;> simp [Binding.conditionalValue]

end QSym.SetFixed
