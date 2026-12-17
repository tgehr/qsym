import QSym.Binding

/-!
Guards deep in the payload of a mask.

A mask whose test entails the test of a guard under operations in its
payload can drop that guard: where the mask is active the guard holds, and
elsewhere the mask is zero whatever its payload is.
-/

namespace QSym.Binding

/-- A proved, defined implication suffices even if the payload of the guard
is undefined. The latter is read only after the mask has selected it. -/
theorem implied_true (p q : Option Bool) (h : Value.or (Value.not p) q = some true)
    (active : p = some true) : q = some true := by
  simpa [active, Value.not, Value.or] using h

/-- Where the test of a mask holds and entails a test at each input, that
test holds. -/
theorem implied_at {α : Type} (p q : α → Option Bool)
    (h : some (fun x => Value.or (Value.not (p x)) (q x)) = some (fun _ : α => some true)) (x : α)
    (active : p x = some true) : q x = some true := by
  exact implied_true _ _ (congrFun (Option.some.inj h) x) active

/-- A fact under the selected arm can be used underneath any binder,
provided the lifted predicate denotes exactly the same test. -/
theorem conditional_active {α : Type} (p : Option Bool) (u v w : Option α)
    (h : Value.UnderMask p u v) :
    conditionalValue p u w = conditionalValue p v w := by
  rcases p with _ | _ | _
  · rfl
  · rfl
  · exact h rfl

theorem selected_true {α : Type} {p : Option Bool} (u v : Option α)
    (active : p = some true) : conditionalValue p u v = u := by
  subst p
  rfl

theorem selected_false {α : Type} {p q : Option Bool} (u v : Option α)
    (active : p = some true) (opposite : Value.not p = q) :
    conditionalValue q u v = v := by
  subst q
  subst p
  rfl

end QSym.Binding
