import QSym.Binding

/-!
Guards deep in the payload of a mask.

A mask whose test entails the test of a guard under operations in its
payload can drop that guard: where the mask is active the guard holds, and
elsewhere the mask is zero whatever its payload is.
-/

namespace QSym.Binding

/-- Where the test of a mask holds and entails a test at each input, that
test holds. -/
theorem implied_at {α : Type} (p q : α → Option Bool)
    (h : some (fun x => Value.or (Value.not (p x)) (q x)) = some (fun _ : α => some true)) (x : α)
    (active : p x = some true) : q x = some true := by
  simpa [active, Value.not, Value.or] using congrFun (Option.some.inj h) x

end QSym.Binding
