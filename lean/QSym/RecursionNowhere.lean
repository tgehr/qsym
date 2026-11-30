import QSym.Binding

/-! Recursions that can never complete a value. -/
namespace QSym.Recursion

variable {α β : Type}

/-- If the first approximation is undefined at every input, the undefined
function is already a fixed point, hence the least one. No input completes
a value, however far the recursion would explore. -/
theorem fixed_nowhere (p : Program α β β) (f : (α → Option β) → Option (α → Option β))
    (h : ∀ g, f g = some (fun x => p.eval g x)) (first : f (fun _ => none) = some (fun _ => none)) :
    fixedValue (some f) = some (fun _ => none) := by
  classical
  have missing (x : α) : p.eval (fun _ => none) x = none :=
    congrFun (Option.some.inj ((h _).symm.trans first)) x
  have empty (x : α) : ((⊥ : α → Part β) x).toOption = none :=
    Part.toOption_eq_none_iff.mpr (fun h => h.elim)
  have bottom : p.functional ⊥ = ⊥ := by
    funext x
    have e := p.toOption_continuous x (⊥ : α → Part β)
    simp only [empty, missing] at e
    exact (Part.of_toOption _).symm.trans (congrArg Part.ofOption e)
  have least : FixedPoint.least p.functional = ⊥ :=
    le_antisymm (FixedPoint.least_le p.functional bottom.le) bot_le
  rw [fixed_program p f h]
  apply congrArg some
  funext x
  unfold FixedPoint.value
  simpa only [least] using empty x

end QSym.Recursion

namespace QSym.Binding

/-- A term whose definedness reduces to `false` is undefined. With the
definedness of a recursive call reduced through the inferred domain of its
recursion, this replaces a call that would only unfold forever. -/
theorem Reduction.undefined {x : Expr Γ a} (h : Reduction (.defined x) (.scalar (.bool false))) :
    Reduction x (.constant none) := .ofEq (by
  intro ξ ρ
  have e := h.sound ξ ρ
  cases hx : x.eval ξ ρ with
  | none => rfl
  | some v => simp [Expr.eval, QSym.Expr.eval, definedValue, hx] at e)

end QSym.Binding
