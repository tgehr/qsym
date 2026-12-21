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

namespace QSym.Binding

/-- Even a reflexive scalar equality needs its operand to be defined. -/
theorem eqB_self (p : Option Bool) :
    Functions.eqB.apply p p = p.bind (fun _ => some true) := by
  rcases p with _ | _ | _ <;> simp [Function2.apply, Functions.eqB, Value.not]

theorem opposite_le {x y : Option ℝ} (h : Value.le x y = some true) :
    Value.lt y x = some false := by
  cases x <;> cases y <;> simp [Value.lt, Value.le] at *
  assumption

theorem opposite_lt {x y : Option ℝ} (h : Value.lt x y = some true) :
    Value.le y x = some false := by
  cases x <;> cases y <;> simp [Value.lt, Value.le] at *
  assumption

/-- Transport a unit interval through a power of any nonnegative rational
exponent. The lower bound establishes the domain even at the endpoint. -/
theorem unit_power {x e : Option ℝ} (q : ℚ)
    (lo : Value.le (some ((0:ℤ):ℝ)) x = some true)
    (hi : Value.le x (some ((1:ℤ):ℝ)) = some true)
    (he : e = some (q:ℝ)) (hq : 0 ≤ q) :
    Value.le (some ((0:ℤ):ℝ)) (Functions.powerR.apply x e) = some true ∧
    Value.le (Functions.powerR.apply x e) (some ((1:ℤ):ℝ)) = some true := by
  cases x with
  | none => contradiction
  | some x =>
    have l : 0 ≤ x := by simpa [Value.le] using lo
    have u : x ≤ 1 := by simpa [Value.le] using hi
    have t : 0 ≤ (q:ℝ) := by exact_mod_cast hq
    have d : Functions.powerR.domain x q := by
      rcases l.eq_or_lt with h|h
      · exact Or.inr (Or.inl ⟨h.symm,t⟩)
      · exact Or.inl h
    have h : Functions.powerR.apply (some x) e = some (x ^ (q:ℝ)) := by
      simp only [he, Function2.apply, Option.some_bind, if_pos d]
      rfl
    rw [h]
    simpa [Value.le] using And.intro (Real.rpow_nonneg l (q:ℝ)) (Real.rpow_le_one l u t)

end QSym.Binding
