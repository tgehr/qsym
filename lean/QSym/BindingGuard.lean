import QSym.Binding

/-! Guards observe whether a partial Boolean is true. A reciprocal contributes
a nonzero input test that remains meaningful under higher-order binders. -/
namespace QSym.Binding

theorem guard_holds_value (p : Option Bool) (x : Option α) : guardValue (holdsValue p) x = guardValue p x := by
  rcases p with _ | _ | _ <;> rfl

/-- A guarded function applies as the guard of its application. -/
theorem apply_guard {α β : Type} (p : Option Bool) (f : Option (α → Option β)) (x : Option α) :
    (guardValue p f).bind (fun g => x.bind g) = guardValue p (f.bind (fun g => x.bind g)) := by
  unfold guardValue; split <;> rfl

theorem truth_of_holds {p : Option Bool} (h : holdsValue p = some true) : p = some true := by
  rcases p with _ | _ | _ <;> simp_all [holdsValue]

theorem holds_idempotent (p : Option Bool) : holdsValue (holdsValue p) = holdsValue p := by
  rcases p with _ | _ | _ <;> rfl

theorem holds_defined_value (x : Option α) : holdsValue (definedValue x) = definedValue x := by
  cases x <;> rfl

theorem defined_reciprocal [Zero α] [Inv α] (x : Option α) :
    definedValue (Value.inv x) = holdsValue (Value.nonzero x) := by
  rcases x with _ | x
  · rfl
  · by_cases hx : x = 0 <;> simp [definedValue, holdsValue, Value.inv, Value.nonzero, hx]

theorem defined_reciprocal_rat (x : Option ℚ) :
    definedValue (Functions.invQ.apply x) = holdsValue (Functions.nonzeroQ.apply x) := by
  rcases x with _ | x
  · rfl
  · by_cases hx : x = 0 <;> simp [definedValue, holdsValue, Functions.invQ, Functions.nonzeroQ, Function1.apply, hx]

def FalseWhen (p q : Option Bool) : Prop := p = some false → q = some false

theorem FalseWhen.self (p : Option Bool) : FalseWhen p p := fun h => h

theorem FalseWhen.andLeft {p q : Option Bool} (r : Option Bool) (h : FalseWhen p q) :
    FalseWhen p (Value.and q r) := fun hp => by simp [h hp,Value.and]

def ZeroWhenFalse {α : Type} [Zero α] (p : Option Bool) (u : Option α) : Prop := p = some false → u = some 0

theorem ZeroWhenFalse.mask {α : Type} [Zero α] {p q : Option Bool} (v : Option α) (h : FalseWhen p q) :
    ZeroWhenFalse p (Value.mask q v) := fun hp => by simp [h hp,Value.mask]

private theorem ZeroWhenFalse.map {α β : Type} [Zero α] [Zero β] {p : Option Bool} {u : Option α}
    (f : Option α → Option β) (zero : f (some 0) = some 0) (h : ZeroWhenFalse p u) :
    ZeroWhenFalse p (f u) := fun hp => (congrArg f (h hp)).trans zero

theorem ZeroWhenFalse.castNZ {p : Option Bool} {u : Option ℕ} (h : ZeroWhenFalse p u) :
    ZeroWhenFalse p (Functions.castNZ.apply u) := h.map _ (by simp [Function1.apply,Functions.castNZ])
theorem ZeroWhenFalse.castZQ {p : Option Bool} {u : Option ℤ} (h : ZeroWhenFalse p u) :
    ZeroWhenFalse p (Functions.castZQ.apply u) := h.map _ (by simp [Function1.apply,Functions.castZQ])
theorem ZeroWhenFalse.castQR {p : Option Bool} {u : Option ℚ} (h : ZeroWhenFalse p u) :
    ZeroWhenFalse p (Functions.castQR.apply u) := h.map _ (by simp [Function1.apply,Functions.castQR])
theorem ZeroWhenFalse.castRC {p : Option Bool} {u : Option ℝ} (h : ZeroWhenFalse p u) :
    ZeroWhenFalse p (Functions.castRC.apply u) := h.map _ (by simp [Function1.apply,Functions.castRC])

theorem ZeroWhenFalse.add {α : Type} [AddZeroClass α] {p : Option Bool} {u v : Option α}
    (l : ZeroWhenFalse p u) (r : ZeroWhenFalse p v) : ZeroWhenFalse p (Value.add u v) :=
  fun hp => by simp [l hp,r hp,Value.add]

/-- A masked missing term absorbs a summand that is zero wherever the mask is false. -/
theorem mask_missing_absorb {α : Type} [AddZeroClass α] (add : Option α → Option α → Option α)
    (op : add = Value.add) (p : Option Bool) (v : Option α) (missingFirst : Bool) (off : ZeroWhenFalse p v) :
    let missing := Value.mask p (none : Option α)
    (if missingFirst then add missing v else add v missing) = missing := by
  subst add
  cases p with
  | none => cases missingFirst <;> cases v <;> rfl
  | some b =>
    cases b with
    | false => rw [off rfl]; cases missingFirst <;> simp [Value.mask,Value.add]
    | true => cases missingFirst <;> cases v <;> rfl

/-- A mask under a guard that rules it out is zero under that guard,
`guard(c=0,[c≠0]·x)`: where the guard holds the mask does not, whatever is
under it. The evidence is the mask of the two conditions together around the
literal one, which is the literal zero. -/
theorem guard_mask_refuted {g m : Option Bool} {v e o z : Option ℝ}
    (he : e = some 1) (ho : o = some 0) (hz : z = some 0)
    (h : Value.mask (Value.and g m) e = o) :
    guardValue g (Value.mask m v) = guardValue g z := by
  subst he ho hz
  rcases g with _ | _ | _
  · rfl
  · rfl
  · rcases m with _ | _ | _
    · exact absurd h (by simp [Value.and, Value.mask])
    · rfl
    · exact absurd h (by simp [Value.and, Value.mask])

/-- A strict operation of two values with the same guard is the guard of the
operation. -/
theorem guard_binary_same {α β γ : Type} (f : Option α → Option β → Option γ)
    (hl : ∀ y, f none y = none) (p : Option Bool) (x : Option α) (y : Option β) :
    f (guardValue p x) (guardValue p y) = guardValue p (f x y) := by
  cases p with
  | none => exact hl _
  | some b =>
    cases b with
    | false => exact hl _
    | true => rfl

/-- An operation strict in its left operand, with a guarded left operand. -/
theorem guard_binary_left {α β γ : Type} (f : Option α → Option β → Option γ)
    (hl : ∀ y, f none y = none) (p : Option Bool) (x : Option α) (y : Option β) :
    f (guardValue p x) y = guardValue p (f x y) := by
  cases p with
  | none => exact hl _
  | some b =>
    cases b with
    | false => exact hl _
    | true => rfl

/-- An operation strict in its right operand, with a guarded right operand. -/
theorem guard_binary_right {α β γ : Type} (f : Option α → Option β → Option γ)
    (hr : ∀ x, f x none = none) (p : Option Bool) (x : Option α) (y : Option β) :
    f x (guardValue p y) = guardValue p (f x y) := by
  cases p with
  | none => exact hr _
  | some b =>
    cases b with
    | false => exact hr _
    | true => rfl

end QSym.Binding
