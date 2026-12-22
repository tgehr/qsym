import QSym.Binding

/-! Guards observe whether a partial Boolean is true. A reciprocal contributes
a nonzero input test that remains meaningful under higher-order binders. -/
namespace QSym.Binding

theorem guard_holds_value (p : Option Bool) (x : Option α) : guardValue (holdsValue p) x = guardValue p x := by
  rcases p with _ | _ | _ <;> rfl

/-- Guards observe success. Congruence of this weaker relation extends
through conjunction, including when one predicate is undefined. -/
theorem true_same (p : Option Bool) : p = some true ↔ p = some true := Iff.rfl

theorem true_holds (p : Option Bool) : holdsValue p = some true ↔ p = some true := by
  simp [holdsValue]

theorem true_and {a b c d : Option Bool} (h : a = some true ↔ b = some true)
    (k : c = some true ↔ d = some true) :
    Value.and a c = some true ↔ Value.and b d = some true := by
  have both (x y : Option Bool) : Value.and x y = some true ↔ x = some true ∧ y = some true := by
    rcases x with _ | _ | _ <;> simp [Value.and]
  rw [both, both, h, k]

theorem guard_same_true {p q : Option Bool} (h : p = some true ↔ q = some true)
    (x : Option α) : guardValue p x = guardValue q x := by
  simp [guardValue,h]

/-- A guarded function applies as the guard of its application. -/
theorem apply_guard {α β : Type} (p : Option Bool) (f : Option (α → Option β)) (x : Option α) :
    (guardValue p f).bind (fun g => x.bind g) = guardValue p (f.bind (fun g => x.bind g)) := by
  unfold guardValue; split <;> rfl

/-- A function at a guarded argument is the guard of its value there. -/
theorem apply_guarded {α β : Type} (f : Option (α → Option β)) (p : Option Bool) (x : Option α) :
    f.bind (fun g => (guardValue p x).bind g) = guardValue p (f.bind (fun g => x.bind g)) := by
  rcases p with _ | _ | _ <;> rcases f with _ | g <;> rfl

theorem truth_of_holds {p : Option Bool} (h : holdsValue p = some true) : p = some true := by
  rcases p with _ | _ | _ <;> simp_all [holdsValue]

theorem holds_idempotent (p : Option Bool) : holdsValue (holdsValue p) = holdsValue p := by
  rcases p with _ | _ | _ <;> rfl

theorem holds_there {p : Option Bool} (h : p ≠ none) : holdsValue p = p := by
  rcases p with _ | _ | _ <;> first | rfl | exact absurd rfl h

/-- Whether a value is in the domain of a function is there. -/
theorem holds_member_domain {α β : Type} (f : Option (α → Option β)) (x : Option α) (v : α) (hx : x = some v) :
    holdsValue (memberValue (inputDomain f) x) = memberValue (inputDomain f) x := by
  subst hx; exact holds_there (by simp [memberValue, inputDomain])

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

/-- The right side of a conjunction is only read where the left one holds. -/
theorem and_active {p u v : Option Bool} (h : p = some true → u = v) : Value.and p u = Value.and p v := by
  rcases p with _ | _ | _
  · rfl
  · rfl
  · rw [h rfl]

/-- The right side of a disjunction with a negation is only read where the negated test holds. -/
theorem or_active {p u v : Option Bool} (h : p = some true → u = v) : Value.or (Value.not p) u = Value.or (Value.not p) v := by
  rcases p with _ | _ | _
  · rfl
  · rfl
  · rw [h rfl]

/-- The payload of a guard is only read where its test holds. -/
theorem guard_active {α : Type} {p : Option Bool} {u v : Option α} (h : p = some true → u = v) : guardValue p u = guardValue p v := by
  rcases p with _ | _ | _
  · rfl
  · rfl
  · rw [h rfl]

theorem mask_of_true {α : Type} [Zero α] {p : Option Bool} (v : Option α) (h : p = some true) : Value.mask p v = v := by
  subst h; rfl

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

theorem not_not_value (p : Option Bool) : Value.not (Value.not p) = p := by
  rcases p with _ | _ | _ <;> rfl

private theorem le_fails {α : Type} [LinearOrder α] (a b : α) {d : Decidable (a ≤ b)} {e : Decidable (b < a)} :
    (!(@decide (a ≤ b) d)) = @decide (b < a) e := by
  by_cases h : a ≤ b
  · simp [h, not_lt.2 h]
  · simp [h, not_le.1 h]
private theorem lt_fails {α : Type} [LinearOrder α] (a b : α) {d : Decidable (a < b)} {e : Decidable (b ≤ a)} :
    (!(@decide (a < b) d)) = @decide (b ≤ a) e := by
  by_cases h : a < b
  · simp [h, not_le.2 h]
  · simp [h, not_lt.1 h]

/-- An order fails where the opposite one holds, and both are missing where
one of the two values is. -/
theorem not_leR (x y : Option ℝ) : Value.not (Value.le x y) = Value.lt y x := by
  rcases x with _ | x <;> rcases y with _ | y <;> first | rfl | exact congrArg some (le_fails x y)
theorem not_ltR (x y : Option ℝ) : Value.not (Value.lt x y) = Value.le y x := by
  rcases x with _ | x <;> rcases y with _ | y <;> first | rfl | exact congrArg some (lt_fails x y)
theorem not_leN (x y : Option ℕ) : Value.not (Functions.leN.apply x y) = Functions.ltN.apply y x := by
  rcases x with _ | x <;> rcases y with _ | y <;> first | rfl | (simp only [Function2.apply, Functions.leN, Functions.ltN, Option.bind_some, if_true]; exact congrArg some (le_fails x y))
theorem not_ltN (x y : Option ℕ) : Value.not (Functions.ltN.apply x y) = Functions.leN.apply y x := by
  rcases x with _ | x <;> rcases y with _ | y <;> first | rfl | (simp only [Function2.apply, Functions.ltN, Functions.leN, Option.bind_some, if_true]; exact congrArg some (lt_fails x y))
theorem not_leZ (x y : Option ℤ) : Value.not (Functions.leZ.apply x y) = Functions.ltZ.apply y x := by
  rcases x with _ | x <;> rcases y with _ | y <;> first | rfl | (simp only [Function2.apply, Functions.leZ, Functions.ltZ, Option.bind_some, if_true]; exact congrArg some (le_fails x y))
theorem not_ltZ (x y : Option ℤ) : Value.not (Functions.ltZ.apply x y) = Functions.leZ.apply y x := by
  rcases x with _ | x <;> rcases y with _ | y <;> first | rfl | (simp only [Function2.apply, Functions.ltZ, Functions.leZ, Option.bind_some, if_true]; exact congrArg some (lt_fails x y))
theorem not_leQ (x y : Option ℚ) : Value.not (Functions.leQ.apply x y) = Functions.ltQ.apply y x := by
  rcases x with _ | x <;> rcases y with _ | y <;> first | rfl | (simp only [Function2.apply, Functions.leQ, Functions.ltQ, Option.bind_some, if_true]; exact congrArg some (le_fails x y))
theorem not_ltQ (x y : Option ℚ) : Value.not (Functions.ltQ.apply x y) = Functions.leQ.apply y x := by
  rcases x with _ | x <;> rcases y with _ | y <;> first | rfl | (simp only [Function2.apply, Functions.ltQ, Functions.leQ, Option.bind_some, if_true]; exact congrArg some (lt_fails x y))

/-- A mask of a missing term is the one by a test that fails, which is zero,
where its own test does not hold. -/
theorem mask_missing_guard {α : Type} [Zero α] (p : Option Bool) :
    Value.mask p (none : Option α) = guardValue (Value.not p) (Value.mask (some false) none) := by
  rcases p with _ | _ | _ <;> rfl

/-- A mask of a guard is the mask under the guard that its test fails or that
of the guard holds. -/
theorem mask_guard_moved {α : Type} [Zero α] (p q : Option Bool) (v : Option α) :
    Value.mask p (guardValue q v) = guardValue (Value.or (Value.not p) q) (Value.mask p v) := by
  rcases p with _ | _ | _ <;> rfl

/-- A side of a choice is only read where its test holds, or fails. -/
theorem conditional_active_left {α : Type} {p : Option Bool} {u v y : Option α} (h : p = some true → u = v) :
    conditionalValue p u y = conditionalValue p v y := by
  rcases p with _ | _ | _
  · rfl
  · rfl
  · rw [h rfl]

theorem conditional_active_right {α : Type} {p : Option Bool} {x u v : Option α} (h : Value.not p = some true → u = v) :
    conditionalValue p x u = conditionalValue p x v := by
  rcases p with _ | _ | _
  · rfl
  · rw [h rfl]
  · rfl

/-- A mask is there where its test is, and does not hold or its term is there. -/
theorem defined_mask_parts {α : Type} [Zero α] (p : Option Bool) (v : Option α) :
    definedValue (Value.mask p v) = Value.and (definedValue p) (Value.or (Value.not p) (definedValue v)) := by
  rcases p with _ | _ | _ <;> rcases v with _ | v <;> rfl

/-- Two values that a mask does not tell apart are the same where its test
holds. -/
theorem value_active {α : Type} [Zero α] {p : Option Bool} {u v : Option α}
    (h : Value.mask p u = Value.mask p v) (active : p = some true) : u = v := by
  subst active; simpa [Value.mask] using h

/-- So are two tests that a conjunction with it does not tell apart. -/
theorem test_active {p u v : Option Bool}
    (h : Value.and p u = Value.and p v) (active : p = some true) : u = v := by
  subst active; simpa [Value.and] using h

/-- What holds of a value that is missing and of one that is there holds. -/
theorem there_or_missing {α : Type} (o : Option α) {P : Prop} (missing : o = none → P) (there : ∀ x, o = some x → P) : P := by
  rcases o with _ | x
  · exact missing rfl
  · exact there x rfl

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
