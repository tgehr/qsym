import QSym.AffineRecurrence

/-! The rows of a recursion as a choice by one test: what each part of a sum is
where the test holds, and where it does not. -/

namespace QSym.Recursion.Branches
variable {α : Type} {p q r : Option Bool} {c : Bool} {x y s t : Option α}

theorem twice (p : Option Bool) : Value.not (Value.not p) = p := by
  cases p with
  | none => rfl
  | some p => cases p <;> rfl

theorem same (x : Option α) : p = some c → x = x := fun _ => rfl
theorem both (add : Option α → Option α → Option α) (hx : p = some c → x = s) (hy : p = some c → y = t) : p = some c → add x y = add s t :=
  fun h => by rw [hx h, hy h]

section
variable [Zero α]

/-- Parts with the test itself, and with the one that is its negation. -/
theorem held (e : q = p) (x : Option α) : p = some true → Value.mask q x = x := fun h => by subst e h; rfl
theorem dropped (e : q = p) (x : Option α) : p = some false → Value.mask q x = some 0 := fun h => by subst e h; rfl
theorem missing (e : q = p) (x : Option α) : p = none → Value.mask q x = none := fun h => by subst e h; rfl
theorem held_not (e : q = Value.not p) (x : Option α) : p = some false → Value.mask q x = x := fun h => by subst e h; rfl
theorem dropped_not (e : q = Value.not p) (x : Option α) : p = some true → Value.mask q x = some 0 := fun h => by subst e h; rfl
end

variable [AddZeroClass α] {add : Option α → Option α → Option α} {zero b : Option α}

theorem first (ha : add = Value.add) (hx : p = some c → x = s) (hy : p = some c → y = some 0) : p = some c → add x y = s :=
  fun h => by rw [hx h, hy h, ha, Value.add_zero_right]
theorem second (ha : add = Value.add) (hx : p = some c → x = some 0) (hy : p = some c → y = t) : p = some c → add x y = t :=
  fun h => by rw [hx h, hy h, ha, Value.add_zero_left]
theorem missing_first (ha : add = Value.add) (y : Option α) (hx : p = none → x = none) : p = none → add x y = none :=
  fun h => by rw [hx h, ha]; rfl
theorem missing_second (ha : add = Value.add) (x : Option α) (hy : p = none → y = none) : p = none → add x y = none :=
  fun h => by rw [hy h, ha]; cases x <;> rfl

/-- The choice, by a test that does not hold where `p` does. -/
theorem chosen (ha : add = Value.add) (hs : p = some true → x = s) (hb : p = some false → x = b) (hn : p = none → x = none) :
    x = add (Value.mask (Value.not p) b) (Value.mask (Value.not (Value.not p)) s) := by
  subst ha
  cases p with
  | none => rw [hn rfl]; rfl
  | some p =>
    cases p with
    | false => rw [hb rfl]; exact (Value.add_zero_right b).symm
    | true => rw [hs rfl]; exact (Value.add_zero_left s).symm

theorem chosen_not (ha : add = Value.add) (hs : Value.not q = some true → x = s) (hb : Value.not q = some false → x = b) (hn : Value.not q = none → x = none) :
    x = add (Value.mask q b) (Value.mask (Value.not q) s) := by
  subst ha
  cases q with
  | none => rw [hn rfl]; rfl
  | some q =>
    cases q with
    | false => rw [hs rfl]; exact (Value.add_zero_left s).symm
    | true => rw [hb rfl]; exact (Value.add_zero_right b).symm

end QSym.Recursion.Branches
