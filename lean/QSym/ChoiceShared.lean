import QSym.AffineRecurrence

/-! What the two branches of a choice share: `[p]·(s+x)+[¬p]·(s+y)` is
`s+([p]·x+[¬p]·y)`, and `[p]·(s·x)+[¬p]·(s·y)` is `s·([p]·x+[¬p]·y)`, also
where a branch that is not taken is missing. -/
namespace QSym.Binding.ChoiceShared
variable {α : Type}

theorem sum [AddCommMonoid α] {add : Option α → Option α → Option α} (ha : add = Value.add) {p q : Option Bool}
    (hq : q = Value.not p) {A B s x y : Option α} (hA : A = add s x) (hB : B = add s y) :
    add (Value.mask p A) (Value.mask q B) = add s (add (Value.mask p x) (Value.mask q y)) := by
  subst ha hq hA hB
  rcases p with _ | b
  · cases s <;> rfl
  · cases b <;> cases s <;> cases x <;> cases y <;> simp [Value.mask, Value.not, Value.add]

theorem sumLeft [AddCommMonoid α] {add : Option α → Option α → Option α} (ha : add = Value.add) {p q : Option Bool}
    (hq : q = Value.not p) {A B s y : Option α} (hA : A = s) (hB : B = add s y) :
    add (Value.mask p A) (Value.mask q B) = add s (Value.mask q y) := by
  subst ha hq hA hB
  rcases p with _ | b
  · cases A <;> rfl
  · cases b <;> cases A <;> cases y <;> simp [Value.mask, Value.not, Value.add]

theorem sumRight [AddCommMonoid α] {add : Option α → Option α → Option α} (ha : add = Value.add) {p q : Option Bool}
    (hq : q = Value.not p) {A B s x : Option α} (hA : A = add s x) (hB : B = s) :
    add (Value.mask p A) (Value.mask q B) = add s (Value.mask p x) := by
  subst ha hq hA hB
  rcases p with _ | b
  · cases B <;> rfl
  · cases b <;> cases B <;> cases x <;> simp [Value.mask, Value.not, Value.add]

theorem product [NonUnitalNonAssocSemiring α] {add mul : Option α → Option α → Option α} (ha : add = Value.add) (hm : mul = Value.mul)
    {p q : Option Bool} (hq : q = Value.not p) {A B s x y : Option α} (hA : A = mul s x) (hB : B = mul s y) :
    add (Value.mask p A) (Value.mask q B) = mul s (add (Value.mask p x) (Value.mask q y)) := by
  subst ha hm hq hA hB
  rcases p with _ | b
  · cases s <;> rfl
  · cases b <;> cases s <;> cases x <;> cases y <;> simp [Value.mask, Value.not, Value.add, Value.mul]

/-- Tests against a number and the next one, as n≤4 and 5≤n: each fails where the other holds. -/
theorem nextN {n c d : Option ℕ} (k : ℕ) (hc : c = some k) (hd : d = some (k+1)) :
    Functions.leN.apply d n = Value.not (Functions.leN.apply n c) := by
  subst hc hd; cases n with
  | none => rfl
  | some n => by_cases h : n ≤ k <;> simp [Functions.leN, Function2.apply, Value.not, Nat.succ_le_iff, h, Nat.lt_iff_le_not_le] <;> omega
theorem uptoN {n c d : Option ℕ} (k : ℕ) (hc : c = some k) (hd : d = some (k+1)) :
    Functions.leN.apply n c = Value.not (Functions.leN.apply d n) := by
  subst hc hd; cases n with
  | none => rfl
  | some n => by_cases h : n ≤ k <;> simp [Functions.leN, Function2.apply, Value.not, Nat.succ_le_iff, h, Nat.lt_iff_le_not_le] <;> omega
theorem nextZ {n c d : Option ℤ} (k : ℤ) (hc : c = some k) (hd : d = some (k+1)) :
    Functions.leZ.apply d n = Value.not (Functions.leZ.apply n c) := by
  subst hc hd; cases n with
  | none => rfl
  | some n => by_cases h : n ≤ k <;> simp [Functions.leZ, Function2.apply, Value.not, Int.add_one_le_iff, h] <;> omega
theorem uptoZ {n c d : Option ℤ} (k : ℤ) (hc : c = some k) (hd : d = some (k+1)) :
    Functions.leZ.apply n c = Value.not (Functions.leZ.apply d n) := by
  subst hc hd; cases n with
  | none => rfl
  | some n => by_cases h : n ≤ k <;> simp [Functions.leZ, Function2.apply, Value.not, Int.add_one_le_iff, h] <;> omega

end QSym.Binding.ChoiceShared
