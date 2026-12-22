import QSym.RecursionThreshold
import QSym.Tensor

/-! A tuple of choices on one test is the choice of the tuples on it: the
components that do not test are themselves on both sides. -/

namespace QSym.Recursion

variable {α β : Type}

/-- A value that is `y` where a test holds and `n` where it does not. -/
structure Choice (t : Option Bool) (c y n : Option α) : Prop where
  yes : t = some true → c = y
  no : t = some false → c = n

theorem not_not_test (p : Option Bool) : p = Value.not (Value.not p) := by
  cases p with
  | none => rfl
  | some b => cases b <;> rfl

/-- A natural is nonzero where its integer is. -/
theorem nonzero_cast (x : Option ℕ) : Functions.nonzeroN.apply x = Functions.nonzeroZ.apply (Functions.castNZ.apply x) := by
  cases x <;> simp [Function1.apply, Functions.nonzeroN, Functions.nonzeroZ, Functions.castNZ]

theorem choice_same (t : Option Bool) (c : Option α) : Choice t c c c := ⟨fun _ => rfl, fun _ => rfl⟩

theorem choice_if {t t' : Option Bool} (h : t' = t) (y n : Option α) :
    Choice t (Binding.conditionalValue t' y n) y n := by
  subst h; exact ⟨fun h => by rw [h]; rfl, fun h => by rw [h]; rfl⟩

theorem choice_if_not {t t' : Option Bool} (h : t' = Value.not t) (y n : Option α) :
    Choice t (Binding.conditionalValue t' n y) y n := by
  subst h; exact ⟨fun h => by rw [h]; rfl, fun h => by rw [h]; rfl⟩

theorem choice_masks [AddZeroClass α] {add : Option α → Option α → Option α} (ha : add = Value.add)
    {t t' t'' : Option Bool} (h : t' = t) (h' : t'' = Value.not t) (y n : Option α) :
    Choice t (add (Value.mask t' y) (Value.mask t'' n)) y n := by
  subst h h'
  exact ⟨known_expr_low ha _ y n, known_expr_high ha _ y n⟩

theorem choice_masks_swap [AddZeroClass α] {add : Option α → Option α → Option α} (ha : add = Value.add)
    {t t' t'' : Option Bool} (h : t' = Value.not t) (h' : t'' = t) (y n : Option α) :
    Choice t (add (Value.mask t' n) (Value.mask t'' y)) y n := by
  subst ha h h'
  constructor
  · intro h; subst h; cases y <;> simp [Value.mask, Value.not, Value.add]
  · intro h; subst h; cases n <;> simp [Value.mask, Value.not, Value.add]

/-- One mask is zero where its test does not hold. -/
theorem choice_mask [Zero α] {t t' : Option Bool} (h : t' = t) (y : Option α) {z : Option α} (hz : z = some 0) :
    Choice t (Value.mask t' y) y z := by
  subst h hz; exact ⟨fun h => by rw [h]; rfl, fun h => by rw [h]; rfl⟩

theorem choice_mask_not [Zero α] {t t' : Option Bool} (h : t' = Value.not t) (n : Option α) {z : Option α} (hz : z = some 0) :
    Choice t (Value.mask t' n) z n := by
  subst h hz; exact ⟨fun h => by rw [h]; rfl, fun h => by rw [h]; rfl⟩

theorem choice_cons {k : ℕ} {t : Option Bool} {c y n : Option α} {cs ys ns : Option (Fin k → α)}
    (h : Choice t c y n) (hs : Choice t cs ys ns) :
    Choice t (Tensor.consValue c cs) (Tensor.consValue y ys) (Tensor.consValue n ns) :=
  ⟨fun e => by rw [h.yes e, hs.yes e], fun e => by rw [h.no e, hs.no e]⟩

theorem choice_pair {t : Option Bool} {c y n : Option α} {cs ys ns : Option β}
    (h : Choice t c y n) (hs : Choice t cs ys ns) :
    Choice t (Tensor.pairValue c cs) (Tensor.pairValue y ys) (Tensor.pairValue n ns) :=
  ⟨fun e => by rw [h.yes e, hs.yes e], fun e => by rw [h.no e, hs.no e]⟩

theorem missing_if {t t' : Option Bool} (h : t' = t) (y n : Option α) :
    t = none → Binding.conditionalValue t' y n = none := by
  subst h; intro h; rw [h]; rfl

theorem missing_if_not {t t' : Option Bool} (h : t' = Value.not t) (y n : Option α) :
    t = none → Binding.conditionalValue t' y n = none := by
  subst h; intro h; rw [h]; rfl

theorem missing_masks [AddZeroClass α] {add : Option α → Option α → Option α} (ha : add = Value.add)
    {t t' : Option Bool} (h : t' = t) (y c : Option α) : t = none → add (Value.mask t' y) c = none := by
  subst ha h; intro h; subst h; rfl

theorem missing_masks_not [AddZeroClass α] {add : Option α → Option α → Option α} (ha : add = Value.add)
    {t t' : Option Bool} (h : t' = Value.not t) (y c : Option α) : t = none → add (Value.mask t' y) c = none := by
  subst ha h; intro h; subst h; rfl

theorem missing_mask [Zero α] {t t' : Option Bool} (h : t' = t) (y : Option α) : t = none → Value.mask t' y = none := by
  subst h; intro h; subst h; rfl

theorem missing_mask_not [Zero α] {t t' : Option Bool} (h : t' = Value.not t) (y : Option α) :
    t = none → Value.mask t' y = none := by
  subst h; intro h; subst h; rfl

theorem missing_cons {k : ℕ} {t : Option Bool} {c : Option α} (cs : Option (Fin k → α)) (h : t = none → c = none) :
    t = none → Tensor.consValue c cs = none := fun e => by rw [h e]; rfl

theorem missing_cons_rest {k : ℕ} {t : Option Bool} (c : Option α) {cs : Option (Fin k → α)} (h : t = none → cs = none) :
    t = none → Tensor.consValue c cs = none := fun e => by rw [h e]; cases c <;> rfl

theorem missing_pair {t : Option Bool} {c : Option α} (cs : Option β) (h : t = none → c = none) :
    t = none → Tensor.pairValue c cs = none := fun e => by rw [h e]; rfl

theorem missing_pair_rest {t : Option Bool} (c : Option α) {cs : Option β} (h : t = none → cs = none) :
    t = none → Tensor.pairValue c cs = none := fun e => by rw [h e]; cases c <;> rfl

/-- Such a value, missing where the test is, is the choice. -/
theorem choice_conditional {t : Option Bool} {c y n : Option α} (h : Choice t c y n) (hs : t = none → c = none) :
    c = Binding.conditionalValue t y n := by
  cases t with
  | none => rw [hs rfl]; rfl
  | some b => cases b
              · exact h.no rfl
              · exact h.yes rfl

end QSym.Recursion
