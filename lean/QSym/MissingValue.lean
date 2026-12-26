import QSym.OpenValue

/-! Operations that have no value: the inverse of zero, the logarithm of a
number that is not positive, a guard that fails, and all that needs one. -/
noncomputable section
namespace QSym.RealTerm
open AlgebraCertificate (Monomial)

/-- An atom is a factor of every part. -/
def Term.carries (i : ℕ) (t : Term) : Bool := match t.poly with
  | some p => p.all fun x => x.1.any fun y => decide (y.1 = 2 * i) && decide (0 < y.2)
  | none => false

/-- An expression is zero with one of its factors. -/
theorem vanishes [Values] (xs : List ℝ) (i : ℕ) (h : atomAt xs i = 0) (t : Term) (c : t.carries i = true) : t.denote xs = 0 := by
  have v : variableAt xs (2 * i) = 0 := by simp [variableAt, h]
  have product : ∀ m : Monomial, (m.any fun y => decide (y.1 = 2 * i) && decide (0 < y.2)) = true → monomialValue (variableAt xs) m = 0 := fun m => by
    induction m with
    | nil => exact fun h => absurd h Bool.false_ne_true
    | cons y m ih =>
      intro h
      show variableAt xs y.1 ^ y.2 * monomialValue (variableAt xs) m = 0
      rcases Bool.or_eq_true_iff.1 h with h | h
      · obtain ⟨e, n⟩ := Bool.and_eq_true_iff.1 h
        rw [of_decide_eq_true e, v, zero_pow (of_decide_eq_true n).ne', zero_mul]
      · rw [ih h, mul_zero]
  have sum : ∀ p : Poly, (p.all fun x => x.1.any fun y => decide (y.1 = 2 * i) && decide (0 < y.2)) = true → value (variableAt xs) p = 0 := fun p => by
    induction p with
    | nil => exact fun _ => rfl
    | cons x p ih =>
      intro h
      obtain ⟨h, h'⟩ := Bool.and_eq_true_iff.1 h
      show x.2 * monomialValue (variableAt xs) x.1 + value (variableAt xs) p = 0
      rw [product x.1 h, ih h', mul_zero, add_zero]
  unfold Term.carries at c
  split at c
  · rename_i p hp
    rw [poly_value xs t hp]; exact sum p c
  · cases c
#qsym_check_axioms vanishes

end QSym.RealTerm

namespace QSym.Known
variable {α β γ : Type}

/-- It has no value without one of its operand. -/
class Strict (f : Option α → Option β) : Prop where
  missing : f none = none
/-- It has no value without one of its first operand, or of its second one. -/
class StrictLeft (f : Option α → Option β → Option γ) : Prop where
  missing (y : Option β) : f none y = none
class StrictRight (f : Option α → Option β → Option γ) : Prop where
  missing (x : Option α) : f x none = none

instance {f : Function1 α β} : Strict f.apply := ⟨rfl⟩
instance : Strict (Value.inv (α := ℝ)) := ⟨rfl⟩
instance : Strict (Value.nonzero (α := ℝ)) := ⟨rfl⟩
instance : Strict Value.abs := ⟨rfl⟩
instance : Strict Value.not := ⟨rfl⟩
instance : Strict (Distribution.diracValue (α := α)) := ⟨rfl⟩
instance : StrictLeft (Tensor.pairValue (α := α) (β := β)) := ⟨fun _ => rfl⟩
instance : StrictRight (Tensor.pairValue (α := α) (β := β)) := ⟨fun x => by cases x <;> rfl⟩
instance {n : ℕ} : StrictLeft (Tensor.consValue (α := α) (n := n)) := ⟨fun _ => rfl⟩
instance {n : ℕ} : StrictRight (Tensor.consValue (α := α) (n := n)) := ⟨fun x => by cases x <;> rfl⟩
instance {f : Function2 α β γ} : StrictLeft f.apply := ⟨fun _ => rfl⟩
instance : StrictLeft (Value.add (α := ℝ)) := ⟨fun _ => rfl⟩
instance : StrictLeft (Value.mul (α := ℝ)) := ⟨fun _ => rfl⟩
instance : StrictLeft Value.lt := ⟨fun _ => rfl⟩
instance : StrictLeft Value.le := ⟨fun _ => rfl⟩
instance : StrictLeft Value.and := ⟨fun _ => rfl⟩
instance : StrictLeft Value.or := ⟨fun _ => rfl⟩
instance [Zero α] : StrictLeft (Value.mask (α := α)) := ⟨fun _ => rfl⟩
instance : StrictLeft (Binding.guardValue (α := α)) := ⟨fun _ => rfl⟩
instance : StrictLeft (Distribution.scaleValue (α := α)) := ⟨fun _ => rfl⟩
instance {f : Function2 α β γ} : StrictRight f.apply := ⟨fun x => by cases x <;> rfl⟩
instance : StrictRight (Value.add (α := ℝ)) := ⟨fun x => by cases x <;> rfl⟩
instance : StrictRight (Value.mul (α := ℝ)) := ⟨fun x => by cases x <;> rfl⟩
instance : StrictRight Value.lt := ⟨fun x => by cases x <;> rfl⟩
instance : StrictRight Value.le := ⟨fun x => by cases x <;> rfl⟩

theorem missing (f : Option α → Option β) [s : Strict f] {x : Option α} (h : x = none) : f x = none := h ▸ s.missing
theorem missing_left (f : Option α → Option β → Option γ) [s : StrictLeft f] {x : Option α} {y : Option β} (h : x = none) : f x y = none := h ▸ s.missing y
theorem missing_right (f : Option α → Option β → Option γ) [s : StrictRight f] {x : Option α} {y : Option β} (h : y = none) : f x y = none := h ▸ s.missing x
theorem missing_power {x : Option ℝ} (n : ℕ) (h : x = none) : x.map (fun v => v ^ n) = none := by subst h; rfl

theorem missing_inverse {x : Option ℝ} {a : ℝ} (hx : x = some a) (h : a = 0) : Value.inv x = none := by subst hx h; exact if_pos rfl
theorem outside (f : Function1 α β) {x : Option α} {a : α} (hx : x = some a) (h : ¬f.domain a) : f.apply x = none := by subst hx; exact if_neg h
theorem missing_guard {p : Option Bool} (x : Option α) (hp : p = some false) : Binding.guardValue p x = none := by subst hp; rfl
/-- What is behind a condition matters only where this holds. -/
theorem missing_mask [Zero α] {p : Option Bool} {x : Option α} (hp : p = some true) (h : x = none) : Value.mask p x = none := by subst hp h; rfl
theorem missing_second {p q : Option Bool} (hp : p = some true) (h : q = none) : Value.and p q = none := by subst hp h; rfl
theorem missing_other {p q : Option Bool} (hp : p = some false) (h : q = none) : Value.or p q = none := by subst hp h; rfl
/-- One of two conditions is known, and the other one decides. -/
theorem second_and {p q : Option Bool} {b : Bool} (hp : p = some true) (hq : q = some b) : Value.and p q = some b := by subst hp hq; rfl
theorem second_or {p q : Option Bool} {b : Bool} (hp : p = some false) (hq : q = some b) : Value.or p q = some b := by subst hp hq; rfl
theorem first_and {p q : Option Bool} {a : Bool} (hp : p = some a) (hq : a = true → q = some true) : Value.and p q = some a := by
  subst hp
  cases a with
  | false => rfl
  | true => rw [hq rfl]; rfl
theorem first_or {p q : Option Bool} {a : Bool} (hp : p = some a) (hq : a = false → q = some false) : Value.or p q = some a := by
  subst hp
  cases a with
  | false => rw [hq rfl]; rfl
  | true => rfl
theorem absent {x : Option α} (h : x = none) : Binding.definedValue x = some false := by subst h; rfl
theorem missing_condition {p : Option Bool} (x y : Option α) (h : p = none) : Binding.conditionalValue p x y = none := by subst h; rfl

#qsym_check_axioms missing_inverse
#qsym_check_axioms outside
end QSym.Known
