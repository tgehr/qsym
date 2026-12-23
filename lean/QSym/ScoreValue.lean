import QSym.KnownValue
import QSym.ZeroDensity
import QSym.LinearObservation

/-! A probe at a total test, whose applications to closed points are numbers.
An expression over these numbers takes its place, where domain tests of the
points hold and parts that vanish are left out. -/
noncomputable section
namespace QSym.Known
open QSym.Distribution (D)
variable {α β : Type}

/-- The value `v` of a probe `x` from a reduction `c = c'` of the expression
that takes its place, which `k` applies to the numbers. -/
theorem replayed {c c' : Option α} (k : Option α → Option β) {x y v : Option β} (h : c = c') (e : x = y) (e' : k c = y)
    (p : k c' = v) : x = v := by subst h; exact e.trans (e'.symm.trans p)

theorem guarded {p : Option Bool} {x y : Option α} (h : p = some true) (e : x = y) : Binding.guardValue p x = y := by
  subst h; exact e
theorem both {p q : Option Bool} (h : p = some true) (h' : q = some true) : Value.and p q = some true := by
  subst h h'; rfl
theorem member (f : α → ℝ) {x : Option α} {a : α} (h : x = some a) :
    Binding.memberValue (Binding.inputDomain (some fun x => some (f x))) x = some true := by
  subst h; simp [Binding.memberValue, Binding.inputDomain]
theorem member_flat (f : α → ℝ) {x : Option (D α)} {a : α} (h : x = some (.dirac a)) :
    Binding.memberValue (Binding.inputDomain (some fun d => Distribution.integrate d fun y => some (f y))) x = some true := by
  subst h; simp [Binding.memberValue, Binding.inputDomain, Distribution.integrate]
theorem member_empty (f : α → ℝ) {x : Option (D α)} (h : x = some .zero) :
    Binding.memberValue (Binding.inputDomain (some fun d => Distribution.integrate d fun y => some (f y))) x = some true := by
  subst h; simp [Binding.memberValue, Binding.inputDomain, Distribution.integrate]

/-- The test of an outcome behind a marker, and of a failure. -/
theorem outcome (f : α → ℝ) {x : Option (D α)} {a : α} (h : x = some (.dirac a)) :
    ((some fun d => Distribution.integrate d fun y => some (f y)).bind fun g => x.bind g) = some (f a) := by subst h; rfl
theorem outcome_empty (f : α → ℝ) {x : Option (D α)} (h : x = some .zero) :
    ((some fun d => Distribution.integrate d fun y => some (f y)).bind fun g => x.bind g) = some 0 := by subst h; rfl

end QSym.Known

/-! Parts of a probe that vanish, and those that are defined. An operand has
to be defined also where the other one is zero. -/
namespace QSym.Distribution.ScoreValue
open Value (Defined)
variable {α : Type}

theorem known {x : Option α} {v : α} (h : x = some v) : Defined x := ⟨v, h⟩
theorem added {x y : Option ℝ} (h : Defined x) (h' : Defined y) : Defined (Value.add x y) := by
  obtain ⟨u, rfl⟩ := h; obtain ⟨v, rfl⟩ := h'; exact ⟨_, rfl⟩
theorem multiplied {x y : Option ℝ} (h : Defined x) (h' : Defined y) : Defined (Value.mul x y) := by
  obtain ⟨u, rfl⟩ := h; obtain ⟨v, rfl⟩ := h'; exact ⟨_, rfl⟩
theorem zero_mul {x y : Option ℝ} (h : x = some 0) (h' : Defined y) : Value.mul x y = some 0 := by
  subst h; obtain ⟨v, rfl⟩ := h'; exact congrArg some (MulZeroClass.zero_mul v)
theorem mul_zero {x y : Option ℝ} (h : Defined x) (h' : y = some 0) : Value.mul x y = some 0 := by
  subst h'; obtain ⟨v, rfl⟩ := h; exact congrArg some (MulZeroClass.mul_zero v)
theorem add_zero {x y : Option ℝ} (h : x = some 0) (h' : y = some 0) : Value.add x y = some 0 := by
  subst h h'; exact congrArg some (_root_.add_zero 0)

theorem tested (f : α → ℝ) {x : Option α} (h : Defined x) : Defined ((some fun x => some (f x)).bind fun g => x.bind g) := by
  obtain ⟨a, rfl⟩ := h; exact ⟨f a, rfl⟩
theorem tested_flat (f : α → ℝ) {x : Option α} (h : Defined x) :
    Defined ((some fun d => integrate d fun y => some (f y)).bind fun g => (diracValue x).bind g) := by
  obtain ⟨a, rfl⟩ := h; exact ⟨f a, rfl⟩
theorem tested_empty (f : α → ℝ) :
    Defined ((some fun d => integrate d fun y => some (f y)).bind fun g => (zeroValue : Option (D α)).bind g) := ⟨0, rfl⟩
theorem marked {x : Option α} (h : Defined x) : Defined (diracValue x) := by obtain ⟨a, rfl⟩ := h; exact ⟨_, rfl⟩
theorem empty_marker : Defined (zeroValue : Option (D α)) := ⟨_, rfl⟩
theorem joined {β : Type} {x : Option α} {y : Option β} (h : Defined x) (h' : Defined y) : Defined (Tensor.pairValue x y) := by
  obtain ⟨a, rfl⟩ := h; obtain ⟨b, rfl⟩ := h'; exact ⟨_, rfl⟩
theorem extended {n : ℕ} {x : Option α} {y : Option (Fin n → α)} (h : Defined x) (h' : Defined y) : Defined (Tensor.consValue x y) := by
  obtain ⟨a, rfl⟩ := h; obtain ⟨b, rfl⟩ := h'; exact ⟨_, rfl⟩
theorem mask_defined {p : Option Bool} {x : Option ℝ} (h : Defined p) (h' : Defined x) : Defined (Value.mask p x) := by
  obtain ⟨p, rfl⟩ := h; cases p
  · exact ⟨0, rfl⟩
  · exact h'
theorem mask_zero {p : Option Bool} {x : Option ℝ} (h : Defined p) (h' : x = some 0) : Value.mask p x = some 0 := by
  obtain ⟨p, rfl⟩ := h; cases p
  · rfl
  · exact h'
theorem and_defined {p q : Option Bool} (h : Defined p) (h' : Defined q) : Defined (Value.and p q) := by
  obtain ⟨p, rfl⟩ := h; obtain ⟨q, rfl⟩ := h'; cases p <;> exact ⟨_, rfl⟩
theorem or_defined {p q : Option Bool} (h : Defined p) (h' : Defined q) : Defined (Value.or p q) := by
  obtain ⟨p, rfl⟩ := h; obtain ⟨q, rfl⟩ := h'; cases p <;> exact ⟨_, rfl⟩
theorem lt_defined {x y : Option ℝ} (h : Defined x) (h' : Defined y) : Defined (Value.lt x y) := by
  obtain ⟨a, rfl⟩ := h; obtain ⟨b, rfl⟩ := h'; exact ⟨_, rfl⟩
theorem le_defined {x y : Option ℝ} (h : Defined x) (h' : Defined y) : Defined (Value.le x y) := by
  obtain ⟨a, rfl⟩ := h; obtain ⟨b, rfl⟩ := h'; exact ⟨_, rfl⟩
theorem mass_zero {w : ℝ → Option ℝ} (h : ∀ x, w x = some 0) : massValue (weightValue (some w) lebesgueValue) = some 0 := by
  rw [funext h]; exact probeMassZero

#qsym_check_axioms mass_zero
end QSym.Distribution.ScoreValue
#qsym_check_axioms QSym.Known.replayed
