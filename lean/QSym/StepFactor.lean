import QSym.Indicator

/-! A step that reads the recursion in both branches of a choice. Where both
branches add the same call, the call comes out of the choice: the choice of
the remaining summands is added to it. Where both multiply it, the choice of
the remaining factors multiplies it, with one for the call alone. The call
times a choice of two literal factors, or of their inverses, is the call
times their powers at the indicators of the tests, or the inverses of those,
and the call times a choice of such choices the call times the product of
the factors, each chosen by the conjunction of the tests along the way. The recursion with the rewritten row has the same
rows, and so the same values. -/
namespace QSym.StepFactor
open QSym

variable {ι β : Type}

/-- Recursions with the same rows have the same values. -/
theorem same (p q : Recursion.Program ι β β) (rows : ∀ k x, p.eval k x = q.eval k x)
    (K : ι → Option β) (hK : ∀ x, K x = FixedPoint.value q.functional x) :
    FixedPoint.value p.functional = K := by
  funext x
  have h := Indicator.value_map p q id (fun k x => by simpa using rows k x) x
  simpa [hK] using h

section
variable {α : Type} [AddCommMonoid α] {add : Option α → Option α → Option α}

theorem swap (hadd : add = Value.add) (X A : Option α) : add A X = add X A := by
  subst hadd; cases X <;> cases A <;> simp [Value.add, add_comm]

/-- A choice that a sum splits around another summand, regrouped. -/
theorem assoc (hadd : add = Value.add) (X A B : Option α) : add (add X A) B = add X (add A B) := by
  subst hadd; cases X <;> cases A <;> cases B <;> simp [Value.add, add_assoc]

theorem left_comm (hadd : add = Value.add) (X A B : Option α) : add A (add B X) = add B (add A X) := by
  subst hadd; cases X <;> cases A <;> cases B <;> simp [Value.add, add_left_comm]

/-- Both branches add the call. -/
theorem factor (hadd : add = Value.add) {s : Option Bool} {X U V A B : Option α}
    (hU : U = add X A) (hV : V = add X B) :
    add (Value.mask s U) (Value.mask (Value.not s) V) =
      add X (add (Value.mask s A) (Value.mask (Value.not s) B)) := by
  subst hadd hU hV
  cases s with
  | none => cases X <;> rfl
  | some b => cases b <;> cases X <;> cases A <;> cases B <;> simp [Value.add, Value.mask, Value.not]

theorem factor_rev (hadd : add = Value.add) {s : Option Bool} {X U V A B : Option α}
    (hU : U = add X A) (hV : V = add X B) :
    add (Value.mask (Value.not s) V) (Value.mask s U) =
      add X (add (Value.mask (Value.not s) B) (Value.mask s A)) := by
  subst hadd hU hV
  cases s with
  | none => cases X <;> rfl
  | some b => cases b <;> cases X <;> cases A <;> cases B <;> simp [Value.add, Value.mask, Value.not]

/-- The first branch is the call alone. -/
theorem factor_first (hadd : add = Value.add) {s : Option Bool} {X V B : Option α} (hV : V = add X B) :
    add (Value.mask s X) (Value.mask (Value.not s) V) = add X (Value.mask (Value.not s) B) := by
  subst hadd hV
  cases s with
  | none => cases X <;> rfl
  | some b => cases b <;> cases X <;> cases B <;> simp [Value.add, Value.mask, Value.not]

theorem factor_first_rev (hadd : add = Value.add) {s : Option Bool} {X V B : Option α} (hV : V = add X B) :
    add (Value.mask (Value.not s) V) (Value.mask s X) = add X (Value.mask (Value.not s) B) := by
  subst hadd hV
  cases s with
  | none => cases X <;> rfl
  | some b => cases b <;> cases X <;> cases B <;> simp [Value.add, Value.mask, Value.not]

/-- The second branch is the call alone. -/
theorem factor_second (hadd : add = Value.add) {s : Option Bool} {X U A : Option α} (hU : U = add X A) :
    add (Value.mask s U) (Value.mask (Value.not s) X) = add X (Value.mask s A) := by
  subst hadd hU
  cases s with
  | none => cases X <;> rfl
  | some b => cases b <;> cases X <;> cases A <;> simp [Value.add, Value.mask, Value.not]

theorem factor_second_rev (hadd : add = Value.add) {s : Option Bool} {X U A : Option α} (hU : U = add X A) :
    add (Value.mask (Value.not s) X) (Value.mask s U) = add X (Value.mask s A) := by
  subst hadd hU
  cases s with
  | none => cases X <;> rfl
  | some b => cases b <;> cases X <;> cases A <;> simp [Value.add, Value.mask, Value.not]

end

section
variable {α : Type} [CommSemiring α] {add mul : Option α → Option α → Option α}

theorem mswap (hmul : mul = Value.mul) (X A : Option α) : mul A X = mul X A := by
  subst hmul; cases X <;> cases A <;> simp [Value.mul, mul_comm]

/-- Both branches multiply the call. -/
theorem mfactor (hadd : add = Value.add) (hmul : mul = Value.mul) {s : Option Bool} {X U V A B : Option α}
    (hU : U = mul X A) (hV : V = mul X B) :
    add (Value.mask s U) (Value.mask (Value.not s) V) =
      mul X (add (Value.mask s A) (Value.mask (Value.not s) B)) := by
  subst hadd hmul hU hV
  cases s with
  | none => cases X <;> rfl
  | some b => cases b <;> cases X <;> cases A <;> cases B <;> simp [Value.add, Value.mul, Value.mask, Value.not]

theorem mfactor_rev (hadd : add = Value.add) (hmul : mul = Value.mul) {s : Option Bool} {X U V A B : Option α}
    (hU : U = mul X A) (hV : V = mul X B) :
    add (Value.mask (Value.not s) V) (Value.mask s U) =
      mul X (add (Value.mask (Value.not s) B) (Value.mask s A)) := by
  subst hadd hmul hU hV
  cases s with
  | none => cases X <;> rfl
  | some b => cases b <;> cases X <;> cases A <;> cases B <;> simp [Value.add, Value.mul, Value.mask, Value.not]

/-- The first branch is the call alone: its factor is one. -/
theorem mfactor_first (hadd : add = Value.add) (hmul : mul = Value.mul) {s : Option Bool} {X V B one : Option α}
    (hone : one = some 1) (hV : V = mul X B) :
    add (Value.mask s X) (Value.mask (Value.not s) V) =
      mul X (add (Value.mask s one) (Value.mask (Value.not s) B)) := by
  subst hadd hmul hone hV
  cases s with
  | none => cases X <;> rfl
  | some b => cases b <;> cases X <;> cases B <;> simp [Value.add, Value.mul, Value.mask, Value.not]

theorem mfactor_first_rev (hadd : add = Value.add) (hmul : mul = Value.mul) {s : Option Bool} {X V B one : Option α}
    (hone : one = some 1) (hV : V = mul X B) :
    add (Value.mask (Value.not s) V) (Value.mask s X) =
      mul X (add (Value.mask (Value.not s) B) (Value.mask s one)) := by
  subst hadd hmul hone hV
  cases s with
  | none => cases X <;> rfl
  | some b => cases b <;> cases X <;> cases B <;> simp [Value.add, Value.mul, Value.mask, Value.not]

/-- The second branch is the call alone. -/
theorem mfactor_second (hadd : add = Value.add) (hmul : mul = Value.mul) {s : Option Bool} {X U A one : Option α}
    (hone : one = some 1) (hU : U = mul X A) :
    add (Value.mask s U) (Value.mask (Value.not s) X) =
      mul X (add (Value.mask s A) (Value.mask (Value.not s) one)) := by
  subst hadd hmul hone hU
  cases s with
  | none => cases X <;> rfl
  | some b => cases b <;> cases X <;> cases A <;> simp [Value.add, Value.mul, Value.mask, Value.not]

theorem mfactor_second_rev (hadd : add = Value.add) (hmul : mul = Value.mul) {s : Option Bool} {X U A one : Option α}
    (hone : one = some 1) (hU : U = mul X A) :
    add (Value.mask (Value.not s) X) (Value.mask s U) =
      mul X (add (Value.mask (Value.not s) one) (Value.mask s A)) := by
  subst hadd hmul hone hU
  cases s with
  | none => cases X <;> rfl
  | some b => cases b <;> cases X <;> cases A <;> simp [Value.add, Value.mul, Value.mask, Value.not]

omit [CommSemiring α] in
theorem pow_none (F : Function2 α ℕ α) (x : Option α) : F.apply x none = none := by
  cases x <;> rfl

/-- The call times a choice of two literal factors is the call times the
power of the first at the indicator of its test, times the power of the
second at the indicator of the negation. -/
theorem powers (hadd : add = Value.add) (hmul : mul = Value.mul) (F : Function2 α ℕ α)
    (hF : ∀ x n, F.apply (some x) (some n) = some (x ^ n)) {s : Option Bool} {X : Option α} {one : Option ℕ}
    (hone : one = some 1) {a b : α} :
    mul X (add (Value.mask s (some a)) (Value.mask (Value.not s) (some b))) =
      mul (mul X (F.apply (some a) (Value.mask s one))) (F.apply (some b) (Value.mask (Value.not s) one)) := by
  subst hadd hmul hone
  cases s with
  | none => cases X <;> simp [Value.mul, Value.add, Value.mask, Value.not, pow_none]
  | some c => cases c <;> cases X <;> simp [Value.mul, Value.add, Value.mask, Value.not, hF]

theorem powers_rev (hadd : add = Value.add) (hmul : mul = Value.mul) (F : Function2 α ℕ α)
    (hF : ∀ x n, F.apply (some x) (some n) = some (x ^ n)) {s : Option Bool} {X : Option α} {one : Option ℕ}
    (hone : one = some 1) {a b : α} :
    mul X (add (Value.mask (Value.not s) (some b)) (Value.mask s (some a))) =
      mul (mul X (F.apply (some b) (Value.mask (Value.not s) one))) (F.apply (some a) (Value.mask s one)) := by
  subst hadd hmul hone
  cases s with
  | none => cases X <;> simp [Value.mul, Value.add, Value.mask, Value.not, pow_none]
  | some c => cases c <;> cases X <;> simp [Value.mul, Value.add, Value.mask, Value.not, hF]

/-- A factor selected by the indicator of a test: undefined where the
indicator is, one where it is zero, and a defined value where it is one. -/
structure Selects (G : Option ℕ → Option α) (A : Option α) : Prop where
  undefined : G none = none
  off : G (some 0) = some 1
  on : G (some 1) = A
  defined : ∃ a, A = some a

/-- A literal as its power at the indicator. -/
theorem Selects.power (F : Function2 α ℕ α) (hF : ∀ x n, F.apply (some x) (some n) = some (x ^ n)) (a : α) :
    Selects (F.apply (some a)) (some a) :=
  ⟨rfl, by rw [hF, pow_zero], by rw [hF, pow_one], ⟨a, rfl⟩⟩

/-- The call times a choice of two selected factors. -/
theorem choice (hadd : add = Value.add) (hmul : mul = Value.mul) {s : Option Bool} {X A B : Option α}
    {G H : Option ℕ → Option α} {one : Option ℕ} (hone : one = some 1) (hA : Selects G A) (hB : Selects H B) :
    mul X (add (Value.mask s A) (Value.mask (Value.not s) B)) =
      mul (mul X (G (Value.mask s one))) (H (Value.mask (Value.not s) one)) := by
  subst hadd hmul hone
  obtain ⟨hG0, hG1, hGA, ⟨a, rfl⟩⟩ := hA
  obtain ⟨hH0, hH1, hHB, ⟨b, rfl⟩⟩ := hB
  cases s with
  | none => cases X <;> simp [Value.mask, Value.not, hG0, hH0, Value.mul, Value.add]
  | some c => cases c <;> cases X <;> simp [Value.mask, Value.not, hG1, hGA, hH1, hHB, Value.mul, Value.add]

theorem choice_rev (hadd : add = Value.add) (hmul : mul = Value.mul) {s : Option Bool} {X A B : Option α}
    {G H : Option ℕ → Option α} {one : Option ℕ} (hone : one = some 1) (hB : Selects H B) (hA : Selects G A) :
    mul X (add (Value.mask (Value.not s) B) (Value.mask s A)) =
      mul (mul X (H (Value.mask (Value.not s) one))) (G (Value.mask s one)) := by
  subst hadd hmul hone
  obtain ⟨hG0, hG1, hGA, ⟨a, rfl⟩⟩ := hA
  obtain ⟨hH0, hH1, hHB, ⟨b, rfl⟩⟩ := hB
  cases s with
  | none => cases X <;> simp [Value.mask, Value.not, hG0, hH0, Value.mul, Value.add]
  | some c => cases c <;> cases X <;> simp [Value.mask, Value.not, hG1, hGA, hH1, hHB, Value.mul, Value.add]

end

section
variable {α : Type} [CommSemiring α] {add mul : Option α → Option α → Option α}

/-- A factor chosen by a test: undefined where the test is, one where it
fails, and the value where it holds. -/
structure Chooses (U : Option Bool → Option α) (A : Option α) : Prop where
  undefined : U none = none
  off : U (some false) = some 1
  on : U (some true) = A

/-- A literal, by its power at the indicator of the test. -/
theorem Chooses.power (F : Function2 α ℕ α) (hF : ∀ x n, F.apply (some x) (some n) = some (x ^ n))
    {one : Option ℕ} (hone : one = some 1) (a : α) :
    Chooses (fun t => F.apply (some a) (Value.mask t one)) (some a) := by
  subst hone
  exact ⟨rfl, by simp only [Value.mask, hF, pow_zero], by simp only [Value.mask, hF, pow_one]⟩

/-- A choice of two factors: their product, each chosen by the conjunction of
the test with its own. -/
theorem Chooses.choice (hadd : add = Value.add) (hmul : mul = Value.mul) {U V : Option Bool → Option α}
    {A B : Option α} {q : Option Bool} (hA : Chooses U A) (hB : Chooses V B) :
    Chooses (fun t => mul (U (Value.and t q)) (V (Value.and t (Value.not q))))
      (add (Value.mask q A) (Value.mask (Value.not q) B)) := by
  subst hadd hmul
  refine ⟨?_, ?_, ?_⟩
  · simp only [Value.and]; rw [hA.undefined]; rfl
  · simp only [Value.and]; rw [hA.off, hB.off]; simp [Value.mul]
  · cases q with
    | none => simp only [Value.and, Value.not, Option.map]; rw [hA.undefined]; rfl
    | some b =>
      cases b
      · simp only [Value.and, Value.not, Option.map, Bool.not_false]; rw [hA.off, hB.on]
        cases B <;> simp [Value.mul, Value.add, Value.mask]
      · simp only [Value.and, Value.not, Option.map, Bool.not_true]; rw [hA.on, hB.off]
        cases A <;> simp [Value.mul, Value.add, Value.mask]

theorem Chooses.choice_rev (hadd : add = Value.add) (hmul : mul = Value.mul) {U V : Option Bool → Option α}
    {A B : Option α} {q : Option Bool} (hB : Chooses V B) (hA : Chooses U A) :
    Chooses (fun t => mul (V (Value.and t (Value.not q))) (U (Value.and t q)))
      (add (Value.mask (Value.not q) B) (Value.mask q A)) := by
  subst hadd hmul
  refine ⟨?_, ?_, ?_⟩
  · simp only [Value.and]; rw [hB.undefined]; rfl
  · simp only [Value.and]; rw [hA.off, hB.off]; simp [Value.mul]
  · cases q with
    | none => simp only [Value.and, Value.not, Option.map]; rw [hB.undefined]; rfl
    | some b =>
      cases b
      · simp only [Value.and, Value.not, Option.map, Bool.not_false]; rw [hA.off, hB.on]
        cases B <;> simp [Value.mul, Value.add, Value.mask]
      · simp only [Value.and, Value.not, Option.map, Bool.not_true]; rw [hA.on, hB.off]
        cases A <;> simp [Value.mul, Value.add, Value.mask]

/-- The call times a choice of factors: the call times the product of the
factors, each chosen by its test. -/
theorem Chooses.top (hadd : add = Value.add) (hmul : mul = Value.mul) {U V : Option Bool → Option α}
    {A B : Option α} {s : Option Bool} {X : Option α} (hA : Chooses U A) (hB : Chooses V B) :
    mul X (add (Value.mask s A) (Value.mask (Value.not s) B)) = mul X (mul (U s) (V (Value.not s))) := by
  have h := (Chooses.choice (q := s) hadd hmul hA hB).on
  simp only [Value.and] at h
  rw [h]

theorem Chooses.top_rev (hadd : add = Value.add) (hmul : mul = Value.mul) {U V : Option Bool → Option α}
    {A B : Option α} {s : Option Bool} {X : Option α} (hB : Chooses V B) (hA : Chooses U A) :
    mul X (add (Value.mask (Value.not s) B) (Value.mask s A)) = mul X (mul (V (Value.not s)) (U s)) := by
  have h := (Chooses.choice_rev (q := s) hadd hmul hB hA).on
  simp only [Value.and] at h
  rw [h]
end

/-- The inverse of a literal, by the inverse of its power. -/
theorem Chooses.inverse {one : Option ℕ} (hone : one = some 1) {a : ℝ} :
    Chooses (fun t => Value.inv (Functions.powRN.apply (some a) (Value.mask t one))) (Value.inv (some a)) := by
  subst hone
  refine ⟨rfl, ?_, ?_⟩
  · simp [Value.mask, Function2.apply, Functions.powRN, Value.inv]
  · simp [Value.mask, Function2.apply, Functions.powRN]

theorem Chooses.inverseQ {one : Option ℕ} (hone : one = some 1) {a : ℚ} :
    Chooses (fun t => Functions.invQ.apply (Functions.powQN.apply (some a) (Value.mask t one)))
      (Functions.invQ.apply (some a)) := by
  subst hone
  refine ⟨rfl, ?_, ?_⟩
  · simp [Value.mask, Function1.apply, Function2.apply, Functions.powQN, Functions.invQ]
  · simp [Value.mask, Function2.apply, Functions.powQN]

/-- The inverse of a nonzero literal, as the inverse of its power. -/
theorem Selects.inverse {a : ℝ} (ha : a ≠ 0) :
    Selects (fun m => Value.inv (Functions.powRN.apply (some a) m)) (Value.inv (some a)) :=
  ⟨rfl, by simp [Function2.apply, Functions.powRN, Value.inv],
    by simp [Function2.apply, Functions.powRN], ⟨a⁻¹, by simp [Value.inv, ha]⟩⟩

theorem Selects.inverseQ {a : ℚ} (ha : a ≠ 0) :
    Selects (fun m => Functions.invQ.apply (Functions.powQN.apply (some a) m)) (Functions.invQ.apply (some a)) :=
  ⟨rfl, by simp [Function1.apply, Function2.apply, Functions.powQN, Functions.invQ],
    by simp [Function2.apply, Functions.powQN], ⟨a⁻¹, by simp [Function1.apply, Functions.invQ, ha]⟩⟩

#qsym_check_axioms same
#qsym_check_axioms swap
#qsym_check_axioms assoc
#qsym_check_axioms left_comm
#qsym_check_axioms factor
#qsym_check_axioms factor_rev
#qsym_check_axioms factor_first
#qsym_check_axioms factor_first_rev
#qsym_check_axioms factor_second
#qsym_check_axioms factor_second_rev
#qsym_check_axioms mswap
#qsym_check_axioms mfactor
#qsym_check_axioms mfactor_rev
#qsym_check_axioms mfactor_first
#qsym_check_axioms mfactor_first_rev
#qsym_check_axioms mfactor_second
#qsym_check_axioms mfactor_second_rev
#qsym_check_axioms pow_none
#qsym_check_axioms powers
#qsym_check_axioms powers_rev
#qsym_check_axioms Selects.power
#qsym_check_axioms choice
#qsym_check_axioms choice_rev
#qsym_check_axioms Selects.inverse
#qsym_check_axioms Selects.inverseQ
#qsym_check_axioms Chooses.power
#qsym_check_axioms Chooses.choice
#qsym_check_axioms Chooses.choice_rev
#qsym_check_axioms Chooses.top
#qsym_check_axioms Chooses.top_rev
#qsym_check_axioms Chooses.inverse
#qsym_check_axioms Chooses.inverseQ

end QSym.StepFactor
