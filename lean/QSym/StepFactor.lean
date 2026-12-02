import QSym.Indicator

/-! A step that reads the recursion in both branches of a choice. Where both
branches add the same call, the call comes out of the choice: the choice of
the remaining summands is added to it. Where both multiply it, the choice of
the remaining factors multiplies it, with one for the call alone. The
recursion with the factored row has the same rows, and so the same values. -/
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

end

#qsym_check_axioms same
#qsym_check_axioms swap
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

end QSym.StepFactor
