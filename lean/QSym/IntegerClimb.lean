import QSym.IntegerCountdown

/-! Recursions on ℤ that climb by one to a ceiling c. From c up the body is a
base row that does not read the recursion; below c it reads the recursion at
the successor only. Down from c the values are those of the recursion on ℕ
with the same rows read at c-m: from c up the value is the base row, and
below c the recursion on ℕ at c-n. The rows are related as for a countdown,
by the lemmas of `IntegerCountdown`. -/
namespace QSym.IntegerClimb
open QSym

variable {β : Type}

/-- Down from the ceiling, the recursion on ℤ is the recursion on ℕ: at c both
read the base row, and each step reads the successor on ℤ and the predecessor
on ℕ. -/
theorem shift (p : Recursion.Program ℤ β β) (q : Recursion.Program ℕ β β) (c : ℤ)
    (h0 : ∀ (g : ℤ → Option β) (g' : ℕ → Option β), p.eval g (c - ((0 : ℕ) : ℤ)) = q.eval g' 0)
    (hs : ∀ (g : ℤ → Option β) (g' : ℕ → Option β) (m : ℕ), g (c - (m : ℤ)) = g' m →
      p.eval g (c - ((m + 1 : ℕ) : ℤ)) = q.eval g' (m + 1)) (m : ℕ) :
    FixedPoint.value p.functional (c - (m : ℤ)) = FixedPoint.value q.functional m := by
  induction m with
  | zero => rw [← p.unfold, ← q.unfold]; exact h0 _ _
  | succ m ih => rw [← p.unfold, ← q.unfold]; exact hs _ _ m ih

/-- The recursion on ℤ is K: the base row from the ceiling up, and the
recursion on ℕ below it. -/
theorem solve (p : Recursion.Program ℤ β β) (q : Recursion.Program ℕ β β) (c : ℤ) (K : ℤ → Option β)
    (h0 : ∀ (g : ℤ → Option β) (g' : ℕ → Option β), p.eval g (c - ((0 : ℕ) : ℤ)) = q.eval g' 0)
    (hs : ∀ (g : ℤ → Option β) (g' : ℕ → Option β) (m : ℕ), g (c - (m : ℤ)) = g' m →
      p.eval g (c - ((m + 1 : ℕ) : ℤ)) = q.eval g' (m + 1))
    (low : ∀ (g : ℤ → Option β) (x : ℤ), c ≤ x → p.eval g x = K x)
    (high : ∀ m : ℕ, K (c - ((m + 1 : ℕ) : ℤ)) = FixedPoint.value q.functional (m + 1)) :
    FixedPoint.value p.functional = K := by
  funext x
  by_cases h : c ≤ x
  · rw [← p.unfold x]; exact low _ x h
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, x = c - ((m + 1 : ℕ) : ℤ) := ⟨(c - x - 1).toNat, by omega⟩
    rw [shift p q c h0 hs (m + 1), high]

/-- The successor on ℤ below the ceiling. -/
theorem previous (c : ℤ) (m : ℕ) {k : Option ℤ} (hk : k = some 1) :
    Functions.addZ.apply (some (c - ((m + 1 : ℕ) : ℤ))) k = some (c - (m : ℤ)) := by
  subst hk
  simp [Function2.apply, Functions.addZ]
  omega

theorem previous_rev (c : ℤ) (m : ℕ) {k : Option ℤ} (hk : k = some 1) :
    Functions.addZ.apply k (some (c - ((m + 1 : ℕ) : ℤ))) = some (c - (m : ℤ)) := by
  subst hk
  simp [Function2.apply, Functions.addZ]
  omega

/-- The index c-j of the leaves, as c plus -1 times j. -/
theorem index (c : ℤ) (j : ℕ) {k k' : Option ℤ} (hk : k = some c) (hn : k' = some (-1)) :
    Functions.addZ.apply k (Functions.mulZ.apply k' (Functions.castNZ.apply (some j))) = some (c - (j : ℤ)) := by
  subst hk hn
  simp [Function1.apply, Function2.apply, Functions.addZ, Functions.mulZ, Functions.castNZ]
  omega

/-- The index c-n of the recursion on ℕ, below the ceiling. -/
theorem offset (c : ℤ) (m : ℕ) {k k' : Option ℤ} (hk : k = some c) (hn : k' = some (-1)) :
    Functions.floorN.apply (Functions.castQR.apply (Functions.castZQ.apply
      (Functions.addZ.apply k (Functions.mulZ.apply k' (some (c - ((m + 1 : ℕ) : ℤ))))))) = some (m + 1) := by
  subst hk hn
  have h : c + -1 * (c - ((m + 1 : ℕ) : ℤ)) = ((m + 1 : ℕ) : ℤ) := by omega
  simp only [Function1.apply, Function2.apply, Functions.addZ, Functions.mulZ, Functions.castZQ,
    Functions.castQR, Functions.floorN, Option.some_bind, if_pos trivial, h]
  rw [Int.cast_natCast, Rat.cast_natCast, Nat.floor_natCast]

theorem base_le (c : ℤ) : c ≤ c - ((0 : ℕ) : ℤ) := by omega

/-! The tests of the ceiling: b ≤ n and b < n hold from it up, n ≤ b and
n < b fail. From the ceiling up the test of the step row fails; below it the
test of the base row fails and that of the step row holds. -/

section
variable {k : Option ℤ} {c x : ℤ}

-- b ≤ n, with b = c: the step row is tested by its negation.
theorem ge_low (hk : k = some c) (hx : c ≤ x) : Value.not (Functions.leZ.apply k (some x)) = some false := by
  subst hk; simp [Function2.apply, Functions.leZ, Value.not, hx]
theorem ge_high (hk : k = some c) (m : ℕ) : Functions.leZ.apply k (some (c - ((m + 1 : ℕ) : ℤ))) = some false := by
  subst hk; simp [Function2.apply, Functions.leZ]
theorem ge_high_not (hk : k = some c) (m : ℕ) :
    Value.not (Functions.leZ.apply k (some (c - ((m + 1 : ℕ) : ℤ)))) = some true := by
  rw [ge_high hk m]; rfl

-- b < n, with b = c - 1.
theorem gt_low (hk : k = some (c - 1)) (hx : c ≤ x) : Value.not (Functions.ltZ.apply k (some x)) = some false := by
  subst hk; simp [Function2.apply, Functions.ltZ, Value.not]; omega
theorem gt_high (hk : k = some (c - 1)) (m : ℕ) : Functions.ltZ.apply k (some (c - ((m + 1 : ℕ) : ℤ))) = some false := by
  subst hk; simp [Function2.apply, Functions.ltZ]
theorem gt_high_not (hk : k = some (c - 1)) (m : ℕ) :
    Value.not (Functions.ltZ.apply k (some (c - ((m + 1 : ℕ) : ℤ)))) = some true := by
  rw [gt_high hk m]; rfl

-- n ≤ b, with b = c - 1: the step row is tested by the test itself.
theorem le_low (hk : k = some (c - 1)) (hx : c ≤ x) : Functions.leZ.apply (some x) k = some false := by
  subst hk; simp [Function2.apply, Functions.leZ]; omega
theorem le_high (hk : k = some (c - 1)) (m : ℕ) : Functions.leZ.apply (some (c - ((m + 1 : ℕ) : ℤ))) k = some true := by
  subst hk; simp [Function2.apply, Functions.leZ]
theorem le_high_not (hk : k = some (c - 1)) (m : ℕ) :
    Value.not (Functions.leZ.apply (some (c - ((m + 1 : ℕ) : ℤ))) k) = some false := by
  rw [le_high hk m]; rfl

-- n < b, with b = c.
theorem lt_low (hk : k = some c) (hx : c ≤ x) : Functions.ltZ.apply (some x) k = some false := by
  subst hk; simp [Function2.apply, Functions.ltZ]; omega
theorem lt_high (hk : k = some c) (m : ℕ) : Functions.ltZ.apply (some (c - ((m + 1 : ℕ) : ℤ))) k = some true := by
  subst hk; simp [Function2.apply, Functions.ltZ]
theorem lt_high_not (hk : k = some c) (m : ℕ) :
    Value.not (Functions.ltZ.apply (some (c - ((m + 1 : ℕ) : ℤ))) k) = some false := by
  rw [lt_high hk m]; rfl

/-! The same tests read at c-j are tests of j=0, as the solvers on ℕ take
them: `¬(j≠0)` for the base row and its negation for the step row. -/

theorem ge_base (hk : k = some c) (j : ℕ) :
    Functions.leZ.apply k (some (c - (j : ℤ))) = Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply (some j))) := by
  subst hk; simp [Function1.apply, Function2.apply, Functions.leZ, Functions.nonzeroZ, Functions.castNZ, Value.not]
theorem ge_step (hk : k = some c) (j : ℕ) :
    Value.not (Functions.leZ.apply k (some (c - (j : ℤ)))) =
      Value.not (Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply (some j)))) := by
  rw [ge_base hk j]
theorem gt_base (hk : k = some (c - 1)) (j : ℕ) :
    Functions.ltZ.apply k (some (c - (j : ℤ))) = Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply (some j))) := by
  subst hk; simp [Function1.apply, Function2.apply, Functions.ltZ, Functions.nonzeroZ, Functions.castNZ, Value.not]
theorem gt_step (hk : k = some (c - 1)) (j : ℕ) :
    Value.not (Functions.ltZ.apply k (some (c - (j : ℤ)))) =
      Value.not (Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply (some j)))) := by
  rw [gt_base hk j]
theorem le_step (hk : k = some (c - 1)) (j : ℕ) :
    Functions.leZ.apply (some (c - (j : ℤ))) k = Value.not (Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply (some j)))) := by
  subst hk
  cases j with
  | zero => simp [Function1.apply, Function2.apply, Functions.leZ, Functions.nonzeroZ, Functions.castNZ, Value.not]
  | succ j => simp [Function1.apply, Function2.apply, Functions.leZ, Functions.nonzeroZ, Functions.castNZ, Value.not]; omega
theorem le_base (hk : k = some (c - 1)) (j : ℕ) :
    Value.not (Functions.leZ.apply (some (c - (j : ℤ))) k) = Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply (some j))) := by
  rw [le_step hk j]; cases j <;> simp [Function1.apply, Functions.nonzeroZ, Functions.castNZ, Value.not]
theorem lt_step (hk : k = some c) (j : ℕ) :
    Functions.ltZ.apply (some (c - (j : ℤ))) k = Value.not (Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply (some j)))) := by
  subst hk
  cases j with
  | zero => simp [Function1.apply, Function2.apply, Functions.ltZ, Functions.nonzeroZ, Functions.castNZ, Value.not]
  | succ j => simp [Function1.apply, Function2.apply, Functions.ltZ, Functions.nonzeroZ, Functions.castNZ, Value.not]; omega
theorem lt_base (hk : k = some c) (j : ℕ) :
    Value.not (Functions.ltZ.apply (some (c - (j : ℤ))) k) = Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply (some j))) := by
  rw [lt_step hk j]; cases j <;> simp [Function1.apply, Functions.nonzeroZ, Functions.castNZ, Value.not]

end

#qsym_check_axioms shift
#qsym_check_axioms solve
#qsym_check_axioms previous
#qsym_check_axioms previous_rev
#qsym_check_axioms index
#qsym_check_axioms offset
#qsym_check_axioms base_le
#qsym_check_axioms ge_low
#qsym_check_axioms ge_high
#qsym_check_axioms ge_high_not
#qsym_check_axioms gt_low
#qsym_check_axioms gt_high
#qsym_check_axioms gt_high_not
#qsym_check_axioms le_low
#qsym_check_axioms le_high
#qsym_check_axioms le_high_not
#qsym_check_axioms lt_low
#qsym_check_axioms lt_high
#qsym_check_axioms lt_high_not
#qsym_check_axioms ge_base
#qsym_check_axioms ge_step
#qsym_check_axioms gt_base
#qsym_check_axioms gt_step
#qsym_check_axioms le_base
#qsym_check_axioms le_step
#qsym_check_axioms lt_base
#qsym_check_axioms lt_step

end QSym.IntegerClimb
