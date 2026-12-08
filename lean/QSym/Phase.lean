import QSym.IntegerCountdown

/-! Recursions on ℕ whose step, under the base test `n = 0`, chooses between
two rows by a threshold test of the index, and that read the recursion at the
predecessor only. Up to the threshold L the step takes the low row, and the
values are those of the recursion q with that row; above L it takes the high
row. They are the values of the recursion r that reads the values of q up to
L, and above L the step with the high row. -/
namespace QSym.Phase
open QSym

variable {β : Type}

/-- Up to L, the recursion has the values of q. -/
theorem low_values (p q : Recursion.Program ℕ β β) (L : ℕ)
    (low : ∀ (g g' : ℕ → Option β) (x : ℕ), x ≤ L → (∀ y, y < x → g y = g' y) → p.eval g x = q.eval g' x)
    (x : ℕ) (hx : x ≤ L) : FixedPoint.value p.functional x = FixedPoint.value q.functional x := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rw [← p.unfold, ← q.unfold]
    exact low _ _ x hx (fun y hy => ih y hy (by omega))

/-- The recursion is r: up to L both have the values of q, and above L their
rows agree where the values below do. -/
theorem solve (p q r : Recursion.Program ℕ β β) (L : ℕ)
    (low : ∀ (g g' : ℕ → Option β) (x : ℕ), x ≤ L → (∀ y, y < x → g y = g' y) → p.eval g x = q.eval g' x)
    (base : ∀ (g : ℕ → Option β) (x : ℕ), x ≤ L → r.eval g x = FixedPoint.value q.functional x)
    (high : ∀ (g g' : ℕ → Option β) (x : ℕ), L < x → (∀ y, y < x → g y = g' y) → p.eval g x = r.eval g' x) :
    FixedPoint.value p.functional = FixedPoint.value r.functional := by
  funext x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    by_cases hx : x ≤ L
    · rw [low_values p q L low x hx, ← r.unfold, base _ x hx]
    · rw [← p.unfold, ← r.unfold]
      exact high _ _ x (by omega) ih

/-- A call at n-k, k ≥ 1, reads below n, where the two functions agree. -/
theorem call {g g' : ℕ → Option β} {x : ℕ} (hg : ∀ y, y < x → g y = g' y)
    {A A' : Recursion.Program ℕ β ℕ} {k : ℕ} {kv : Option ℕ} (hk : kv = some (k + 1))
    (ha : A.eval g x = Functions.subN.apply (some x) kv) (ha' : A'.eval g' x = Functions.subN.apply (some x) kv) :
    (Recursion.Program.call A).eval g x = (Recursion.Program.call A').eval g' x := by
  subst hk
  simp only [Recursion.Program.eval, ha, ha']
  by_cases h : k + 1 ≤ x
  · simp only [Function2.apply, Functions.subN, Option.some_bind, if_pos h]
    exact hg _ (by omega)
  · simp only [Function2.apply, Functions.subN, Option.some_bind, if_neg h, Option.none_bind]

section
variable {γ : Type} [AddZeroClass γ] {add : Option γ → Option γ → Option γ}
  {hl : ∀ y, add none y = none} {hr : ∀ x, add x none = none}
  {g : ℕ → Option β} {x : ℕ} {P Q : Recursion.Program ℕ β Bool} {A B : Recursion.Program ℕ β γ}

/-- A choice whose first test holds and whose second fails: its first row. -/
theorem first (hadd : add = Value.add) (hp : P.eval g x = some true) (hq : Q.eval g x = some false) :
    (Recursion.Program.binary add hl hr (.branch P A (.constant (fun _ => some 0)))
      (.branch Q B (.constant (fun _ => some 0)))).eval g x = A.eval g x := by
  subst hadd
  simp only [Recursion.Program.eval, hp, hq, Option.some_bind, if_true, if_false]
  cases A.eval g x <;> simp [Value.add]

/-- A choice whose first test fails and whose second holds: its second row. -/
theorem second (hadd : add = Value.add) (hp : P.eval g x = some false) (hq : Q.eval g x = some true) :
    (Recursion.Program.binary add hl hr (.branch P A (.constant (fun _ => some 0)))
      (.branch Q B (.constant (fun _ => some 0)))).eval g x = B.eval g x := by
  subst hadd
  simp only [Recursion.Program.eval, hp, hq, Option.some_bind, if_true, if_false]
  cases B.eval g x <;> simp [Value.add]

/-- Rows whose base summand, a leaf, is off: the step. -/
theorem step_on {u : ℕ → Option γ} (hadd : add = Value.add) (hu : u x = some 0) (hq : Q.eval g x = some true) :
    (Recursion.Program.binary add hl hr (.constant u) (.branch Q B (.constant (fun _ => some 0)))).eval g x =
      B.eval g x := by
  subst hadd
  simp only [Recursion.Program.eval, hu, hq, Option.some_bind, if_true]
  cases B.eval g x <;> simp [Value.add]

theorem step_on_rev {u : ℕ → Option γ} (hadd : add = Value.add) (hu : u x = some 0) (hq : Q.eval g x = some true) :
    (Recursion.Program.binary add hl hr (.branch Q B (.constant (fun _ => some 0))) (.constant u)).eval g x =
      B.eval g x := by
  subst hadd
  simp only [Recursion.Program.eval, hu, hq, Option.some_bind, if_true]
  cases B.eval g x <;> simp [Value.add]

/-- Rows whose step is off: the base summand, a leaf. -/
theorem base_on {u : ℕ → Option γ} (hadd : add = Value.add) (hq : Q.eval g x = some false) :
    (Recursion.Program.binary add hl hr (.constant u) (.branch Q B (.constant (fun _ => some 0)))).eval g x =
      u x := by
  subst hadd
  simp only [Recursion.Program.eval, hq, Option.some_bind, if_false]
  cases u x <;> simp [Value.add]

theorem base_on_rev {u : ℕ → Option γ} (hadd : add = Value.add) (hq : Q.eval g x = some false) :
    (Recursion.Program.binary add hl hr (.branch Q B (.constant (fun _ => some 0))) (.constant u)).eval g x =
      u x := by
  subst hadd
  simp only [Recursion.Program.eval, hq, Option.some_bind, if_false]
  cases u x <;> simp [Value.add]
end

theorem mask_off {γ : Type} [Zero γ] {t : Option Bool} (h : t = some false) (v : Option γ) :
    Value.mask t v = some 0 := by
  subst h; rfl

theorem mask_on {γ : Type} [Zero γ] {t : Option Bool} (h : t = some true) (v : Option γ) :
    Value.mask t v = v := by
  subst h; rfl

/-- Above a threshold the base test `x = 0` fails. -/
theorem zero_off {L x : ℕ} (hx : L < x) :
    Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply (some x))) = some false := by
  have h : x ≠ 0 := by omega
  simp [Value.not, Function1.apply, Functions.nonzeroZ, Functions.castNZ, h]

/-! The threshold tests up to L and above it. -/

section
variable {k : Option ℕ} {L x : ℕ}

theorem le_low (hk : k = some L) (hx : x ≤ L) : Functions.leN.apply (some x) k = some true := by
  subst hk; simp [Function2.apply, Functions.leN, hx]
theorem le_high (hk : k = some L) (hx : L < x) : Functions.leN.apply (some x) k = some false := by
  subst hk; simp [Function2.apply, Functions.leN]; omega
theorem lt_low (hk : k = some (L + 1)) (hx : x ≤ L) : Functions.ltN.apply (some x) k = some true := by
  subst hk; simp [Function2.apply, Functions.ltN]; omega
theorem lt_high (hk : k = some (L + 1)) (hx : L < x) : Functions.ltN.apply (some x) k = some false := by
  subst hk; simp [Function2.apply, Functions.ltN]; omega
theorem ge_low (hk : k = some (L + 1)) (hx : x ≤ L) : Functions.leN.apply k (some x) = some false := by
  subst hk; simp [Function2.apply, Functions.leN]; omega
theorem ge_high (hk : k = some (L + 1)) (hx : L < x) : Functions.leN.apply k (some x) = some true := by
  subst hk; simp [Function2.apply, Functions.leN]; omega
theorem gt_low (hk : k = some L) (hx : x ≤ L) : Functions.ltN.apply k (some x) = some false := by
  subst hk; simp [Function2.apply, Functions.ltN]; omega
theorem gt_high (hk : k = some L) (hx : L < x) : Functions.ltN.apply k (some x) = some true := by
  subst hk; simp [Function2.apply, Functions.ltN, hx]
end

/-! A choice in the step that its test decides above zero: the step is off at
zero, so the row that the choice takes above zero is the row there. -/

theorem step_rows {γ : Type} {P : Recursion.Program ℕ β Bool} {A A' B : Recursion.Program ℕ β γ}
    {g : ℕ → Option β} {x : ℕ} (h : P.eval g x = some true → A.eval g x = A'.eval g x) :
    (Recursion.Program.branch P A B).eval g x = (Recursion.Program.branch P A' B).eval g x := by
  simp only [Recursion.Program.eval]
  cases hp : P.eval g x with
  | none => rfl
  | some b => cases b with
    | false => rfl
    | true => simp [h hp]

theorem pos_of_step {x : ℕ}
    (h : Value.not (Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply (some x)))) = some true) : 0 < x := by
  rcases Nat.eq_zero_or_pos x with hx | hx
  · subst hx; simp [Value.not, Function1.apply, Functions.nonzeroZ, Functions.castNZ] at h
  · exact hx

theorem lt_zero {k : Option ℕ} {x : ℕ} (hk : k = some 0) : Functions.ltN.apply (some x) k = some false := by
  subst hk; simp [Function2.apply, Functions.ltN]

theorem ge_zero {k : Option ℕ} {x : ℕ} (hk : k = some 0) : Functions.leN.apply k (some x) = some true := by
  subst hk; simp [Function2.apply, Functions.leN]

/-- Above L ≥ K-1 the base test n < K of a recursion of order K fails, and so
does n ≤ J for J ≤ L. -/
theorem lt_off {k : Option ℕ} {K L x : ℕ} (hk : k = some K) (hK : K ≤ L + 1) (hx : L < x) :
    Functions.ltN.apply (some x) k = some false := by
  subst hk; simp [Function2.apply, Functions.ltN]; omega

theorem le_off {k : Option ℕ} {J L x : ℕ} (hk : k = some J) (hJ : J ≤ L) (hx : L < x) :
    Functions.leN.apply (some x) k = some false := by
  subst hk; simp [Function2.apply, Functions.leN]; omega

theorem nonzero_on {L x : ℕ} (hx : L < x) : Functions.nonzeroZ.apply (Functions.castNZ.apply (some x)) = some true := by
  have h : x ≠ 0 := by omega
  simp [Function1.apply, Functions.nonzeroZ, Functions.castNZ, h]

/-! Thresholds of the index `s + x` on ℤ of a countdown read on ℕ. -/

section
variable {sv kv : Option ℤ} {s k : ℤ} {L x : ℕ}

theorem leZ_low (hs : sv = some s) (hk : kv = some k) (hL : k - s = L) (hx : x ≤ L) :
    Functions.leZ.apply (Functions.addZ.apply sv (Functions.castNZ.apply (some x))) kv = some true := by
  subst hs; subst hk; simp [Function1.apply, Function2.apply, Functions.leZ, Functions.addZ, Functions.castNZ]; omega
theorem leZ_high (hs : sv = some s) (hk : kv = some k) (hL : k - s = L) (hx : L < x) :
    Functions.leZ.apply (Functions.addZ.apply sv (Functions.castNZ.apply (some x))) kv = some false := by
  subst hs; subst hk; simp [Function1.apply, Function2.apply, Functions.leZ, Functions.addZ, Functions.castNZ]; omega
theorem ltZ_low (hs : sv = some s) (hk : kv = some k) (hL : k - s - 1 = L) (hx : x ≤ L) :
    Functions.ltZ.apply (Functions.addZ.apply sv (Functions.castNZ.apply (some x))) kv = some true := by
  subst hs; subst hk; simp [Function1.apply, Function2.apply, Functions.ltZ, Functions.addZ, Functions.castNZ]; omega
theorem ltZ_high (hs : sv = some s) (hk : kv = some k) (hL : k - s - 1 = L) (hx : L < x) :
    Functions.ltZ.apply (Functions.addZ.apply sv (Functions.castNZ.apply (some x))) kv = some false := by
  subst hs; subst hk; simp [Function1.apply, Function2.apply, Functions.ltZ, Functions.addZ, Functions.castNZ]; omega
theorem leZ_lower_low (hs : sv = some s) (hk : kv = some k) (hL : k - s - 1 = L) (hx : x ≤ L) :
    Functions.leZ.apply kv (Functions.addZ.apply sv (Functions.castNZ.apply (some x))) = some false := by
  subst hs; subst hk; simp [Function1.apply, Function2.apply, Functions.leZ, Functions.addZ, Functions.castNZ]; omega
theorem leZ_lower_high (hs : sv = some s) (hk : kv = some k) (hL : k - s - 1 = L) (hx : L < x) :
    Functions.leZ.apply kv (Functions.addZ.apply sv (Functions.castNZ.apply (some x))) = some true := by
  subst hs; subst hk; simp [Function1.apply, Function2.apply, Functions.leZ, Functions.addZ, Functions.castNZ]; omega
theorem ltZ_lower_low (hs : sv = some s) (hk : kv = some k) (hL : k - s = L) (hx : x ≤ L) :
    Functions.ltZ.apply kv (Functions.addZ.apply sv (Functions.castNZ.apply (some x))) = some false := by
  subst hs; subst hk; simp [Function1.apply, Function2.apply, Functions.ltZ, Functions.addZ, Functions.castNZ]; omega
theorem ltZ_lower_high (hs : sv = some s) (hk : kv = some k) (hL : k - s = L) (hx : L < x) :
    Functions.ltZ.apply kv (Functions.addZ.apply sv (Functions.castNZ.apply (some x))) = some true := by
  subst hs; subst hk; simp [Function1.apply, Function2.apply, Functions.ltZ, Functions.addZ, Functions.castNZ]; omega
end

/-! Thresholds of the index `s - x` on ℤ of a climb read on ℕ. -/

section
variable {sv mv kv : Option ℤ} {s k : ℤ} {L x : ℕ}

theorem leZ_climb_low (hs : sv = some s) (hm : mv = some (-1)) (hk : kv = some k) (hL : s - k - 1 = L) (hx : x ≤ L) :
    Functions.leZ.apply (Functions.addZ.apply sv (Functions.mulZ.apply mv (Functions.castNZ.apply (some x)))) kv = some false := by
  subst hs; subst hm; subst hk
  simp [Function1.apply, Function2.apply, Functions.leZ, Functions.addZ, Functions.mulZ, Functions.castNZ]; omega
theorem leZ_climb_high (hs : sv = some s) (hm : mv = some (-1)) (hk : kv = some k) (hL : s - k - 1 = L) (hx : L < x) :
    Functions.leZ.apply (Functions.addZ.apply sv (Functions.mulZ.apply mv (Functions.castNZ.apply (some x)))) kv = some true := by
  subst hs; subst hm; subst hk
  simp [Function1.apply, Function2.apply, Functions.leZ, Functions.addZ, Functions.mulZ, Functions.castNZ]; omega
theorem ltZ_climb_low (hs : sv = some s) (hm : mv = some (-1)) (hk : kv = some k) (hL : s - k = L) (hx : x ≤ L) :
    Functions.ltZ.apply (Functions.addZ.apply sv (Functions.mulZ.apply mv (Functions.castNZ.apply (some x)))) kv = some false := by
  subst hs; subst hm; subst hk
  simp [Function1.apply, Function2.apply, Functions.ltZ, Functions.addZ, Functions.mulZ, Functions.castNZ]; omega
theorem ltZ_climb_high (hs : sv = some s) (hm : mv = some (-1)) (hk : kv = some k) (hL : s - k = L) (hx : L < x) :
    Functions.ltZ.apply (Functions.addZ.apply sv (Functions.mulZ.apply mv (Functions.castNZ.apply (some x)))) kv = some true := by
  subst hs; subst hm; subst hk
  simp [Function1.apply, Function2.apply, Functions.ltZ, Functions.addZ, Functions.mulZ, Functions.castNZ]; omega
theorem leZ_climb_right_low (hs : sv = some s) (hm : mv = some (-1)) (hk : kv = some k) (hL : s - k = L) (hx : x ≤ L) :
    Functions.leZ.apply kv (Functions.addZ.apply sv (Functions.mulZ.apply mv (Functions.castNZ.apply (some x)))) = some true := by
  subst hs; subst hm; subst hk
  simp [Function1.apply, Function2.apply, Functions.leZ, Functions.addZ, Functions.mulZ, Functions.castNZ]; omega
theorem leZ_climb_right_high (hs : sv = some s) (hm : mv = some (-1)) (hk : kv = some k) (hL : s - k = L) (hx : L < x) :
    Functions.leZ.apply kv (Functions.addZ.apply sv (Functions.mulZ.apply mv (Functions.castNZ.apply (some x)))) = some false := by
  subst hs; subst hm; subst hk
  simp [Function1.apply, Function2.apply, Functions.leZ, Functions.addZ, Functions.mulZ, Functions.castNZ]; omega
theorem ltZ_climb_right_low (hs : sv = some s) (hm : mv = some (-1)) (hk : kv = some k) (hL : s - k - 1 = L) (hx : x ≤ L) :
    Functions.ltZ.apply kv (Functions.addZ.apply sv (Functions.mulZ.apply mv (Functions.castNZ.apply (some x)))) = some true := by
  subst hs; subst hm; subst hk
  simp [Function1.apply, Function2.apply, Functions.ltZ, Functions.addZ, Functions.mulZ, Functions.castNZ]; omega
theorem ltZ_climb_right_high (hs : sv = some s) (hm : mv = some (-1)) (hk : kv = some k) (hL : s - k - 1 = L) (hx : L < x) :
    Functions.ltZ.apply kv (Functions.addZ.apply sv (Functions.mulZ.apply mv (Functions.castNZ.apply (some x)))) = some false := by
  subst hs; subst hm; subst hk
  simp [Function1.apply, Function2.apply, Functions.ltZ, Functions.addZ, Functions.mulZ, Functions.castNZ]; omega
end

/-! Thresholds of the index on ℤ that every index of the step passes or
fails: the low phase is empty, and from x = 1 on the test has its value
above it. -/

section
variable {sv mv kv : Option ℤ} {s k : ℤ} {x : ℕ}

theorem leZ_above (hs : sv = some s) (hk : kv = some k) (hL : k - s < 1) (hx : 0 < x) :
    Functions.leZ.apply (Functions.addZ.apply sv (Functions.castNZ.apply (some x))) kv = some false := by
  subst hs; subst hk; simp [Function1.apply, Function2.apply, Functions.leZ, Functions.addZ, Functions.castNZ]; omega
theorem ltZ_above (hs : sv = some s) (hk : kv = some k) (hL : k - s - 1 < 1) (hx : 0 < x) :
    Functions.ltZ.apply (Functions.addZ.apply sv (Functions.castNZ.apply (some x))) kv = some false := by
  subst hs; subst hk; simp [Function1.apply, Function2.apply, Functions.ltZ, Functions.addZ, Functions.castNZ]; omega
theorem leZ_lower_above (hs : sv = some s) (hk : kv = some k) (hL : k - s - 1 < 1) (hx : 0 < x) :
    Functions.leZ.apply kv (Functions.addZ.apply sv (Functions.castNZ.apply (some x))) = some true := by
  subst hs; subst hk; simp [Function1.apply, Function2.apply, Functions.leZ, Functions.addZ, Functions.castNZ]; omega
theorem ltZ_lower_above (hs : sv = some s) (hk : kv = some k) (hL : k - s < 1) (hx : 0 < x) :
    Functions.ltZ.apply kv (Functions.addZ.apply sv (Functions.castNZ.apply (some x))) = some true := by
  subst hs; subst hk; simp [Function1.apply, Function2.apply, Functions.ltZ, Functions.addZ, Functions.castNZ]; omega
theorem leZ_climb_above (hs : sv = some s) (hm : mv = some (-1)) (hk : kv = some k) (hL : s - k - 1 < 1) (hx : 0 < x) :
    Functions.leZ.apply (Functions.addZ.apply sv (Functions.mulZ.apply mv (Functions.castNZ.apply (some x)))) kv = some true := by
  subst hs; subst hm; subst hk
  simp [Function1.apply, Function2.apply, Functions.leZ, Functions.addZ, Functions.mulZ, Functions.castNZ]; omega
theorem ltZ_climb_above (hs : sv = some s) (hm : mv = some (-1)) (hk : kv = some k) (hL : s - k < 1) (hx : 0 < x) :
    Functions.ltZ.apply (Functions.addZ.apply sv (Functions.mulZ.apply mv (Functions.castNZ.apply (some x)))) kv = some true := by
  subst hs; subst hm; subst hk
  simp [Function1.apply, Function2.apply, Functions.ltZ, Functions.addZ, Functions.mulZ, Functions.castNZ]; omega
theorem leZ_climb_right_above (hs : sv = some s) (hm : mv = some (-1)) (hk : kv = some k) (hL : s - k < 1) (hx : 0 < x) :
    Functions.leZ.apply kv (Functions.addZ.apply sv (Functions.mulZ.apply mv (Functions.castNZ.apply (some x)))) = some false := by
  subst hs; subst hm; subst hk
  simp [Function1.apply, Function2.apply, Functions.leZ, Functions.addZ, Functions.mulZ, Functions.castNZ]; omega
theorem ltZ_climb_right_above (hs : sv = some s) (hm : mv = some (-1)) (hk : kv = some k) (hL : s - k - 1 < 1) (hx : 0 < x) :
    Functions.ltZ.apply kv (Functions.addZ.apply sv (Functions.mulZ.apply mv (Functions.castNZ.apply (some x)))) = some false := by
  subst hs; subst hm; subst hk
  simp [Function1.apply, Function2.apply, Functions.ltZ, Functions.addZ, Functions.mulZ, Functions.castNZ]; omega
end

/-! The rows of r read the leaves of the recursion one binder further in,
under the values of q. -/

def weaken {Γ : List Binding.Ty} {s b c : Binding.Ty} : Binding.Substitution (s :: b :: Γ) (s :: b :: c :: Γ)
  | _, .here => .var .here
  | _, .there .here => .var (.there .here)
  | _, .there (.there v) => .var (.there (.there (.there v)))

theorem weakened {Γ : List Binding.Ty} {s b c τ : Binding.Ty} (e : Binding.Expr (s :: b :: Γ) τ) (ξ : QSym.Env)
    (x : Option s.denote) (gv : Option b.denote) (cv : Option c.denote) (ρ : Binding.Env Γ) :
    e.eval ξ (Binding.Env.cons x (Binding.Env.cons gv ρ)) =
      (e.subst weaken).eval ξ (Binding.Env.cons x (Binding.Env.cons gv (Binding.Env.cons cv ρ))) := by
  rw [Binding.Expr.eval_subst]
  congr 1
  funext τ v
  cases v with
  | here => rfl
  | there v => cases v with
    | here => rfl
    | there v => simp [weaken, Binding.Expr.eval, Binding.Env.cons]

#qsym_check_axioms low_values
#qsym_check_axioms solve
#qsym_check_axioms call
#qsym_check_axioms first
#qsym_check_axioms second
#qsym_check_axioms step_on
#qsym_check_axioms step_on_rev
#qsym_check_axioms base_on
#qsym_check_axioms mask_off
#qsym_check_axioms mask_on
#qsym_check_axioms zero_off
#qsym_check_axioms le_low
#qsym_check_axioms le_high
#qsym_check_axioms lt_low
#qsym_check_axioms lt_high
#qsym_check_axioms ge_low
#qsym_check_axioms ge_high
#qsym_check_axioms gt_low
#qsym_check_axioms gt_high
#qsym_check_axioms weakened
#qsym_check_axioms step_rows
#qsym_check_axioms pos_of_step
#qsym_check_axioms lt_zero
#qsym_check_axioms ge_zero
#qsym_check_axioms nonzero_on
#qsym_check_axioms lt_off
#qsym_check_axioms le_off
#qsym_check_axioms leZ_low
#qsym_check_axioms leZ_high
#qsym_check_axioms ltZ_low
#qsym_check_axioms ltZ_high
#qsym_check_axioms leZ_lower_low
#qsym_check_axioms leZ_lower_high
#qsym_check_axioms ltZ_lower_low
#qsym_check_axioms ltZ_lower_high
#qsym_check_axioms leZ_climb_low
#qsym_check_axioms leZ_climb_high
#qsym_check_axioms ltZ_climb_low
#qsym_check_axioms ltZ_climb_high
#qsym_check_axioms leZ_climb_right_low
#qsym_check_axioms leZ_climb_right_high
#qsym_check_axioms ltZ_climb_right_low
#qsym_check_axioms ltZ_climb_right_high
#qsym_check_axioms leZ_above
#qsym_check_axioms ltZ_above
#qsym_check_axioms leZ_lower_above
#qsym_check_axioms ltZ_lower_above
#qsym_check_axioms leZ_climb_above
#qsym_check_axioms ltZ_climb_above
#qsym_check_axioms leZ_climb_right_above
#qsym_check_axioms ltZ_climb_right_above

end QSym.Phase
