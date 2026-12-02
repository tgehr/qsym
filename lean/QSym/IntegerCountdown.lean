import QSym.Indicator

/-! Recursions on ℤ that count down by one to a threshold c. At or below c
the body is a base row that does not read the recursion; above c it reads the
recursion at the predecessor only. From c on, the values are those of the
recursion on ℕ with the same rows read at c+m: up to c the value is the base
row, and above c the recursion on ℕ at n-c. -/
namespace QSym.IntegerCountdown
open QSym

variable {β : Type}

/-- From the threshold on, the recursion on ℤ is the recursion on ℕ: at c both
read the base row, and each step reads the predecessor on both sides. -/
theorem shift (p : Recursion.Program ℤ β β) (q : Recursion.Program ℕ β β) (c : ℤ)
    (h0 : ∀ (g : ℤ → Option β) (g' : ℕ → Option β), p.eval g (c + ((0 : ℕ) : ℤ)) = q.eval g' 0)
    (hs : ∀ (g : ℤ → Option β) (g' : ℕ → Option β) (m : ℕ), g (c + (m : ℤ)) = g' m →
      p.eval g (c + ((m + 1 : ℕ) : ℤ)) = q.eval g' (m + 1)) (m : ℕ) :
    FixedPoint.value p.functional (c + (m : ℤ)) = FixedPoint.value q.functional m := by
  induction m with
  | zero => rw [← p.unfold, ← q.unfold]; exact h0 _ _
  | succ m ih => rw [← p.unfold, ← q.unfold]; exact hs _ _ m ih

/-- The recursion on ℤ is K: the base row up to the threshold, and the
recursion on ℕ above it. -/
theorem solve (p : Recursion.Program ℤ β β) (q : Recursion.Program ℕ β β) (c : ℤ) (K : ℤ → Option β)
    (h0 : ∀ (g : ℤ → Option β) (g' : ℕ → Option β), p.eval g (c + ((0 : ℕ) : ℤ)) = q.eval g' 0)
    (hs : ∀ (g : ℤ → Option β) (g' : ℕ → Option β) (m : ℕ), g (c + (m : ℤ)) = g' m →
      p.eval g (c + ((m + 1 : ℕ) : ℤ)) = q.eval g' (m + 1))
    (low : ∀ (g : ℤ → Option β) (x : ℤ), x ≤ c → p.eval g x = K x)
    (high : ∀ m : ℕ, K (c + ((m + 1 : ℕ) : ℤ)) = FixedPoint.value q.functional (m + 1)) :
    FixedPoint.value p.functional = K := by
  funext x
  by_cases h : x ≤ c
  · rw [← p.unfold x]; exact low _ x h
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, x = c + ((m + 1 : ℕ) : ℤ) := ⟨(x - c - 1).toNat, by omega⟩
    rw [shift p q c h0 hs (m + 1), high]

/-! Rows of two recursions, node by node: here the recursion on ℤ at c+j
and the recursion on ℕ at j, where the leaves of the latter are those of the
former read at c+j. The indices of the two may have any types. -/

section
variable {ι ι' : Type} {g : ι → Option β} {g' : ι' → Option β} {x : ι} {x' : ι'}

theorem constant {γ : Type} {u : ι → Option γ} {u' : ι' → Option γ} (h : u x = u' x') :
    (Recursion.Program.constant (β := β) u).eval g x = (Recursion.Program.constant (β := β) u').eval g' x' := h

theorem unary {γ δ : Type} {f : Option γ → Option δ} {hn hn' : f none = none}
    {A : Recursion.Program ι β γ} {A' : Recursion.Program ι' β γ} (h : A.eval g x = A'.eval g' x') :
    (Recursion.Program.unary f hn A).eval g x = (Recursion.Program.unary f hn' A').eval g' x' := by
  simp only [Recursion.Program.eval, h]

theorem binary {γ δ ε : Type} {f : Option γ → Option δ → Option ε}
    {hl hl' : ∀ y, f none y = none} {hr hr' : ∀ x, f x none = none}
    {A : Recursion.Program ι β γ} {B : Recursion.Program ι β δ}
    {A' : Recursion.Program ι' β γ} {B' : Recursion.Program ι' β δ}
    (ha : A.eval g x = A'.eval g' x') (hb : B.eval g x = B'.eval g' x') :
    (Recursion.Program.binary f hl hr A B).eval g x = (Recursion.Program.binary f hl' hr' A' B').eval g' x' := by
  simp only [Recursion.Program.eval, ha, hb]

theorem branch {γ : Type} {P : Recursion.Program ι β Bool} {P' : Recursion.Program ι' β Bool}
    {A B : Recursion.Program ι β γ} {A' B' : Recursion.Program ι' β γ}
    (hp : P.eval g x = P'.eval g' x') (ha : A.eval g x = A'.eval g' x') (hb : B.eval g x = B'.eval g' x') :
    (Recursion.Program.branch P A B).eval g x = (Recursion.Program.branch P' A' B').eval g' x' := by
  simp only [Recursion.Program.eval, hp, ha, hb]

/-- A branch whose test fails on both sides: the other branch, whatever the
first reads. -/
theorem branch_off {γ : Type} {P : Recursion.Program ι β Bool} {P' : Recursion.Program ι' β Bool}
    {A B : Recursion.Program ι β γ} {A' B' : Recursion.Program ι' β γ}
    (hp : P.eval g x = P'.eval g' x') (hf : P.eval g x = some false) (hb : B.eval g x = B'.eval g' x') :
    (Recursion.Program.branch P A B).eval g x = (Recursion.Program.branch P' A' B').eval g' x' := by
  show (P.eval g x).bind _ = (P'.eval g' x').bind _
  rw [← hp, hf]
  exact hb

/-- Calls at arguments where the recursions agree. -/
theorem call {u : ι → Option ι} {u' : ι' → Option ι'} {y : ι} {y' : ι'}
    (hu : u x = some y) (hu' : u' x' = some y') (hg : g y = g' y') :
    (Recursion.Program.call (.constant u)).eval g x = (Recursion.Program.call (.constant u')).eval g' x' := by
  simp only [Recursion.Program.eval, hu, hu']
  exact hg

end

/-- The predecessor on ℤ above the threshold, and on ℕ. -/
theorem previous (c : ℤ) (m : ℕ) {k : Option ℤ} (hk : k = some (-1)) :
    Functions.addZ.apply (some (c + ((m + 1 : ℕ) : ℤ))) k = some (c + (m : ℤ)) := by
  subst hk
  simp [Function2.apply, Functions.addZ]
  omega

theorem previous_rev (c : ℤ) (m : ℕ) {k : Option ℤ} (hk : k = some (-1)) :
    Functions.addZ.apply k (some (c + ((m + 1 : ℕ) : ℤ))) = some (c + (m : ℤ)) := by
  subst hk
  simp [Function2.apply, Functions.addZ]
  omega

theorem pred (m : ℕ) : Functions.subN.apply (some (m + 1)) (some 1) = some m := by
  simp [Function2.apply, Functions.subN]

/-- The amount -1 as the parser writes it. -/
theorem minus_one : Functions.mulZ.apply (some (-1)) (some 1) = some (-1) := by
  simp [Function2.apply, Functions.mulZ]

/-! Leaves of the recursion on ℕ: those of the recursion on ℤ, with the
index c+m for the state and no recursive function. The state of the new
recursion may have any type. -/

def moveIndex {Γ : List Binding.Ty} {s b g : Binding.Ty}
    (i : Binding.Expr (s :: g :: Γ) (.scalar .integer)) :
    Binding.Substitution (.scalar .integer :: .arrow (.scalar .integer) b :: Γ) (s :: g :: Γ)
  | _, .here => i
  | _, .there .here => .lam (.constant none)
  | _, .there (.there v) => .var (.there (.there v))

theorem moved {Γ : List Binding.Ty} {s b g τ : Binding.Ty}
    (e : Binding.Expr (.scalar .integer :: .arrow (.scalar .integer) b :: Γ) τ)
    (i : Binding.Expr (s :: g :: Γ) (.scalar .integer)) (ξ : QSym.Env)
    (x : Option s.denote) (gv : Option g.denote) (ρ : Binding.Env Γ) :
    (e.subst (moveIndex i)).eval ξ (Binding.Env.cons x (Binding.Env.cons gv ρ)) =
      e.eval ξ (Binding.Env.cons (i.eval ξ (Binding.Env.cons x (Binding.Env.cons gv ρ)))
        (Binding.Env.cons (some (fun _ => none)) ρ)) := by
  rw [Binding.Expr.eval_subst]
  congr 1
  funext τ v
  cases v with
  | here => rfl
  | there v => cases v with
    | here => rfl
    | there v => simp [moveIndex, Binding.Expr.eval, Binding.Env.cons]

/-- A leaf at the index v and its move to the state x, which i reads as v. -/
theorem leaf {Γ : List Binding.Ty} {s b g τ : Binding.Ty}
    (e : Binding.Expr (.scalar .integer :: .arrow (.scalar .integer) b :: Γ) τ)
    (i : Binding.Expr (s :: g :: Γ) (.scalar .integer)) (ξ : QSym.Env)
    (x : Option s.denote) (gv : Option g.denote) (ρ : Binding.Env Γ) {v : ℤ}
    (hi : i.eval ξ (Binding.Env.cons x (Binding.Env.cons gv ρ)) = some v) :
    e.eval ξ (Binding.Env.cons (some v) (Binding.Env.cons (some (fun _ => none)) ρ)) =
      (e.subst (moveIndex i)).eval ξ (Binding.Env.cons x (Binding.Env.cons gv ρ)) := by
  rw [moved, hi]

/-- The index c+j of the leaves. -/
theorem index (c : ℤ) (j : ℕ) {k : Option ℤ} (hk : k = some c) :
    Functions.addZ.apply k (Functions.castNZ.apply (some j)) = some (c + (j : ℤ)) := by
  subst hk
  simp [Function1.apply, Function2.apply, Functions.addZ, Functions.castNZ]

/-- The index n-c of the recursion on ℕ, above the threshold. -/
theorem offset (c : ℤ) (m : ℕ) {k : Option ℤ} (hk : k = some (-c)) :
    Functions.floorN.apply (Functions.castQR.apply (Functions.castZQ.apply
      (Functions.addZ.apply (some (c + ((m + 1 : ℕ) : ℤ))) k))) = some (m + 1) := by
  subst hk
  have h : c + ((m + 1 : ℕ) : ℤ) + -c = ((m + 1 : ℕ) : ℤ) := by omega
  simp only [Function1.apply, Function2.apply, Functions.addZ, Functions.castZQ, Functions.castQR,
    Functions.floorN, Option.some_bind, if_pos trivial, h]
  rw [Int.cast_natCast, Rat.cast_natCast, Nat.floor_natCast]

theorem base_le (c : ℤ) : c + ((0 : ℕ) : ℤ) ≤ c := by omega

/-! The tests of the threshold: n ≤ c, n < c+1, c+1 ≤ n and c < n, up to
the threshold and above it. -/

section
variable {k : Option ℤ} {c x : ℤ}

theorem le_low (hk : k = some c) (hx : x ≤ c) : Value.not (Functions.leZ.apply (some x) k) = some false := by
  subst hk; simp [Function2.apply, Functions.leZ, Value.not, hx]
theorem le_high (hk : k = some c) (m : ℕ) : Functions.leZ.apply (some (c + ((m + 1 : ℕ) : ℤ))) k = some false := by
  subst hk; simp [Function2.apply, Functions.leZ]
theorem le_high_not (hk : k = some c) (m : ℕ) :
    Value.not (Functions.leZ.apply (some (c + ((m + 1 : ℕ) : ℤ))) k) = some true := by
  rw [le_high hk m]; rfl

theorem lt_low (hk : k = some (c + 1)) (hx : x ≤ c) : Value.not (Functions.ltZ.apply (some x) k) = some false := by
  subst hk; simp [Function2.apply, Functions.ltZ, Value.not]; omega
theorem lt_high (hk : k = some (c + 1)) (m : ℕ) : Functions.ltZ.apply (some (c + ((m + 1 : ℕ) : ℤ))) k = some false := by
  subst hk; simp [Function2.apply, Functions.ltZ]
theorem lt_high_not (hk : k = some (c + 1)) (m : ℕ) :
    Value.not (Functions.ltZ.apply (some (c + ((m + 1 : ℕ) : ℤ))) k) = some true := by
  rw [lt_high hk m]; rfl

theorem ge_low (hk : k = some (c + 1)) (hx : x ≤ c) : Functions.leZ.apply k (some x) = some false := by
  subst hk; simp [Function2.apply, Functions.leZ]; omega
theorem ge_high (hk : k = some (c + 1)) (m : ℕ) : Functions.leZ.apply k (some (c + ((m + 1 : ℕ) : ℤ))) = some true := by
  subst hk; simp [Function2.apply, Functions.leZ]
theorem ge_high_not (hk : k = some (c + 1)) (m : ℕ) :
    Value.not (Functions.leZ.apply k (some (c + ((m + 1 : ℕ) : ℤ)))) = some false := by
  rw [ge_high hk m]; rfl

theorem gt_low (hk : k = some c) (hx : x ≤ c) : Functions.ltZ.apply k (some x) = some false := by
  subst hk; simp [Function2.apply, Functions.ltZ]; omega
theorem gt_high (hk : k = some c) (m : ℕ) : Functions.ltZ.apply k (some (c + ((m + 1 : ℕ) : ℤ))) = some true := by
  subst hk; simp [Function2.apply, Functions.ltZ]
theorem gt_high_not (hk : k = some c) (m : ℕ) :
    Value.not (Functions.ltZ.apply k (some (c + ((m + 1 : ℕ) : ℤ)))) = some false := by
  rw [gt_high hk m]; rfl

/-! The same tests read at c+j are tests of j=0, as the solvers on ℕ take
them: `¬(j≠0)` for the base row and its negation for the step row. -/

theorem le_base (hk : k = some c) (j : ℕ) :
    Functions.leZ.apply (some (c + (j : ℤ))) k = Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply (some j))) := by
  subst hk; simp [Function1.apply, Function2.apply, Functions.leZ, Functions.nonzeroZ, Functions.castNZ, Value.not]
theorem le_step (hk : k = some c) (j : ℕ) :
    Value.not (Functions.leZ.apply (some (c + (j : ℤ))) k) =
      Value.not (Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply (some j)))) := by
  rw [le_base hk j]
theorem lt_base (hk : k = some (c + 1)) (j : ℕ) :
    Functions.ltZ.apply (some (c + (j : ℤ))) k = Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply (some j))) := by
  subst hk; simp [Function1.apply, Function2.apply, Functions.ltZ, Functions.nonzeroZ, Functions.castNZ, Value.not]
theorem lt_step (hk : k = some (c + 1)) (j : ℕ) :
    Value.not (Functions.ltZ.apply (some (c + (j : ℤ))) k) =
      Value.not (Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply (some j)))) := by
  rw [lt_base hk j]
theorem ge_step (hk : k = some (c + 1)) (j : ℕ) :
    Functions.leZ.apply k (some (c + (j : ℤ))) = Value.not (Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply (some j)))) := by
  subst hk
  cases j with
  | zero => simp [Function1.apply, Function2.apply, Functions.leZ, Functions.nonzeroZ, Functions.castNZ, Value.not]
  | succ j => simp [Function1.apply, Function2.apply, Functions.leZ, Functions.nonzeroZ, Functions.castNZ, Value.not]; omega
theorem ge_base (hk : k = some (c + 1)) (j : ℕ) :
    Value.not (Functions.leZ.apply k (some (c + (j : ℤ)))) = Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply (some j))) := by
  rw [ge_step hk j]; cases j <;> simp [Function1.apply, Functions.nonzeroZ, Functions.castNZ, Value.not]
theorem gt_step (hk : k = some c) (j : ℕ) :
    Functions.ltZ.apply k (some (c + (j : ℤ))) = Value.not (Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply (some j)))) := by
  subst hk
  cases j with
  | zero => simp [Function1.apply, Function2.apply, Functions.ltZ, Functions.nonzeroZ, Functions.castNZ, Value.not]
  | succ j => simp [Function1.apply, Function2.apply, Functions.ltZ, Functions.nonzeroZ, Functions.castNZ, Value.not]; omega
theorem gt_base (hk : k = some c) (j : ℕ) :
    Value.not (Functions.ltZ.apply k (some (c + (j : ℤ)))) = Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply (some j))) := by
  rw [gt_step hk j]; cases j <;> simp [Function1.apply, Functions.nonzeroZ, Functions.castNZ, Value.not]

end

/-! The value as read: the base row with the step row off up to the
threshold, the recursion on ℕ with the base row off above it. -/

theorem mask_off {γ : Type} [Zero γ] {s s' : Option Bool} {a a' : Option γ}
    (h : s = some false) (h' : s' = some false) : Value.mask s a = Value.mask s' a' := by
  rw [h, h']; rfl

theorem low {γ : Type} [Zero γ] (add : Option γ → Option γ → Option γ) {u u' : Option γ}
    {s s' : Option Bool} {a a' : Option γ} (hu : u = u') (hs : s = some false) (hs' : s' = some false) :
    add u (Value.mask s a) = add u' (Value.mask s' a') := by
  rw [hu, mask_off hs hs']

theorem low_rev {γ : Type} [Zero γ] (add : Option γ → Option γ → Option γ) {u u' : Option γ}
    {s s' : Option Bool} {a a' : Option γ} (hu : u = u') (hs : s = some false) (hs' : s' = some false) :
    add (Value.mask s a) u = add (Value.mask s' a') u' := by
  rw [hu, mask_off hs hs']

theorem high {γ : Type} [Zero γ] (add : Option γ → Option γ → Option γ) (hadd : ∀ y, add (some 0) y = y)
    {u : Option γ} {t s : Option Bool} {a : Option γ} {i : Option ℕ} {G : ℕ → Option γ} {k : ℕ}
    (hu : u = Value.mask t a) (ht : t = some false) (hs : s = some true) (hi : i = some k) :
    add u (Value.mask s (i.bind G)) = G k := by
  subst hu ht hs hi
  exact hadd _

theorem high_rev {γ : Type} [Zero γ] (add : Option γ → Option γ → Option γ) (hadd : ∀ y, add y (some 0) = y)
    {u : Option γ} {t s : Option Bool} {a : Option γ} {i : Option ℕ} {G : ℕ → Option γ} {k : ℕ}
    (hu : u = Value.mask t a) (ht : t = some false) (hs : s = some true) (hi : i = some k) :
    add (Value.mask s (i.bind G)) u = G k := by
  subst hu ht hs hi
  exact hadd _

/-! Zero added on either side, in ℕ, ℤ and ℚ; in ℝ and ℂ it is
`Value.add_zero_left`. -/

theorem addN_zero (y : Option ℕ) : Functions.addN.apply (some 0) y = y := by
  cases y <;> simp [Function2.apply, Functions.addN]
theorem addN_zero_rev (y : Option ℕ) : Functions.addN.apply y (some 0) = y := by
  cases y <;> simp [Function2.apply, Functions.addN]
theorem addZ_zero (y : Option ℤ) : Functions.addZ.apply (some 0) y = y := by
  cases y <;> simp [Function2.apply, Functions.addZ]
theorem addZ_zero_rev (y : Option ℤ) : Functions.addZ.apply y (some 0) = y := by
  cases y <;> simp [Function2.apply, Functions.addZ]
theorem addQ_zero (y : Option ℚ) : Functions.addQ.apply (some 0) y = y := by
  cases y <;> simp [Function2.apply, Functions.addQ]
theorem addQ_zero_rev (y : Option ℚ) : Functions.addQ.apply y (some 0) = y := by
  cases y <;> simp [Function2.apply, Functions.addQ]

#qsym_check_axioms shift
#qsym_check_axioms solve
#qsym_check_axioms constant
#qsym_check_axioms unary
#qsym_check_axioms binary
#qsym_check_axioms branch
#qsym_check_axioms branch_off
#qsym_check_axioms call
#qsym_check_axioms previous
#qsym_check_axioms previous_rev
#qsym_check_axioms pred
#qsym_check_axioms minus_one
#qsym_check_axioms moved
#qsym_check_axioms leaf
#qsym_check_axioms index
#qsym_check_axioms offset
#qsym_check_axioms base_le
#qsym_check_axioms le_low
#qsym_check_axioms le_high
#qsym_check_axioms le_high_not
#qsym_check_axioms lt_low
#qsym_check_axioms lt_high
#qsym_check_axioms lt_high_not
#qsym_check_axioms ge_low
#qsym_check_axioms ge_high
#qsym_check_axioms ge_high_not
#qsym_check_axioms gt_low
#qsym_check_axioms gt_high
#qsym_check_axioms gt_high_not
#qsym_check_axioms le_base
#qsym_check_axioms le_step
#qsym_check_axioms lt_base
#qsym_check_axioms lt_step
#qsym_check_axioms ge_base
#qsym_check_axioms ge_step
#qsym_check_axioms gt_base
#qsym_check_axioms gt_step
#qsym_check_axioms mask_off
#qsym_check_axioms low
#qsym_check_axioms low_rev
#qsym_check_axioms high
#qsym_check_axioms high_rev
#qsym_check_axioms addN_zero
#qsym_check_axioms addN_zero_rev
#qsym_check_axioms addZ_zero
#qsym_check_axioms addZ_zero_rev
#qsym_check_axioms addQ_zero
#qsym_check_axioms addQ_zero_rev

end QSym.IntegerCountdown
