import QSym.Accumulate
import QSym.Binomial

/-! Recursions on two naturals whose rows are those of Pascal's triangle:
c at (0,0) and 0 at (0,k+1), b times the value at (n,0) at (n+1,0), and at
(n+1,k+1) the sum of a times the value at (n,k) and b times the one at
(n,k+1). Their values are c·choose(n,k)·a^k·b^(n-k). -/

set_option linter.unusedSectionVars false
namespace QSym.Recursion

variable {α σ : Type}

theorem pascal_value [CommSemiring α] (p : Program σ α α) (S : ℕ → ℕ → σ) (a b c : α)
    (h00 : ∀ g, p.eval g (S 0 0) = some c) (h0 : ∀ g k, p.eval g (S 0 (k+1)) = some 0)
    (hn : ∀ g n, g (S n 0) = some (c * b^n) → p.eval g (S (n+1) 0) = some (c * b^(n+1)))
    (hs : ∀ g n k, p.eval g (S (n+1) (k+1)) =
      Value.add (Value.mul (some a) (g (S n k))) (Value.mul (some b) (g (S n (k+1))))) (n : ℕ) :
    ∀ k, FixedPoint.value p.functional (S n k) = some (c * ((n.choose k : α) * (a^k * b^(n-k)))) := by
  induction n with
  | zero =>
    intro k
    rw [← p.unfold]
    cases k with
    | zero => rw [h00]; simp
    | succ k => rw [h0]; simp
  | succ n ih =>
    intro k
    rw [← p.unfold]
    cases k with
    | zero => rw [hn _ n (by rw [ih 0]; simp)]; simp
    | succ k =>
      rw [hs, ih k, ih (k+1)]
      show some (a * (c * ((n.choose k : α) * (a^k * b^(n-k)))) + b * (c * ((n.choose (k+1) : α) * (a^(k+1) * b^(n-(k+1)))))) = _
      refine congrArg some ?_
      rw [Nat.choose_succ_succ, Nat.cast_add, show n + 1 - (k + 1) = n - k by omega]
      by_cases h : k < n
      · rw [show n - k = (n - (k+1)) + 1 by omega]; ring
      · rw [Nat.choose_eq_zero_of_lt (show n < k + 1 by omega), Nat.cast_zero]; ring

/-- Rows as those of Pascal's triangle, for values that may be missing. -/
structure PascalRows [CommSemiring α] (p : Program σ α α) (S : ℕ → ℕ → σ)
    (add mul : Option α → Option α → Option α) (A B C : Option α) : Prop where
  add_eq : add = Value.add
  mul_eq : mul = Value.mul
  first : Binding.definedValue A = some true
  second : Binding.definedValue B = some true
  start : Binding.definedValue C = some true
  origin : ∀ g, p.eval g (S 0 0) = C
  outside : ∀ g k, p.eval g (S 0 (k+1)) = some 0
  edge : (∀ g n, p.eval g (S (n+1) 0) = mul B (g (S n 0))) ∨ (B = some 1 ∧ ∀ g n, p.eval g (S (n+1) 0) = C)
  inside : ∀ g n k, p.eval g (S (n+1) (k+1)) = add (mul A (g (S n k))) (mul B (g (S n (k+1))))

private theorem there {x : Option α} (h : Binding.definedValue x = some true) : ∃ v, x = some v :=
  Option.isSome_iff_exists.mp (Option.some.inj h)

theorem PascalRows.value [CommSemiring α] {p : Program σ α α} {S : ℕ → ℕ → σ}
    {add mul : Option α → Option α → Option α} {A B C : Option α} (h : PascalRows p S add mul A B C) :
    ∃ a b c, A = some a ∧ B = some b ∧ C = some c ∧
      ∀ n k, FixedPoint.value p.functional (S n k) = some (c * ((n.choose k : α) * (a^k * b^(n-k)))) := by
  obtain ⟨ha, hm, hA, hB, hC, h00, h0, hn, hs⟩ := h
  obtain ⟨a, rfl⟩ := there hA
  obtain ⟨b, rfl⟩ := there hB
  obtain ⟨c, rfl⟩ := there hC
  subst ha hm
  refine ⟨a, b, c, rfl, rfl, rfl, pascal_value p S a b c h00 h0 (fun g n hg => ?_) hs⟩
  rcases hn with hn | ⟨hb, hn⟩
  · rw [hn, hg]; exact congrArg some (by rw [pow_succ]; ring)
  · rw [hn, Option.some.inj hb]; simp

/-! A value that is linear in two others, by its sums and its products with
factors: the products of these with their factors, gathered. -/
section Combination
variable [CommSemiring α] {add mul : Option α → Option α → Option α} {E F a b a' b' x y : Option α}

theorem unit_factor (hm : mul = Value.mul) {o : Option α} (ho : o = some 1) (h : E = x) : E = mul o x := by
  subst hm ho h; cases E <;> simp [Value.mul]

theorem mul_order (hm : mul = Value.mul) (x c : Option α) : mul x c = mul c x := by
  subst hm; cases x <;> cases c <;> simp [Value.mul, mul_comm]

theorem scale_before (hm : mul = Value.mul) (c : Option α) (h : E = mul a x) : mul c E = mul (mul c a) x := by
  subst hm h; cases c <;> cases a <;> cases x <;> simp [Value.mul, mul_assoc]

theorem scale_after (hm : mul = Value.mul) (c : Option α) (h : E = mul a x) : mul E c = mul (mul c a) x :=
  (mul_order hm E c).trans (scale_before hm c h)

theorem scale_both_before (ha : add = Value.add) (hm : mul = Value.mul) (c : Option α) (h : E = add (mul a x) (mul b y)) :
    mul c E = add (mul (mul c a) x) (mul (mul c b) y) := by
  subst ha hm h
  cases c <;> cases a <;> cases x <;> cases b <;> cases y <;> simp [Value.mul, Value.add]
  ring

theorem scale_both_after (ha : add = Value.add) (hm : mul = Value.mul) (c : Option α) (h : E = add (mul a x) (mul b y)) :
    mul E c = add (mul (mul c a) x) (mul (mul c b) y) :=
  (mul_order hm E c).trans (scale_both_before ha hm c h)

theorem join_same (ha : add = Value.add) (hm : mul = Value.mul) (h : E = mul a x) (h' : F = mul a' x) :
    add E F = mul (add a a') x := by
  subst ha hm h h'
  cases a <;> cases a' <;> cases x <;> simp [Value.mul, Value.add, add_mul]

theorem join_pair (h : E = mul a x) (h' : F = mul b y) : add E F = add (mul a x) (mul b y) := by subst h h'; rfl

theorem join_swap (ha : add = Value.add) (h : E = mul b y) (h' : F = mul a x) : add E F = add (mul a x) (mul b y) := by
  subst ha h h'; cases mul b y <;> cases mul a x <;> simp [Value.add, add_comm]

private theorem add_shuffle (p q r : Option α) : Value.add p (Value.add q r) = Value.add (Value.add p q) r := by
  cases p <;> cases q <;> cases r <;> simp [Value.add, add_assoc]
private theorem add_swap (p q : Option α) : Value.add p q = Value.add q p := by
  cases p <;> cases q <;> simp [Value.add, add_comm]

theorem join_first_both (ha : add = Value.add) (hm : mul = Value.mul) (h : E = mul a x) (h' : F = add (mul a' x) (mul b y)) :
    add E F = add (mul (add a a') x) (mul b y) := by
  rw [← join_same ha hm (rfl : mul a x = _) (rfl : mul a' x = _), h, h', ha]; exact add_shuffle _ _ _

theorem join_both_first (ha : add = Value.add) (hm : mul = Value.mul) (h : E = add (mul a x) (mul b y)) (h' : F = mul a' x) :
    add E F = add (mul (add a' a) x) (mul b y) := by
  rw [← join_first_both ha hm h' h, ha]; exact add_swap _ _

theorem join_both_second (ha : add = Value.add) (hm : mul = Value.mul) (h : E = add (mul a x) (mul b y)) (h' : F = mul b' y) :
    add E F = add (mul a x) (mul (add b b') y) := by
  rw [← join_same ha hm (rfl : mul b y = _) (rfl : mul b' y = _), h, h', ha]; exact (add_shuffle _ _ _).symm

theorem join_second_both (ha : add = Value.add) (hm : mul = Value.mul) (h : E = mul b y) (h' : F = add (mul a x) (mul b' y)) :
    add E F = add (mul a x) (mul (add b' b) y) := by
  rw [← join_both_second ha hm h' h, ha]; exact add_swap _ _

theorem join_both_both (ha : add = Value.add) (hm : mul = Value.mul) (h : E = add (mul a x) (mul b y)) (h' : F = add (mul a' x) (mul b' y)) :
    add E F = add (mul (add a a') x) (mul (add b b') y) := by
  subst ha hm h h'
  cases a <;> cases x <;> cases b <;> cases y <;> cases a' <;> cases b' <;> simp [Value.mul, Value.add]
  ring

theorem coefficient_eq (h : a' = a) {x' : Option α} (hx : x' = x) : mul a' x' = mul a x := by subst h hx; rfl
theorem coefficients_eq (h : a' = a) (h' : b' = b) {x' y' : Option α} (hx : x' = x) (hy : y' = y) :
    add (mul a' x') (mul b' y') = add (mul a x) (mul b y) := by subst h h' hx hy; rfl
end Combination

variable [CommSemiring α] {p : Program σ α α} {S : ℕ → ℕ → σ} {add mul : Option α → Option α → Option α}
  {A B C : Option α} {cast : Option ℕ → Option α} {pow : Option α → Option ℕ → Option α}

/-- With both factors one, the binomial coefficient alone. -/
theorem pascal_unit (h : PascalRows p S add mul A B C) (e : B = some 1) (e' : A = B) (hc : ∀ m, cast (some m) = some (m : α)) (n k : ℕ) :
    FixedPoint.value p.functional (S n k) = mul C (cast (Binding.chooseValue (some n) (some k))) := by
  have hm := h.mul_eq
  obtain ⟨a, b, c, rfl, rfl, rfl, hv⟩ := h.value
  cases Option.some.inj e
  cases Option.some.inj e'
  subst hm
  rw [hv, show Binding.chooseValue (some n) (some k) = some (n.choose k) from rfl, hc]
  refine congrArg some (congrArg (c * ·) ?_)
  rw [one_pow, one_pow, mul_one, mul_one]

/-- With equal factors, their powers are those of n alone. -/
theorem pascal_same (h : PascalRows p S add mul A B C) (e : A = B) (hc : ∀ m, cast (some m) = some (m : α))
    (hp : ∀ x m, pow (some x) (some m) = some (x^m)) (n k : ℕ) :
    FixedPoint.value p.functional (S n k) = mul C (mul (cast (Binding.chooseValue (some n) (some k))) (pow A (some n))) := by
  have hm := h.mul_eq
  obtain ⟨a, b, c, rfl, rfl, rfl, hv⟩ := h.value
  cases Option.some.inj e
  subst hm
  rw [hv, hp, show Binding.chooseValue (some n) (some k) = some (n.choose k) from rfl, hc]
  refine congrArg some (congrArg (c * ·) ?_)
  show _ = (n.choose k : α) * a^n
  by_cases hk : k ≤ n
  · rw [← pow_add, Nat.add_sub_cancel' hk]
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, zero_mul]

/-- With a = r·b, the powers of r at k and of b at n. -/
theorem pascal_ratio {R : Option α} (h : PascalRows p S add mul A B C) (hr : Binding.definedValue R = some true)
    (e : A = mul R B) (hc : ∀ m, cast (some m) = some (m : α)) (hp : ∀ x m, pow (some x) (some m) = some (x^m)) (n k : ℕ) :
    FixedPoint.value p.functional (S n k) =
      mul C (mul (cast (Binding.chooseValue (some n) (some k))) (mul (pow R (some k)) (pow B (some n)))) := by
  have hm := h.mul_eq
  obtain ⟨a, b, c, rfl, rfl, rfl, hv⟩ := h.value
  obtain ⟨r, rfl⟩ := there hr
  subst hm
  have e' : a = r * b := Option.some.inj e
  subst e'
  rw [hv, hp, hp, show Binding.chooseValue (some n) (some k) = some (n.choose k) from rfl, hc]
  refine congrArg some (congrArg (c * ·) ?_)
  show _ = (n.choose k : α) * (r^k * b^n)
  by_cases hk : k ≤ n
  · rw [mul_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' hk]
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, zero_mul]

/-- With any factors, where k is at most n. -/
theorem pascal_masked (h : PascalRows p S add mul A B C) (hc : ∀ m, cast (some m) = some (m : α))
    (hp : ∀ x m, pow (some x) (some m) = some (x^m)) (n k : ℕ) :
    FixedPoint.value p.functional (S n k) = Value.mask (Functions.leN.apply (some k) (some n))
      (mul C (mul (cast (Binding.chooseValue (some n) (some k))) (mul (pow A (some k)) (pow B (Functions.subN.apply (some n) (some k)))))) := by
  have hm := h.mul_eq
  obtain ⟨a, b, c, rfl, rfl, rfl, hv⟩ := h.value
  subst hm
  rw [hv]
  by_cases hk : k ≤ n
  · have hl : Functions.leN.apply (some k) (some n) = some true := by simp [Function2.apply, Functions.leN, hk]
    have hd : Functions.subN.apply (some n) (some k) = some (n - k) := by simp [Function2.apply, Functions.subN, hk]
    rw [hl, hd, hp, hp, show Binding.chooseValue (some n) (some k) = some (n.choose k) from rfl, hc]
    rfl
  · have hl : Functions.leN.apply (some k) (some n) = some false := by simp [Function2.apply, Functions.leN, hk]
    rw [hl, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, mul_zero]
    rfl

/-- The value of a function at a state of two naturals that are there. -/
theorem state_at {β : Type} {X Y : Option ℕ} {x y : ℕ} (hx : X = some x) (hy : Y = some y) (F : (Fin 2 → ℕ) → Option β) :
    (Tensor.consValue X (Tensor.consValue Y Tensor.nilValue)).bind F = F (Accumulate.vectorState x y) := by
  subst hx hy; rfl

/-- The value of a function of two naturals that are there, one after the other. -/
theorem two_at {β : Type} {X Y : Option ℕ} {x y : ℕ} (hx : X = some x) (hy : Y = some y) (F : ℕ → ℕ → Option β) :
    ((X.bind fun x => some (F x)).bind fun h => Y.bind h) = F x y := by
  subst hx hy; rfl

theorem by_state {β : Type} {F G : (Fin 2 → ℕ) → Option β}
    (h : ∀ x y, F (Accumulate.vectorState x y) = G (Accumulate.vectorState x y)) : F = G := funext fun s => by
  rw [← Accumulate.vector_state s]; exact h _ _

theorem choose_natural (m : ℕ) : (fun x : Option ℕ => x) (some m) = some ((m : ℕ) : ℕ) := rfl
theorem choose_integer (m : ℕ) : Functions.castNZ.apply (some m) = some ((m : ℕ) : ℤ) := by
  simp [Function1.apply, Functions.castNZ]
theorem choose_rational (m : ℕ) : Functions.castZQ.apply (Functions.castNZ.apply (some m)) = some ((m : ℕ) : ℚ) := by
  simp [Function1.apply, Functions.castNZ, Functions.castZQ]
theorem choose_real (m : ℕ) : Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply (some m))) = some ((m : ℕ) : ℝ) := by
  simp [Function1.apply, Functions.castNZ, Functions.castZQ, Functions.castQR]
theorem power_natural (x m : ℕ) : Functions.powNN.apply (some x) (some m) = some (x^m) := by simp [Function2.apply, Functions.powNN]
theorem power_integer (x : ℤ) (m : ℕ) : Functions.powZN.apply (some x) (some m) = some (x^m) := by simp [Function2.apply, Functions.powZN]
theorem power_rational (x : ℚ) (m : ℕ) : Functions.powQN.apply (some x) (some m) = some (x^m) := by simp [Function2.apply, Functions.powQN]
theorem power_real (x : ℝ) (m : ℕ) : Functions.powRN.apply (some x) (some m) = some (x^m) := by simp [Function2.apply, Functions.powRN]

end QSym.Recursion
