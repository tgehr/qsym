import QSym.RecursionPascal
import QSym.Summation

/-! Recursions on the naturals whose value at n+1 is a times the value at n and
a term h(n+1), with a value c at 0: their values are
c·a^n + ∑ i<n, a^i·h(n-i), also where c or some h(i) are missing. -/

set_option linter.unusedSectionVars false
namespace QSym.Recursion
attribute [local instance] Classical.propDecidable

variable {α : Type}

private theorem finite_scale [CommSemiring α] (a : α) (s : Finset ℕ) (f : ℕ → Option α) :
    Summation.finite s (fun i => Value.mul (some a) (f i)) = Value.mul (some a) (Summation.finite s f) := by
  have hd (i : ℕ) : (Value.mul (some a) (f i)).isSome = (f i).isSome := by cases f i <;> rfl
  have hv (i : ℕ) : (Value.mul (some a) (f i)).getD 0 = a * (f i).getD 0 := by cases f i <;> simp [Value.mul]
  unfold Summation.finite
  simp only [hd, hv]
  by_cases h : ∀ i ∈ s, (f i).isSome
  · rw [if_pos h, if_pos h, ← Finset.mul_sum]; rfl
  · rw [if_neg h, if_neg h]; rfl

private theorem finite_first [CommSemiring α] (n : ℕ) (f : ℕ → Option α) :
    Summation.finite (Finset.range (n+1)) f = Value.add (f 0) (Summation.finite (Finset.range n) (fun i => f (i+1))) := by
  unfold Summation.finite
  have hd : (∀ i ∈ Finset.range (n+1), (f i).isSome) ↔ (f 0).isSome ∧ ∀ i ∈ Finset.range n, (f (i+1)).isSome := by
    constructor
    · intro h; exact ⟨h 0 (by simp), fun i hi => h (i+1) (by simpa using hi)⟩
    · rintro ⟨h0, h⟩ i hi
      cases i with
      | zero => exact h0
      | succ i => exact h i (by simpa using hi)
  by_cases h : (f 0).isSome ∧ ∀ i ∈ Finset.range n, (f (i+1)).isSome
  · rw [if_pos (hd.mpr h), if_pos h.2, Finset.sum_range_succ', _root_.add_comm]
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h.1
    rw [hx]; rfl
  · rw [if_neg (fun k => h (hd.mp k))]
    cases h0 : f 0 with
    | none => rfl
    | some x =>
      rw [if_neg (fun k => h ⟨by rw [h0]; rfl, k⟩)]; rfl

private theorem finite_same [AddCommMonoid α] {s : Finset ℕ} {f g : ℕ → Option α} (h : ∀ i ∈ s, f i = g i) :
    Summation.finite s f = Summation.finite s g := by
  unfold Summation.finite
  have hd : (∀ i ∈ s, (f i).isSome) ↔ ∀ i ∈ s, (g i).isSome :=
    ⟨fun k i hi => h i hi ▸ k i hi, fun k i hi => (h i hi).symm ▸ k i hi⟩
  by_cases k : ∀ i ∈ s, (f i).isSome
  · rw [if_pos k, if_pos (hd.mp k)]; exact congrArg some (Finset.sum_congr rfl fun i hi => by rw [h i hi])
  · rw [if_neg k, if_neg (fun j => k (hd.mpr j))]

private theorem step_value [CommSemiring α] (a : α) (C : Option α) (h : Option ℕ → Option α) (n : ℕ) :
    Value.add (Value.mul (some a) (Value.add (Value.mul C (some (a^n)))
      (Summation.finite (Finset.range n) fun i => Value.mul (some (a^i)) (h (some (n-i)))))) (h (some (n+1))) =
    Value.add (Value.mul C (some (a^(n+1))))
      (Summation.finite (Finset.range (n+1)) fun i => Value.mul (some (a^i)) (h (some (n+1-i)))) := by
  rw [finite_first]
  have hf : (fun i => Value.mul (some (a^(i+1))) (h (some (n+1-(i+1))))) =
      fun i => Value.mul (some a) (Value.mul (some (a^i)) (h (some (n-i)))) := by
    funext i
    rw [show n+1-(i+1) = n-i by omega]
    cases h (some (n-i)) with
    | none => rfl
    | some x => exact congrArg some (by rw [pow_succ']; ring)
  have h0 : Value.mul (some (a^0)) (h (some (n+1-0))) = h (some (n+1)) := by
    rw [pow_zero, Nat.sub_zero]; cases h (some (n+1)) <;> simp [Value.mul]
  rw [hf, finite_scale, h0]
  generalize Summation.finite (Finset.range n) (fun i => Value.mul (some (a^i)) (h (some (n-i)))) = S
  generalize h (some (n+1)) = y
  cases C <;> cases S <;> cases y <;> first | rfl | exact congrArg some (by rw [pow_succ]; ring)

theorem power_complex (x : ℂ) (m : ℕ) : Functions.powCN.apply (some x) (some m) = some (x^m) := by simp [Function2.apply, Functions.powCN]

/-! A value that is a·x+r, by its sums and its products with terms, for a value
x: the products of x with their factors and the other terms, gathered. -/
section Split
variable [CommSemiring α] {add mul : Option α → Option α → Option α} {E F a a' x r r' : Option α}

private theorem add_left (p q s : Option α) : Value.add p (Value.add q s) = Value.add q (Value.add p s) := by
  cases p <;> cases q <;> cases s <;> simp [Value.add, _root_.add_left_comm]
private theorem add_nested (p q s : Option α) : Value.add (Value.add p q) s = Value.add p (Value.add q s) := by
  cases p <;> cases q <;> cases s <;> simp [Value.add, _root_.add_assoc]
private theorem add_turned (p q : Option α) : Value.add p q = Value.add q p := by
  cases p <;> cases q <;> simp [Value.add, _root_.add_comm]
private theorem factors_sum (a a' x : Option α) : Value.add (Value.mul a x) (Value.mul a' x) = Value.mul (Value.add a a') x := by
  cases a <;> cases a' <;> cases x <;> simp [Value.add, Value.mul, add_mul]

theorem split_first (h : E = mul a x) (h' : F = r) : add E F = add (mul a x) r := by subst h h'; rfl

theorem split_last (ha : add = Value.add) (h : E = r) (h' : F = mul a x) : add E F = add (mul a x) r := by
  subst ha h h'; exact add_turned _ _

theorem split_first_both (ha : add = Value.add) (hm : mul = Value.mul) (h : E = mul a x) (h' : F = add (mul a' x) r) :
    add E F = add (mul (add a a') x) r := by
  subst ha hm h h'; rw [← add_nested, factors_sum]

theorem split_both_first (ha : add = Value.add) (hm : mul = Value.mul) (h : E = add (mul a x) r) (h' : F = mul a' x) :
    add E F = add (mul (add a a') x) r := by
  subst ha hm h h'; rw [add_nested, add_turned r, ← add_nested, factors_sum]

theorem split_rest_both (ha : add = Value.add) (h : E = r') (h' : F = add (mul a x) r) : add E F = add (mul a x) (add r' r) := by
  subst ha h h'; exact add_left _ _ _

theorem split_both_rest (ha : add = Value.add) (h : E = add (mul a x) r) (h' : F = r') : add E F = add (mul a x) (add r r') := by
  subst ha h h'; exact add_nested _ _ _

theorem split_both (ha : add = Value.add) (hm : mul = Value.mul) (h : E = add (mul a x) r) (h' : F = add (mul a' x) r') :
    add E F = add (mul (add a a') x) (add r r') := by
  subst ha hm h h'; rw [add_nested, add_left r, ← add_nested, factors_sum]

theorem split_scale_before (ha : add = Value.add) (hm : mul = Value.mul) (c : Option α) (h : E = add (mul a x) r) :
    mul c E = add (mul (mul c a) x) (mul c r) := by
  subst ha hm h
  cases c <;> cases a <;> cases x <;> cases r <;> simp [Value.add, Value.mul, mul_add, mul_assoc]

theorem split_scale_after (ha : add = Value.add) (hm : mul = Value.mul) (c : Option α) (h : E = add (mul a x) r) :
    mul E c = add (mul (mul c a) x) (mul r c) := by
  subst ha hm h
  cases c <;> cases a <;> cases x <;> cases r <;> simp [Value.add, Value.mul]
  ring

end Split

theorem one_at {β : Type} {X : Option ℕ} {x : ℕ} (h : X = some x) (F : ℕ → Option β) : X.bind F = F x := by rw [h]; rfl

/-- The values of a recursion with an affine step, for a value at 0 and terms
that may be missing. The term is a function of the argument. -/
theorem affine_value [CommSemiring α] {p : Program ℕ α α} {add mul : Option α → Option α → Option α}
    {pow : Option α → Option ℕ → Option α} {A C : Option α} {h : Option ℕ → Option α}
    (ha : add = Value.add) (hm : mul = Value.mul) (hp : ∀ x m, pow (some x) (some m) = some (x^m))
    (hA : Binding.definedValue A = some true) (h0 : ∀ g, p.eval g 0 = C)
    (hs : ∀ g n, p.eval g (n+1) = add (mul A (g n)) (h (Functions.addN.apply (some n) (some 1)))) (n : ℕ) :
    FixedPoint.value p.functional n = add (mul C (pow A (some n)))
      (Summation.rangeValue (some fun i => mul (pow A (some i)) (h (Functions.subN.apply (some n) (some i)))) (some n)) := by
  subst ha hm
  obtain ⟨a, rfl⟩ := Option.isSome_iff_exists.mp (Option.some.inj hA)
  have hsub (n : ℕ) : Summation.rangeValue (some fun i => Value.mul (pow (some a) (some i)) (h (Functions.subN.apply (some n) (some i)))) (some n) =
      Summation.finite (Finset.range n) fun i => Value.mul (some (a^i)) (h (some (n-i))) := by
    refine finite_same fun i hi => ?_
    have hi' : i ≤ n := Nat.le_of_lt (Finset.mem_range.mp hi)
    simp [hp, Function2.apply, Functions.subN, hi']
  rw [hsub n, hp]
  induction n with
  | zero =>
    rw [← p.unfold, h0]
    cases C <;> simp [Summation.finite, Value.add, Value.mul]
  | succ n ih =>
    rw [← p.unfold, hs, ih, nat_successor]
    exact step_value a C h n

end QSym.Recursion
