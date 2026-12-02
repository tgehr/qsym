import QSym.SummationExponential

/-!
A recursion on ℕ whose step is, up to the order of its factors, a rest times
a map that takes sums to products at a forcing term: `f(0) = a` and
`f(n) = R(f)(n) · e(h(n))`, where the rest R reads the recursion once, at the
previous index, as a factor. The recursion is the recursion with the rest
alone as its step, times `e(∑_{k<n} h(k+1))`: the exponential of each step
comes out of the product.
-/

set_option linter.unusedSectionVars false
namespace QSym.Summation

section Split
variable {α β : Type} [AddCommMonoid α] [CommMonoid α] [AddCommMonoid β] [TopologicalSpace β] [T2Space β]
variable (add : Option α → Option α → Option α)
variable (ha : ∀ a b, add a b = a.bind (fun a => b.map (fun b => a+b)))
variable (sum : Option β → Option β → Option β)
variable (hs : ∀ a b, sum a b = a.bind (fun a => b.map (fun b => a+b)))
variable (mul : Option α → Option α → Option α)
variable (hm : ∀ a b, mul a b = a.bind (fun a => b.map (fun b => a*b)))
variable (exp : Option β → Option α) (e : β → α) (he : ∀ x, exp x = x.map e)
variable (he0 : e 0 = 1) (hadd : ∀ x y, e (x + y) = e x * e y)

/-- A recursion on ℕ with base a and step S, read for the recursion g. -/
noncomputable def splitStep (a : Option α) (S : (ℕ → Option α) → ℕ → Option α)
    (g : ℕ → Option α) (n : ℕ) : Option α :=
  let p := Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply (some n)))
  add (Value.mask p a) (Value.mask (Value.not p) (S g n))

include ha in
theorem splitStep_zero (a : Option α) (S : (ℕ → Option α) → ℕ → Option α) (g : ℕ → Option α) :
    splitStep add a S g 0 = a := by
  simp [splitStep, Function1.apply, Functions.castNZ, Functions.nonzeroZ, Value.not, Value.mask, ha]

include ha in
theorem splitStep_succ (a : Option α) (S : (ℕ → Option α) → ℕ → Option α) (g : ℕ → Option α) (n : ℕ) :
    splitStep add a S g (n+1) = S g (n+1) := by
  have ht : Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply (some (n+1)))) = some false := by
    have hn : (↑n + 1 : ℤ) ≠ 0 := by omega
    simp [Function1.apply, Functions.nonzeroZ, Functions.castNZ, Value.not, hn]
  unfold splitStep
  rw [ht]
  simp only [Value.not, Value.mask, Option.map_some, Bool.not_false]
  cases S g (n+1) <;> simp [ha]

/-! The rest A·C times the exponential X, from the step as written. -/

include hm in
theorem assoc_ax_c (A X C : Option α) : mul (mul A X) C = mul (mul A C) X := by
  simp only [hm]; cases A <;> cases X <;> cases C <;> simp [mul_right_comm]
include hm in
theorem assoc_xa_c (A X C : Option α) : mul (mul X A) C = mul (mul A C) X := by
  simp only [hm]; cases A <;> cases X <;> cases C <;> simp [mul_comm, mul_left_comm, mul_assoc]
include hm in
theorem assoc_c_ax (A X C : Option α) : mul C (mul A X) = mul (mul A C) X := by
  simp only [hm]; cases A <;> cases X <;> cases C <;> simp [mul_comm, mul_left_comm, mul_assoc]
include hm in
theorem assoc_c_xa (A X C : Option α) : mul C (mul X A) = mul (mul A C) X := by
  simp only [hm]; cases A <;> cases X <;> cases C <;> simp [mul_comm, mul_left_comm, mul_assoc]
include hm in
theorem assoc_a_xc (A X C : Option α) : mul A (mul X C) = mul (mul A C) X := by
  simp only [hm]; cases A <;> cases X <;> cases C <;> simp [mul_comm, mul_left_comm, mul_assoc]
include hm in
theorem assoc_a_cx (A X C : Option α) : mul A (mul C X) = mul (mul A C) X := by
  simp only [hm]; cases A <;> cases X <;> cases C <;> simp [mul_comm, mul_left_comm, mul_assoc]
include hm in
theorem assoc_xc_a (A X C : Option α) : mul (mul X C) A = mul (mul A C) X := by
  simp only [hm]; cases A <;> cases X <;> cases C <;> simp [mul_comm, mul_left_comm, mul_assoc]
include hm in
theorem assoc_cx_a (A X C : Option α) : mul (mul C X) A = mul (mul A C) X := by
  simp only [hm]; cases A <;> cases X <;> cases C <;> simp [mul_comm, mul_left_comm, mul_assoc]

include ha hs hm he he0 hadd in
/-- The recursion with step S is the recursion with the rest R alone as its
step, times the exponential of the prefix sums of the forcing, where S is R
times the exponential of the forcing, and R the scale A times the call. -/
theorem solve_exp_split (p q : Recursion.Program ℕ α α) (reverse : Bool) (a : Option α)
    (S R : (ℕ → Option α) → ℕ → Option α) (A : ℕ → Option α) (hR : ∀ g n, R g (n+1) = mul (A n) (g n))
    (h : Option ℕ → Option β)
    (hS : ∀ g n, S g n = if reverse then mul (exp (h (some n))) (R g n) else mul (R g n) (exp (h (some n))))
    (hp : ∀ g n, p.eval g n = splitStep add a S g n)
    (hq : ∀ g n, q.eval g n = splitStep add a R g n) :
    FixedPoint.value p.functional = fun n => mul (FixedPoint.value q.functional n) (exp
      (rangeValue (some (fun i => h (Functions.addN.apply (some i) (some 1)))) (some n))) := by
  have hstep (g : ℕ → Option α) (n : ℕ) :
      S g (n+1) = mul (R g (n+1)) (exp (h (Functions.addN.apply (some n) (some 1)))) := by
    rw [hS, Recursion.nat_successor]
    cases reverse
    · rfl
    · exact mul_swap mul hm _ _
  funext n
  induction n with
  | zero =>
    rw [← p.unfold 0, hp, splitStep_zero add ha, ← q.unfold 0, hq, splitStep_zero add ha]
    change a = mul a (exp (finite (Finset.range 0) _))
    rw [Finset.range_zero, finite_empty, he, hm]
    cases a <;> simp [he0]
  | succ n ih =>
    rw [← p.unfold (n+1), hp, splitStep_succ add ha, hstep, hR, ih, ← q.unfold (n+1), hq,
      splitStep_succ add ha, hR, range_step _ n sum hs, hs, he, he, he, hm, hm, hm, hm, hm]
    cases A n <;> cases FixedPoint.value q.functional n <;>
      cases rangeValue (some (fun i => h (Functions.addN.apply (some i) (some 1)))) (some n) <;>
      cases h (Functions.addN.apply (some n) (some 1)) <;> simp [hadd, mul_assoc, mul_comm, mul_left_comm]

end Split

#qsym_check_axioms splitStep_zero
#qsym_check_axioms splitStep_succ
#qsym_check_axioms assoc_ax_c
#qsym_check_axioms assoc_xa_c
#qsym_check_axioms assoc_c_ax
#qsym_check_axioms assoc_c_xa
#qsym_check_axioms assoc_a_xc
#qsym_check_axioms assoc_a_cx
#qsym_check_axioms assoc_xc_a
#qsym_check_axioms assoc_cx_a
#qsym_check_axioms solve_exp_split

end QSym.Summation
