import QSym.Summation
import QSym.AxiomCheck

/-!
A recursion on ℕ whose step multiplies the previous value by a map that takes
sums to products, at a forcing term: `f(0) = a` and `f(n) = f(n-1) · e(h(n))`,
or with the factors the other way round. The exponential is such a map, and
so is a power of a fixed base at a natural exponent, or the inverse of one. The recursion is
`a · e(∑_{k<n} h(k+1))`, with the sum read as the prefix sums read theirs: a
summand that is missing makes the sum missing, and so the value.
-/

set_option linter.unusedSectionVars false
namespace QSym.Summation

section Exponential
variable {α β : Type} [AddCommMonoid α] [CommMonoid α] [AddCommMonoid β] [TopologicalSpace β] [T2Space β]
variable (add : Option α → Option α → Option α)
variable (ha : ∀ a b, add a b = a.bind (fun a => b.map (fun b => a+b)))
variable (sum : Option β → Option β → Option β)
variable (hs : ∀ a b, sum a b = a.bind (fun a => b.map (fun b => a+b)))
variable (mul : Option α → Option α → Option α)
variable (hm : ∀ a b, mul a b = a.bind (fun a => b.map (fun b => a*b)))
variable (exp : Option β → Option α) (e : β → α) (he : ∀ x, exp x = x.map e)
variable (he0 : e 0 = 1) (hadd : ∀ x y, e (x + y) = e x * e y)

include hm in
theorem mul_swap (x y : Option α) : mul x y = mul y x := by
  simp only [hm]; cases x <;> cases y <;> simp [mul_comm]

noncomputable def expStep (reverse : Bool) (a : Option α) (h : Option ℕ → Option β)
    (g : ℕ → Option α) (n : ℕ) : Option α :=
  let p := Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply (some n)))
  let prev := (Functions.subN.apply (some n) (some 1)).bind g
  add (Value.mask p a) (Value.mask (Value.not p)
    (if reverse then mul (exp (h (some n))) prev else mul prev (exp (h (some n)))))

include ha in
theorem expStep_zero (reverse : Bool) (a : Option α) (h : Option ℕ → Option β) (g : ℕ → Option α) :
    expStep add mul exp reverse a h g 0 = a := by
  simp [expStep,Function1.apply,Functions.castNZ,Functions.nonzeroZ,Value.not,Value.mask,ha]

include ha hm in
theorem expStep_succ (reverse : Bool) (a : Option α) (h : Option ℕ → Option β) (g : ℕ → Option α) (n : ℕ) :
    expStep add mul exp reverse a h g (n+1) = mul (g n) (exp (h (Functions.addN.apply (some n) (some 1)))) := by
  have ht : Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply (some (n+1)))) = some false := by
    have hn : (↑n + 1 : ℤ) ≠ 0 := by omega
    simp [Function1.apply, Functions.nonzeroZ, Functions.castNZ, Value.not, hn]
  have hp : Functions.subN.apply (some (n+1)) (some 1) = some n := by simp [Function2.apply,Functions.subN]
  unfold expStep
  rw [ht,hp,Recursion.nat_successor]
  simp only [Option.bind_some,Value.not,Value.mask,Bool.not_false]
  have hz (x : Option α) : add (some 0) x = x := by cases x <;> simp [ha]
  rw [hz]
  cases reverse
  · rfl
  · exact mul_swap mul hm _ _

include ha hs hm he he0 hadd in
theorem solve_exp_prefix (p : Recursion.Program ℕ α α) (reverse : Bool) (a : Option α) (h : Option ℕ → Option β)
    (hp : ∀ g n, p.eval g n = expStep add mul exp reverse a h g n) :
    FixedPoint.value p.functional = fun n => mul a (exp
      (rangeValue (some (fun i => h (Functions.addN.apply (some i) (some 1)))) (some n))) := by
  funext n
  induction n with
  | zero =>
    rw [← p.unfold 0,hp,expStep_zero add ha]
    change a = mul a (exp (finite (Finset.range 0) _))
    rw [Finset.range_zero,finite_empty,he,hm]
    cases a <;> simp [he0]
  | succ n ih =>
    rw [← p.unfold (n+1),hp,expStep_succ add ha mul hm,ih,range_step _ n sum hs,hs,he,he,he,hm,hm,hm]
    cases a <;> cases rangeValue (some (fun i => h (Functions.addN.apply (some i) (some 1)))) (some n) <;>
      cases h (Functions.addN.apply (some n) (some 1)) <;> simp [hadd,mul_assoc]

end Exponential

theorem mul {α : Type} [Mul α] (a b : Option α) : Value.mul a b = a.bind (fun a => b.map (fun b => a*b)) := by
  cases a <;> cases b <;> rfl
theorem mulN (a b : Option ℕ) : Functions.mulN.apply a b = a.bind (fun a => b.map (fun b => a*b)) := by
  cases a <;> cases b <;> simp [Function2.apply, Functions.mulN]
theorem mulZ (a b : Option ℤ) : Functions.mulZ.apply a b = a.bind (fun a => b.map (fun b => a*b)) := by
  cases a <;> cases b <;> simp [Function2.apply, Functions.mulZ]
theorem mulQ (a b : Option ℚ) : Functions.mulQ.apply a b = a.bind (fun a => b.map (fun b => a*b)) := by
  cases a <;> cases b <;> simp [Function2.apply, Functions.mulQ]

theorem expR_map (x : Option ℝ) : Functions.expR.apply x = x.map Real.exp := by
  cases x <;> simp [Function1.apply, Functions.expR]

theorem expC_map (x : Option ℂ) : Functions.expC.apply x = x.map Complex.exp := by
  cases x <;> simp [Function1.apply, Functions.expC]

theorem powRN_map (b : ℝ) (x : Option ℕ) : Functions.powRN.apply (some b) x = x.map (fun m => b ^ m) := by
  cases x <;> simp [Function2.apply, Functions.powRN]

theorem powCN_map (b : ℂ) (x : Option ℕ) : Functions.powCN.apply (some b) x = x.map (fun m => b ^ m) := by
  cases x <;> simp [Function2.apply, Functions.powCN]

theorem powNN_map (b : ℕ) (x : Option ℕ) : Functions.powNN.apply (some b) x = x.map (fun m => b ^ m) := by
  cases x <;> simp [Function2.apply, Functions.powNN]

theorem powZN_map (b : ℤ) (x : Option ℕ) : Functions.powZN.apply (some b) x = x.map (fun m => b ^ m) := by
  cases x <;> simp [Function2.apply, Functions.powZN]

theorem powQN_map (b : ℚ) (x : Option ℕ) : Functions.powQN.apply (some b) x = x.map (fun m => b ^ m) := by
  cases x <;> simp [Function2.apply, Functions.powQN]

/-! The inverse of a power of a nonzero base takes sums to products too. -/

theorem powRN_inv_map (b : ℝ) (hb : b ≠ 0) (x : Option ℕ) :
    Value.inv (Functions.powRN.apply (some b) x) = x.map (fun m => (b ^ m)⁻¹) := by
  cases x <;> simp [Function2.apply, Functions.powRN, Value.inv, hb]

theorem powQN_inv_map (b : ℚ) (hb : b ≠ 0) (x : Option ℕ) :
    Functions.invQ.apply (Functions.powQN.apply (some b) x) = x.map (fun m => (b ^ m)⁻¹) := by
  cases x <;> simp [Function1.apply, Function2.apply, Functions.powQN, Functions.invQ, hb]

theorem inv_pow_zero {K : Type} [DivisionRing K] (b : K) : (b ^ 0)⁻¹ = 1 := by simp

theorem inv_pow_add {K : Type} [Field K] (b : K) (m n : ℕ) : (b ^ (m + n))⁻¹ = (b ^ m)⁻¹ * (b ^ n)⁻¹ := by
  rw [pow_add, mul_inv]

#qsym_check_axioms solve_exp_prefix
#qsym_check_axioms expR_map
#qsym_check_axioms expC_map
#qsym_check_axioms powRN_map
#qsym_check_axioms powCN_map
#qsym_check_axioms powNN_map
#qsym_check_axioms powZN_map
#qsym_check_axioms powQN_map
#qsym_check_axioms powRN_inv_map
#qsym_check_axioms powQN_inv_map

end QSym.Summation
