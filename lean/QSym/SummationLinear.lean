import QSym.Summation
import QSym.AxiomCheck

/-!
A first-order recursion on ℕ whose step scales the previous value and adds a
forcing term: `f(0) = c` and `f(n) = A(n) · f(n-1) + B(n)`. Where the product
`P` of the scales from one on is known, defined and nowhere zero after the
start, `f(n) = P(n) · (c + ∑_{k<n} B(k+1) / P(k+1))`: the recursion of
`f / P` adds `B / P` at each step. The sum is read as the prefix sums read
theirs, so a forcing term that is missing makes the value missing from there
on, as it does in the recursion.
-/

set_option linter.unusedSectionVars false
namespace QSym.Summation

section Linear
variable {α : Type} [Field α] [TopologicalSpace α] [T2Space α]

theorem linear_step (a p v : α) (c s b : Option α) (hv : a * p = v) (h0 : v ≠ 0) :
    Value.add (Value.mul (some a) (Value.mul (some p) (Value.add c s))) b =
      Value.mul (some v) (Value.add c (Value.add s (Value.mul b (Value.inv (some v))))) := by
  have ha : a ≠ 0 := fun h => h0 (by rw [← hv, h, zero_mul])
  have hp : p ≠ 0 := fun h => h0 (by rw [← hv, h, mul_zero])
  subst hv
  cases c <;> cases s <;> cases b <;> simp [Value.add, Value.mul, Value.inv, h0]
  field_simp
  ring

theorem solve_linear (p : Recursion.Program ℕ α α) (c : Option α) (A B P : Option ℕ → Option α)
    (h0 : ∀ g, p.eval g 0 = c)
    (hs : ∀ g n, p.eval g (n+1) = Value.add (Value.mul (A (some (n+1))) (g n)) (B (some (n+1))))
    (hP0 : P (some 0) = some 1)
    (hP : ∀ n, P (some (n+1)) = Value.mul (A (some (n+1))) (P (some n)))
    (hnz : ∀ n, Value.nonzero (P (some (n+1))) = some true) :
    FixedPoint.value p.functional = fun n => Value.mul (P (some n)) (Value.add c
      (rangeValue (some (fun i => Value.mul (B (Functions.addN.apply (some i) (some 1)))
        (Value.inv (P (Functions.addN.apply (some i) (some 1)))))) (some n))) := by
  funext n
  induction n with
  | zero =>
    rw [← p.unfold 0, h0, hP0]
    change c = Value.mul (some 1) (Value.add c (finite (Finset.range 0) _))
    rw [Finset.range_zero, finite_empty]
    cases c <;> simp [Value.add, Value.mul]
  | succ n ih =>
    rw [← p.unfold (n+1), hs, ih, range_step _ n Value.add (fun a b => by cases a <;> cases b <;> rfl),
      Recursion.nat_successor]
    have hz := hnz n
    rw [hP] at hz ⊢
    cases ha : A (some (n+1)) with
    | none => simp [ha, Value.mul, Value.nonzero] at hz
    | some a =>
      cases hp : P (some n) with
      | none => rw [ha, hp] at hz; simp [Value.mul, Value.nonzero] at hz
      | some q =>
        rw [ha, hp] at hz
        have hv : a * q ≠ 0 := by simpa [Value.mul, Value.nonzero] using hz
        exact linear_step a q (a * q) _ _ _ rfl hv

end Linear

/-- The same in ℚ, where the candidate reads the sums, products and inverses
of the rationals, which are those of the values. -/
theorem solve_linearQ (p : Recursion.Program ℕ ℚ ℚ) (c : Option ℚ) (A B P : Option ℕ → Option ℚ)
    (h0 : ∀ g, p.eval g 0 = c)
    (hs : ∀ g n, p.eval g (n+1) = Value.add (Value.mul (A (some (n+1))) (g n)) (B (some (n+1))))
    (hP0 : P (some 0) = some 1)
    (hP : ∀ n, P (some (n+1)) = Value.mul (A (some (n+1))) (P (some n)))
    (hnz : ∀ n, Value.nonzero (P (some (n+1))) = some true) :
    FixedPoint.value p.functional = fun n => Functions.mulQ.apply (P (some n)) (Functions.addQ.apply c
      (rangeValue (some (fun i => Functions.mulQ.apply (B (Functions.addN.apply (some i) (some 1)))
        (Functions.invQ.apply (P (Functions.addN.apply (some i) (some 1)))))) (some n))) := by
  rw [AffineRecurrence.mulQ, AffineRecurrence.addQ, Spectral.invQ]
  exact solve_linear p c A B P h0 hs hP0 hP hnz

#qsym_check_axioms solve_linear
#qsym_check_axioms solve_linearQ

end QSym.Summation
