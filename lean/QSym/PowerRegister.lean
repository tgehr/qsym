import QSym.ProductRecurrence
import QSym.Tensor

noncomputable section
namespace QSym.Register

/-- Iterating a natural power map multiplies the exponent at each step. -/
theorem step (k p n : ℕ) : (k ^ (p ^ n)) ^ p = k ^ (p ^ (n+1)) := by
  rw [← pow_mul, pow_succ]

/-- The counted-kernel rule also applies after the integer guard has
been put into non-strict normal form. -/
theorem le_count (n : ℕ) (i : ℤ) :
    Functions.leZ.apply (some i) (some (n : ℤ)) =
    Functions.ltZ.apply (some i) (Functions.castNZ.apply (some (n + 1))) := by
  simp [Functions.leZ, Functions.ltZ, Functions.castNZ, Function1.apply, Function2.apply]
  omega

theorem lt_count (n : ℕ) (i : ℤ) :
    Functions.ltZ.apply (some i) (some (n : ℤ)) =
    Functions.ltZ.apply (some i) (Functions.castNZ.apply (some n)) := by
  simp [Functions.castNZ, Function1.apply]

variable {α : Type}

abbrev test (n : ℕ) :=
  Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply (some n)))

abbrev prev (g : ℕ → Option α) (n : ℕ) :=
  (Functions.subN.apply (some n) (some 1)).bind g

/-- A deterministic recurrence can be solved without assuming its seed
or update is total. The update proof is independent of the consumer. -/
theorem solve (p : Recursion.Program ℕ α α) (k : ℕ → Option α) (S : Option α → Option α)
    (hp : ∀ g n, p.eval g n = Binding.conditionalValue (test n) (k 0) (S (prev g n)))
    (hs : ∀ n, S (k n) = k (n+1)) :
    FixedPoint.value p.functional = k := by
  apply ProductRecurrence.solve_tail
  · intro g
    rw [hp]
    simp [test, Binding.conditionalValue, Value.not, Functions.nonzeroZ, Functions.castNZ, Function1.apply]
  · intro g n hg
    rw [hp, prev, ProductRecurrence.previous, hg, hs]
    have hn : (n : ℤ) + 1 ≠ 0 := by omega
    simp [test, Binding.conditionalValue, Value.not, Functions.nonzeroZ, Functions.castNZ, Function1.apply, hn]

abbrev raised (v : Option ℕ) (p : ℕ) := Functions.powNN.apply v (some p)
abbrev orbit (v : Option ℕ) (p n : ℕ) := Functions.powNN.apply v (raised (some p) n)

theorem solve_power (p : Recursion.Program ℕ α α)
    (pack : Option ℕ → Option α) (seed : Option ℕ) (d : ℕ) (S : Option α → Option α)
    (hp : ∀ g n, p.eval g n = Binding.conditionalValue (test n) (pack seed) (S (prev g n)))
    (hs : ∀ x, S (pack x) = pack (raised x d)) :
    FixedPoint.value p.functional = fun n => pack (orbit seed d n) := by
  refine solve p _ S ?_ ?_
  · intro g n
    rw [hp]
    have hz : orbit seed d 0 = seed := by
      cases seed <;> simp [orbit, raised, Functions.powNN, Function2.apply]
    rw [hz]
  · intro n
    rw [hs]
    cases seed <;> simp [orbit, raised, Functions.powNN, Function2.apply, step]

theorem scalar (x : Option ℕ) : x = raised x 1 := by
  cases x <;> simp [raised, Functions.powNN, Function2.apply]

theorem head (x : Option ℕ) :
    Tensor.getValue (Tensor.consValue x Tensor.nilValue) (some 0) = raised x 1 := by
  rw [← scalar]
  cases x <;> rfl

theorem mul {v w x : Option ℕ} {i j : ℕ} (hv : v = raised x i) (hw : w = raised x j) :
    Functions.mulN.apply v w = raised x (i + j) := by
  rw [hv, hw]
  cases x <;> simp [raised, Functions.powNN, Functions.mulN, Function2.apply, pow_add]

theorem pow (j : ℕ) {v x : Option ℕ} {i : ℕ} (hv : v = raised x i) :
    raised v j = raised x (i * j) := by
  rw [hv]
  cases x <;> simp [raised, Functions.powNN, Function2.apply, pow_mul]

#qsym_check_axioms step
#qsym_check_axioms solve
#qsym_check_axioms solve_power
#qsym_check_axioms head
#qsym_check_axioms scalar
#qsym_check_axioms mul
#qsym_check_axioms pow
#qsym_check_axioms le_count
#qsym_check_axioms lt_count

end QSym.Register
