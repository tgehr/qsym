import QSym.LinearRecurrence
import QSym.AxiomCheck

namespace QSym.ProductRecurrence

variable {α : Type}

/-- A candidate closed form k is the value of a recursion on ℕ whose step at
n+1 reads only the value at n: where the body maps k n to k (n+1) and starts
at k 0, the least fixed point is k. -/
theorem solve_tail (p : Recursion.Program ℕ α α) (k : ℕ → Option α)
    (h0 : ∀ g, p.eval g 0 = k 0) (hs : ∀ g n, g n = k n → p.eval g (n+1) = k (n+1)) :
    FixedPoint.value p.functional = k := by
  funext n
  induction n with
  | zero => rw [← p.unfold 0, h0]
  | succ n ih => rw [← p.unfold (n+1), hs _ n ih]

/-- The recursive call at n+1 reads the value at n. -/
theorem previous (g : ℕ → Option α) (n : ℕ) :
    (Functions.subN.apply (some (n+1)) (some 1)).bind g = g n := by
  rw [LinearRecurrence.lag n 1 1 (le_refl 1)]
  rfl

/-- A check masked by tests that hold is the check itself. -/
theorem unmask {β : Type} [Zero β] (c : Option Bool) (d : Option β) (hc : c = some true)
    (h : Value.mask c d = some 0) : d = some 0 := by
  subst hc; exact h

#qsym_check_axioms solve_tail
#qsym_check_axioms unmask
#qsym_check_axioms previous

end QSym.ProductRecurrence
