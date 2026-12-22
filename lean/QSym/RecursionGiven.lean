import QSym.RecursionDiagonal

/-! A recursion that reads an outer value which may be missing, as a call of an
unknown function or a quotient: what it is for every value there is and where
there is none is what it is. -/

namespace QSym.Recursion
variable {β : Type}

/-- Two terms in a value that agree at every value and where it is missing. -/
theorem given {α : Type} {F T : Option α → β} (value : ∀ v, F (some v) = T (some v)) (missing : F none = T none) (x : Option α) : F x = T x := by
  cases x with
  | none => exact missing
  | some v => exact value v

/-- A function on the naturals with its value at zero written apart. -/
theorem apart {pick : Option Bool → Option β → Option β → Option β} (hp : Picks pick) {s : ℕ → Option β} {z : Option β} (h : s 0 = z) :
    s = fun n => pick (Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply (some n)))) z (s n) := by
  funext n
  cases n with
  | zero => exact h.trans (pick_zero hp _ _).symm
  | succ n => exact (pick_successor hp n _ _).symm

end QSym.Recursion
