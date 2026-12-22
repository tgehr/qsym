import QSym.Binding
import QSym.AffineRecurrence

/-!
# Calls at a choice of arguments

A program that draws naturals below its argument may call its recursion at a
choice between arguments that are each below the argument, as the larger part
`max(k, n-1-k)` of a split at a natural `k < n` is. The choice is written as
the sum of the masks of the two arguments by a test and by its negation, and
the value chosen is below the argument too.
-/

namespace QSym.Recursion

/-- A choice between two naturals below `x`, the sum of their masks by a test
and by its negation, is below `x` where it is defined. -/
theorem choice_below {x y : ℕ} {p : Option Bool} {a b : Option ℕ}
    (h : Functions.addN.apply (Value.mask p a) (Value.mask (Value.not p) b) = some y)
    (ha : ∀ y, a = some y → y < x) (hb : ∀ y, b = some y → y < x) : y < x := by
  rw [AffineRecurrence.addN] at h
  cases p with
  | none => cases h
  | some c =>
    cases c with
    | false =>
      cases b with
      | none => cases h
      | some v =>
        have e : some (0 + v) = some y := h
        have hv : y = v := by simpa using e.symm
        subst hv
        exact hb _ rfl
    | true =>
      cases a with
      | none => cases h
      | some v =>
        have e : some (v + 0) = some y := h
        have hv : y = v := by simpa using e.symm
        subst hv
        exact ha _ rfl

/-- The same with the mask by the negation first. -/
theorem choice_below' {x y : ℕ} {p : Option Bool} {a b : Option ℕ}
    (h : Functions.addN.apply (Value.mask (Value.not p) b) (Value.mask p a) = some y)
    (ha : ∀ y, a = some y → y < x) (hb : ∀ y, b = some y → y < x) : y < x := by
  rw [AffineRecurrence.addN] at h
  cases p with
  | none => cases h
  | some c =>
    cases c with
    | false =>
      cases b with
      | none => cases h
      | some v =>
        have e : some (v + 0) = some y := h
        have hv : y = v := by simpa using e.symm
        subst hv
        exact hb _ rfl
    | true =>
      cases a with
      | none => cases h
      | some v =>
        have e : some (0 + v) = some y := h
        have hv : y = v := by simpa using e.symm
        subst hv
        exact ha _ rfl

end QSym.Recursion
