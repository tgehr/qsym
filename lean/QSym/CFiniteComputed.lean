import QSym.CFinite

/-! The coefficients of a polynomial that a recursion adds, where they are
numerals: those that the operations on polynomials compute are compared with
the numerals by evaluation, as for the powers of a shifted index, whose
coefficients are large. A term that reads the environment is not evaluated so,
and the numerals are read as the terms that they stand for apart from that. -/

namespace QSym.CFinite

theorem polynomial_computedN {n : ℕ} {e : Option ℕ} {cs ds ts : List ℕ} (h : Coefficients.Represents n e cs)
    (same : decide (cs = ds) = true) (named : ds = ts) (lift : ℕ →+* ℕ) : e = some ((Sequence.polynomial ts lift).dual.value n) := by
  subst named
  obtain rfl := of_decide_eq_true same
  exact polynomial_eq h lift

theorem polynomial_computedZ {n : ℕ} {e : Option ℤ} {cs ds ts : List ℤ} (h : Coefficients.Represents n e cs)
    (same : decide (cs = ds) = true) (named : ds = ts) (lift : ℕ →+* ℤ) : e = some ((Sequence.polynomial ts lift).dual.value n) := by
  subst named
  obtain rfl := of_decide_eq_true same
  exact polynomial_eq h lift

#qsym_check_axioms polynomial_computedN
#qsym_check_axioms polynomial_computedZ

end QSym.CFinite
