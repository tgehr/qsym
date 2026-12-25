import QSym.Numeric
import QSym.Binding

/-! Two numbers whose equation reads true are one. -/

namespace QSym.EqualSides

theorem complex_neg_one (ρ : Env) (t : Expr .complex) (h : Numeric.calculate t = some (-1, 0)) : t.eval ρ = some (-1) := by
  simpa [Numeric.denote, Numeric.complex] using Numeric.calculate_sound ρ t (-1, 0) h

private theorem apart {α : Type} [Zero α] {x : Option α} (h : Value.not (Value.nonzero x) = some true) : x = some 0 := by
  cases x with
  | none => simp [Value.nonzero, Value.not] at h
  | some x => simp only [Value.nonzero, Value.not, Option.map_some, Option.some.injEq, Bool.not_eq_true'] at h; simpa using h

theorem real {x y m : Option ℝ} (h : Value.not (Value.nonzero (Value.add x (Value.mul m y))) = some true) (hm : m = some (-1)) : x = y := by
  subst hm
  have e := apart h
  cases x <;> cases y <;> simp [Value.add, Value.mul] at e ⊢
  linarith

theorem complex {x y m : Option ℂ} (h : Value.not (Value.nonzero (Value.add x (Value.mul m y))) = some true) (hm : m = some (-1)) : x = y := by
  subst hm
  have e := apart h
  cases x <;> cases y <;> simp [Value.add, Value.mul] at e ⊢
  linear_combination e

theorem rational {x y : Option ℚ} (h : Value.not (Functions.nonzeroQ.apply (Functions.addQ.apply x (Functions.mulQ.apply (some (-1)) y))) = some true) : x = y := by
  cases x <;> cases y <;> simp [Function1.apply, Function2.apply, Functions.nonzeroQ, Functions.addQ, Functions.mulQ, Value.not] at h ⊢
  linarith

theorem integer {x y : Option ℤ} (h : Value.not (Functions.nonzeroZ.apply (Functions.addZ.apply x (Functions.mulZ.apply (some (-1)) y))) = some true) : x = y := by
  cases x <;> cases y <;> simp [Function1.apply, Function2.apply, Functions.nonzeroZ, Functions.addZ, Functions.mulZ, Value.not] at h ⊢
  omega

theorem natural {x y : Option ℕ} (h : Value.not (Functions.nonzeroZ.apply (Functions.addZ.apply (Functions.castNZ.apply x) (Functions.mulZ.apply (some (-1)) (Functions.castNZ.apply y)))) = some true) : x = y := by
  have e := integer h
  cases x <;> cases y <;> simp [Function1.apply, Functions.castNZ] at e ⊢
  exact e

end QSym.EqualSides
