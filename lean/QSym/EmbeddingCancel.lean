import QSym.Functions
import QSym.RefinementBase

/-! The embeddings of the naturals into the integers, of the integers into the
rationals and of the rationals into the reals are one to one: a refinement of
the embeddings of two values is a refinement of the values. The simplifier so
reads a sum of integers or rationals in the reals, where its algebra spreads
products by literals over sums, and reads the result back. -/
namespace QSym

theorem Value.refines_of_embed_QR {x y : Option ℚ}
    (h : Value.Refines (Functions.castQR.apply x) (Functions.castQR.apply y)) : Value.Refines x y := by
  intro v hv
  subst hv
  have hy := h (v : ℝ) (by simp [Function1.apply, Functions.castQR])
  cases y with
  | none => simp [Function1.apply] at hy
  | some w =>
    simp [Function1.apply, Functions.castQR] at hy
    exact congrArg some (by exact_mod_cast hy)

theorem Value.refines_of_embed_ZQ {x y : Option ℤ}
    (h : Value.Refines (Functions.castZQ.apply x) (Functions.castZQ.apply y)) : Value.Refines x y := by
  intro v hv
  subst hv
  have hy := h (v : ℚ) (by simp [Function1.apply, Functions.castZQ])
  cases y with
  | none => simp [Function1.apply] at hy
  | some w =>
    simp [Function1.apply, Functions.castZQ] at hy
    exact congrArg some (by exact_mod_cast hy)

theorem Value.refines_of_embed_NZ {x y : Option ℕ}
    (h : Value.Refines (Functions.castNZ.apply x) (Functions.castNZ.apply y)) : Value.Refines x y := by
  intro v hv
  subst hv
  have hy := h (v : ℤ) (by simp [Function1.apply, Functions.castNZ])
  cases y with
  | none => simp [Function1.apply] at hy
  | some w =>
    simp [Function1.apply, Functions.castNZ] at hy
    exact congrArg some (by exact_mod_cast hy)

end QSym
