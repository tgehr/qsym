import QSym.Summation
import QSym.Functions

/-! A finite sum of embeddings of rationals in the reals is the embedding of the
sum of the rationals: the embedding is additive, and the sum is missing where
one of its terms is. -/

namespace QSym.SummationCast
open Summation

theorem castQR_apply (x : Option ℚ) : Functions.castQR.apply x = x.map (fun q : ℚ => (q : ℝ)) := by
  cases x <;> simp [Function1.apply, Functions.castQR]

theorem range_castQR (f : ℕ → Option ℚ) (n : Option ℕ) :
    rangeValue (some (fun i => Functions.castQR.apply (f i))) n = Functions.castQR.apply (rangeValue (some f) n) := by
  simp only [castQR_apply]
  cases n with
  | none => rfl
  | some n =>
    show finite (Finset.range n) (fun i => (f i).map (fun q : ℚ => (q : ℝ))) =
      (finite (Finset.range n) f).map (fun q : ℚ => (q : ℝ))
    exact finite_map (Finset.range n) f (Rat.castHom ℝ).toAddMonoidHom

end QSym.SummationCast
