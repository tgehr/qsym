import QSym.CFinite

namespace QSym.CFinite.Coefficients

/-- Subtract natural polynomial coefficients at the start of a tail.
    The caller certifies the inverse addition, so truncated subtraction
    here cannot hide a negative coefficient. -/
def difference : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | xs, [] => xs
  | x::xs, y::ys => (x-y)::difference xs ys

/-- A coefficientwise bound proves definedness at *every* tail index.
    Shifting the origin can expose such a bound, for instance
    (t+1)^2 - (t+1) has coefficients [0,1,1]. -/
theorem sub_eq {n : ℕ} {e f : Option ℕ} {xs ys : List ℕ}
    (he : Represents n e xs) (hf : Represents n f ys)
    (h : plus ys (difference xs ys) = xs) :
    Represents n (Functions.subN.apply e f) (difference xs ys) := by
  have hs := eval_plus n ys (difference xs ys)
  rw [h] at hs
  unfold Represents at *
  simp only [Nat.cast_id, he, hf, Functions.subN, Function2.apply, Option.some_bind]
  rw [hs]
  simp

#qsym_check_axioms sub_eq

end QSym.CFinite.Coefficients
