import QSym.RecursionVariance

/-! Second moments of a draw whose kernels compose results on the real line:
the kernel tests read the compositions through the charts of the real line,
which at three point masses are its compositions, so that the interpolation
of its second moments moves to them as that of its moments does. -/

namespace QSym.Recursion
open Distribution

variable {δ : Type}

/-- Second moments quadratic in a weight are so on equal presentations. -/
theorem quadratic_congr {u : δ → Option ℝ} {A A' B B' C C' E E' : Option (D δ)} {r h : Option ℝ}
    (ha : A = A') (hb : B = B') (hc : C = C') (he : E = E')
    (hq : momentValue (square u) A =
      Value.add (momentValue (square u) B)
        (Value.add (Value.mul r (Value.add (momentValue (square u) C)
            (Value.mul (some ((-1 : ℤ) : ℝ)) (momentValue (square u) B))))
          (Value.mul (Value.mul h (Value.mul r (Value.add r (some ((-1 : ℤ) : ℝ)))))
            (Value.add (momentValue (square u) E)
              (Value.add (Value.mul (some ((-2 : ℤ) : ℝ)) (momentValue (square u) C))
                (momentValue (square u) B)))))) :
    momentValue (square u) A' =
      Value.add (momentValue (square u) B')
        (Value.add (Value.mul r (Value.add (momentValue (square u) C')
            (Value.mul (some ((-1 : ℤ) : ℝ)) (momentValue (square u) B'))))
          (Value.mul (Value.mul h (Value.mul r (Value.add r (some ((-1 : ℤ) : ℝ)))))
            (Value.add (momentValue (square u) E')
              (Value.add (Value.mul (some ((-2 : ℤ) : ℝ)) (momentValue (square u) C'))
                (momentValue (square u) B'))))) := by
  subst ha hb hc he; exact hq

end QSym.Recursion
