import QSym.OrderArithmetic

/-! The real part of a power of a complex number is that of the power of its
conjugate, and the imaginary part the opposite one. -/
namespace QSym.Value
open OrderArithmetic Functions

theorem refines_conjugate_power_real_part (z : Option ℂ) (n : Option ℕ) (_ : Refines (Value.lt (imC.apply z) (some (((0) : Int) : ℝ))) (some true)) :
    Refines (reC.apply (powCN.apply z n)) (reC.apply (powCN.apply (Value.conj z) n)) := by
  rcases z with _ | z
  · exact missing _
  rcases n with _ | n
  · exact missing _
  refine refines_of_eq ?_
  simp only [reC, powCN, Function1.apply, Function2.apply, Value.conj, Option.bind_some, Option.map_some, if_true]
  exact congrArg some (by rw [← star_pow]; rfl)

theorem refines_conjugate_power_imaginary_part (z : Option ℂ) (n : Option ℕ) (_ : Refines (Value.lt (imC.apply z) (some (((0) : Int) : ℝ))) (some true)) :
    Refines (imC.apply (powCN.apply z n)) (Value.mul (some (((-1) : Int) : ℝ)) (imC.apply (powCN.apply (Value.conj z) n))) := by
  rcases z with _ | z
  · exact missing _
  rcases n with _ | n
  · exact missing _
  refine refines_of_eq ?_
  simp only [imC, powCN, Function1.apply, Function2.apply, Value.conj, Option.bind_some, Option.map_some, if_true]
  show some _ = some _
  exact congrArg some (by rw [← star_pow, show (star (z^n)).im = -(z^n).im from rfl]; push_cast; ring)

end QSym.Value
