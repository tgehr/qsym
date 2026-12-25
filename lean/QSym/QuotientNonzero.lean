import QSym.OrderArithmetic

/-! Whether a sum with a quotient is zero, without its denominator. -/
namespace QSym.Value
open OrderArithmetic Functions

private theorem quotient (x y z : ℚ) : Refines (nonzeroQ.apply (addQ.apply (mulQ.apply (some x) (invQ.apply (some y))) (some z))) (nonzeroQ.apply (some (x+y*z))) := by
  by_cases h : y = 0
  · subst h; simp [invQ, Function1.apply, Function2.apply, mulQ, addQ, nonzeroQ, Refines]
  · have e : x*y⁻¹+z = 0 ↔ x+y*z = 0 := by
      have : x*y⁻¹+z = (x+y*z)*y⁻¹ := by field_simp; ring
      rw [this, mul_eq_zero, inv_eq_zero]; tauto
    refine refines_of_eq ?_
    simp [invQ, Function1.apply, Function2.apply, mulQ, addQ, nonzeroQ, h, e]

theorem refines_rational_quotient_nonzero_left (x y z : Option ℚ) :
    Refines (nonzeroQ.apply (addQ.apply (mulQ.apply x (invQ.apply y)) z)) (nonzeroQ.apply (addQ.apply x (mulQ.apply y z))) := by
  rcases x with _ | x
  · exact missing _
  rcases y with _ | y
  · exact missing _
  rcases z with _ | z
  · by_cases h : y = 0 <;> simp [invQ, Function1.apply, Function2.apply, mulQ, addQ, nonzeroQ, h, Refines]
  have e : addQ.apply (some x) (mulQ.apply (some y) (some z)) = some (x+y*z) := by simp [addQ, mulQ, Function2.apply]
  rw [e]; exact quotient x y z

private theorem addQ_comm' (x y : Option ℚ) : addQ.apply x y = addQ.apply y x := by cases x <;> cases y <;> simp [addQ, Function2.apply, add_comm]
private theorem mulQ_comm' (x y : Option ℚ) : mulQ.apply x y = mulQ.apply y x := by cases x <;> cases y <;> simp [mulQ, Function2.apply, mul_comm]

theorem refines_rational_quotient_nonzero_right (x y z : Option ℚ) :
    Refines (nonzeroQ.apply (addQ.apply z (mulQ.apply x (invQ.apply y)))) (nonzeroQ.apply (addQ.apply x (mulQ.apply y z))) := by
  rw [addQ_comm' z]; exact refines_rational_quotient_nonzero_left x y z

theorem refines_rational_quotient_nonzero_before (x y z : Option ℚ) :
    Refines (nonzeroQ.apply (addQ.apply (mulQ.apply (invQ.apply y) x) z)) (nonzeroQ.apply (addQ.apply x (mulQ.apply y z))) := by
  rw [mulQ_comm' (invQ.apply y)]; exact refines_rational_quotient_nonzero_left x y z

theorem refines_rational_quotient_nonzero_after (x y z : Option ℚ) :
    Refines (nonzeroQ.apply (addQ.apply z (mulQ.apply (invQ.apply y) x))) (nonzeroQ.apply (addQ.apply x (mulQ.apply y z))) := by
  rw [addQ_comm' z]; exact refines_rational_quotient_nonzero_before x y z

private theorem oneQ (y : Option ℚ) (one : Option ℚ) (h : one = some 1) : mulQ.apply one (invQ.apply y) = invQ.apply y := by
  subst h; cases invQ.apply y <;> simp [mulQ, Function2.apply]

theorem refines_rational_inverse_nonzero_left (y z : Option ℚ) :
    Refines (nonzeroQ.apply (addQ.apply (invQ.apply y) z)) (nonzeroQ.apply (addQ.apply (some (((1) : ℚ) / (1))) (mulQ.apply y z))) := by
  rw [← oneQ y (some (((1) : ℚ) / (1))) (congrArg some (by norm_num))]; exact refines_rational_quotient_nonzero_left _ y z

theorem refines_rational_inverse_nonzero_right (y z : Option ℚ) :
    Refines (nonzeroQ.apply (addQ.apply z (invQ.apply y))) (nonzeroQ.apply (addQ.apply (some (((1) : ℚ) / (1))) (mulQ.apply y z))) := by
  rw [addQ_comm' z]; exact refines_rational_inverse_nonzero_left y z

end QSym.Value
