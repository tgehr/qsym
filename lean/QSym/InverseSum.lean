import QSym.RefinementBase
import QSym.Functions

/-! The inverse of a sum of an inverse and another term, as the first term over
one plus the product of both: where the sum is not zero, neither is one plus
the product. -/
namespace QSym.Value

private theorem inverse_sum_of {K : Type} [Field K] (x y : Option K) :
    Refines (Value.inv (Value.add (Value.inv x) y)) (Value.mul x (Value.inv (Value.add (some 1) (Value.mul x y)))) := by
  cases x with
  | none => intro w hw; simp [Value.inv, Value.add] at hw
  | some x =>
  cases y with
  | none => intro w hw; by_cases hx : x = 0 <;> simp [Value.inv, Value.add, hx] at hw
  | some y =>
  by_cases hx : x = 0
  · intro w hw; simp [Value.inv, Value.add, hx] at hw
  by_cases hs : x⁻¹ + y = 0
  · intro w hw; simp [Value.inv, Value.add, hx, hs] at hw
  have e : 1 + x * y = x * (x⁻¹ + y) := by rw [mul_add, mul_inv_cancel₀ hx]
  have h1 : 1 + x * y ≠ 0 := by rw [e]; exact mul_ne_zero hx hs
  refine refines_of_eq ?_
  have : (x⁻¹ + y)⁻¹ = x * (1 + x * y)⁻¹ := by
    rw [e, mul_inv, ← mul_assoc, mul_inv_cancel₀ hx, one_mul]
  simp [Value.inv, Value.add, Value.mul, hx, hs, h1, this]

theorem refines_real_inverse_of_inverse_sum (v_x v_y : Option ℝ) :
    Refines (inv (add (inv v_x) v_y)) (mul v_x (inv (add (some (((1) : Int) : ℝ)) (mul v_x v_y)))) := by
  simpa using inverse_sum_of v_x v_y

private theorem addQ_eq (x y : Option ℚ) : Functions.addQ.apply x y = Value.add x y := by
  cases x <;> cases y <;> simp [Function2.apply, Functions.addQ, Value.add]
private theorem mulQ_eq (x y : Option ℚ) : Functions.mulQ.apply x y = Value.mul x y := by
  cases x <;> cases y <;> simp [Function2.apply, Functions.mulQ, Value.mul]
private theorem invQ_eq (x : Option ℚ) : Functions.invQ.apply x = Value.inv x := by
  cases x with
  | none => rfl
  | some x => by_cases h : x = 0 <;> simp [Function1.apply, Functions.invQ, Value.inv, h]

theorem refines_rational_inverse_of_inverse_sum_left (v_x v_y : Option ℚ) :
    Refines (Functions.invQ.apply (Functions.addQ.apply (Functions.invQ.apply v_x) v_y))
      (Functions.mulQ.apply v_x (Functions.invQ.apply (Functions.addQ.apply (some (((1) : ℚ) / (1))) (Functions.mulQ.apply v_x v_y)))) := by
  simp only [addQ_eq, mulQ_eq, invQ_eq, div_one]; exact inverse_sum_of v_x v_y

theorem refines_rational_inverse_of_inverse_sum_right (v_x v_y : Option ℚ) :
    Refines (Functions.invQ.apply (Functions.addQ.apply v_y (Functions.invQ.apply v_x)))
      (Functions.mulQ.apply v_x (Functions.invQ.apply (Functions.addQ.apply (some (((1) : ℚ) / (1))) (Functions.mulQ.apply v_x v_y)))) := by
  have c : Functions.addQ.apply v_y (Functions.invQ.apply v_x) = Functions.addQ.apply (Functions.invQ.apply v_x) v_y := by
    simp only [addQ_eq]; generalize Functions.invQ.apply v_x = z
    cases v_y <;> cases z <;> simp [Value.add, _root_.add_comm]
  rw [c]; exact refines_rational_inverse_of_inverse_sum_left v_x v_y

end QSym.Value
