import QSym.PowerPredecessor

/-! Powers of two bases at a natural less two numbers. -/
namespace QSym.Value
open OrderArithmetic Functions

private theorem shifted {α : Type} [CommMonoid α] (x y : α) {n a b : ℕ} (h : a < b) (hn : b ≤ n) :
    x^(n-a) * y^(n-b) = x^(b-a) * (x*y)^(n-b) := by
  have e : n-a = (b-a)+(n-b) := by omega
  rw [e, pow_add, mul_pow, mul_assoc]

private theorem truncated_some {n a : ℕ} (h : a ≤ n) : subN.apply (some n) (some a) = some (n-a) := by
  simp [subN, Function2.apply, h]

private theorem beside_none (z : Option ℝ) : mul z none = none := by cases z <;> rfl
private theorem pow_none (y : Option ℝ) : powRN.apply y none = none := by cases y <;> rfl
private theorem none_pow (k : Option ℕ) : powRN.apply none k = none := rfl
private theorem less_none (n : Option ℕ) : subN.apply n none = none := by cases n <;> rfl

theorem refines_real_literal_powers_truncated (x y : Option ℝ) (n a b : Option ℕ) (h : Refines (ltN.apply a b) (some true)) (hn : Refines (leN.apply b n) (some true)) :
    Refines (mul (powRN.apply x (subN.apply n a)) (powRN.apply y (subN.apply n b))) (mul (powRN.apply x (subN.apply b a)) (powRN.apply (mul x y) (subN.apply n b))) := by
  rcases x with _ | x
  · exact missing _
  rcases y with _ | y
  · rw [none_pow, beside_none]; exact missing _
  rcases b with _ | b
  · rw [less_none n, pow_none, beside_none]; exact missing _
  rcases n with _ | n
  · exact missing _
  rcases a with _ | a
  · exact missing _
  have h : a < b := by simpa [ltN, Function2.apply, Refines] using h
  have hn : b ≤ n := by simpa [leN, Function2.apply, Refines] using hn
  rw [truncated_some (h.le.trans hn), truncated_some hn, truncated_some h.le]
  simp only [mul, powRN, Function2.apply, Option.bind]
  exact refines_of_eq (congrArg some (shifted x y h hn))

theorem refines_real_literal_whole_powers_truncated (x y : Option ℝ) (n b : Option ℕ) (hn : Refines (leN.apply b n) (some true)) :
    Refines (mul (powRN.apply x n) (powRN.apply y (subN.apply n b))) (mul (powRN.apply x b) (powRN.apply (mul x y) (subN.apply n b))) := by
  rcases x with _ | x
  · exact missing _
  rcases y with _ | y
  · rw [none_pow, beside_none]; exact missing _
  rcases b with _ | b
  · rw [less_none n, pow_none, beside_none]; exact missing _
  rcases n with _ | n
  · exact missing _
  have hn : b ≤ n := by simpa [leN, Function2.apply, Refines] using hn
  rw [truncated_some hn]
  simp only [mul, powRN, Function2.apply, Option.bind]
  refine refines_of_eq (congrArg some ?_)
  conv_lhs => rw [show n = b+(n-b) by omega, show b+(n-b)-b = n-b by omega]
  rw [pow_add, mul_pow, mul_assoc]

end QSym.Value
