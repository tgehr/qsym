import QSym.PowerPredecessor

/-! Powers at the distance of two naturals, one of them less a literal, times
their base or a power of it, and times the power at the smaller one. -/
namespace QSym.Value
open OrderArithmetic NaturalLog Functions

theorem refines_natural_power_beyond (x : Option ℕ) (n k c : Option ℕ) (h : Refines (leN.apply (addN.apply k c) n) (some true)) :
    Refines (mulN.apply x (powNN.apply x (subN.apply n (addN.apply k c)))) (powNN.apply x (addN.apply (subN.apply n (addN.apply k c)) (some ((1) : ℕ)))) :=
  refines_natural_power_truncated x n _ h

theorem refines_natural_powers_beyond (x : Option ℕ) (n k c : Option ℕ) (j : ℕ) (h : Refines (leN.apply (addN.apply k c) n) (some true)) :
    Refines (mulN.apply (x.map (fun x => x ^ j)) (powNN.apply x (subN.apply n (addN.apply k c)))) (powNN.apply x (addN.apply (subN.apply n (addN.apply k c)) (some j))) :=
  refines_natural_powers_truncated x n _ j h

theorem refines_natural_power_distance (x : Option ℕ) (n k : Option ℕ) :
    Refines (mulN.apply (powNN.apply x k) (powNN.apply x (subN.apply n k))) (powNN.apply x n) := by
  rcases x with _ | x
  · exact missing _
  rcases k with _ | k
  · exact missing _
  rcases n with _ | n
  · rw [show subN.apply none (some k) = none from rfl]; cases powNN.apply (some x) (some k) <;> exact missing _
  by_cases h : k ≤ n
  · have e : subN.apply (some n) (some k) = some (n-k) := by simp [Function2.apply, subN, h]
    rw [e]; simp [powNN, mulN, Function2.apply, ← pow_add, Nat.add_sub_cancel' h, refines_refl]
  · have e : subN.apply (some n) (some k) = none := by simp [Function2.apply, subN, h]
    rw [e]; cases powNN.apply (some x) (some k) <;> exact missing _

theorem refines_integer_power_beyond (x : Option ℤ) (n k c : Option ℕ) (h : Refines (leN.apply (addN.apply k c) n) (some true)) :
    Refines (mulZ.apply x (powZN.apply x (subN.apply n (addN.apply k c)))) (powZN.apply x (addN.apply (subN.apply n (addN.apply k c)) (some ((1) : ℕ)))) :=
  refines_integer_power_truncated x n _ h

theorem refines_integer_powers_beyond (x : Option ℤ) (n k c : Option ℕ) (j : ℕ) (h : Refines (leN.apply (addN.apply k c) n) (some true)) :
    Refines (mulZ.apply (x.map (fun x => x ^ j)) (powZN.apply x (subN.apply n (addN.apply k c)))) (powZN.apply x (addN.apply (subN.apply n (addN.apply k c)) (some j))) :=
  refines_integer_powers_truncated x n _ j h

theorem refines_integer_power_distance (x : Option ℤ) (n k : Option ℕ) :
    Refines (mulZ.apply (powZN.apply x k) (powZN.apply x (subN.apply n k))) (powZN.apply x n) := by
  rcases x with _ | x
  · exact missing _
  rcases k with _ | k
  · exact missing _
  rcases n with _ | n
  · rw [show subN.apply none (some k) = none from rfl]; cases powZN.apply (some x) (some k) <;> exact missing _
  by_cases h : k ≤ n
  · have e : subN.apply (some n) (some k) = some (n-k) := by simp [Function2.apply, subN, h]
    rw [e]; simp [powZN, mulZ, Function2.apply, ← pow_add, Nat.add_sub_cancel' h, refines_refl]
  · have e : subN.apply (some n) (some k) = none := by simp [Function2.apply, subN, h]
    rw [e]; cases powZN.apply (some x) (some k) <;> exact missing _

theorem refines_rational_power_beyond (x : Option ℚ) (n k c : Option ℕ) (h : Refines (leN.apply (addN.apply k c) n) (some true)) :
    Refines (mulQ.apply x (powQN.apply x (subN.apply n (addN.apply k c)))) (powQN.apply x (addN.apply (subN.apply n (addN.apply k c)) (some ((1) : ℕ)))) :=
  refines_rational_power_truncated x n _ h

theorem refines_rational_powers_beyond (x : Option ℚ) (n k c : Option ℕ) (j : ℕ) (h : Refines (leN.apply (addN.apply k c) n) (some true)) :
    Refines (mulQ.apply (x.map (fun x => x ^ j)) (powQN.apply x (subN.apply n (addN.apply k c)))) (powQN.apply x (addN.apply (subN.apply n (addN.apply k c)) (some j))) :=
  refines_rational_powers_truncated x n _ j h

theorem refines_rational_power_distance (x : Option ℚ) (n k : Option ℕ) :
    Refines (mulQ.apply (powQN.apply x k) (powQN.apply x (subN.apply n k))) (powQN.apply x n) := by
  rcases x with _ | x
  · exact missing _
  rcases k with _ | k
  · exact missing _
  rcases n with _ | n
  · rw [show subN.apply none (some k) = none from rfl]; cases powQN.apply (some x) (some k) <;> exact missing _
  by_cases h : k ≤ n
  · have e : subN.apply (some n) (some k) = some (n-k) := by simp [Function2.apply, subN, h]
    rw [e]; simp [powQN, mulQ, Function2.apply, ← pow_add, Nat.add_sub_cancel' h, refines_refl]
  · have e : subN.apply (some n) (some k) = none := by simp [Function2.apply, subN, h]
    rw [e]; cases powQN.apply (some x) (some k) <;> exact missing _

theorem refines_real_power_beyond (x : Option ℝ) (n k c : Option ℕ) (h : Refines (leN.apply (addN.apply k c) n) (some true)) :
    Refines (mul x (powRN.apply x (subN.apply n (addN.apply k c)))) (powRN.apply x (addN.apply (subN.apply n (addN.apply k c)) (some ((1) : ℕ)))) :=
  refines_real_power_truncated x n _ h

theorem refines_real_powers_beyond (x : Option ℝ) (n k c : Option ℕ) (j : ℕ) (h : Refines (leN.apply (addN.apply k c) n) (some true)) :
    Refines (mul (x.map (fun x => x ^ j)) (powRN.apply x (subN.apply n (addN.apply k c)))) (powRN.apply x (addN.apply (subN.apply n (addN.apply k c)) (some j))) :=
  refines_real_powers_truncated x n _ j h

theorem refines_real_power_distance (x : Option ℝ) (n k : Option ℕ) :
    Refines (mul (powRN.apply x k) (powRN.apply x (subN.apply n k))) (powRN.apply x n) := by
  rcases x with _ | x
  · exact missing _
  rcases k with _ | k
  · exact missing _
  rcases n with _ | n
  · rw [show subN.apply none (some k) = none from rfl]; cases powRN.apply (some x) (some k) <;> exact missing _
  by_cases h : k ≤ n
  · have e : subN.apply (some n) (some k) = some (n-k) := by simp [Function2.apply, subN, h]
    rw [e]; simp [powRN, mul, Function2.apply, ← pow_add, Nat.add_sub_cancel' h, refines_refl]
  · have e : subN.apply (some n) (some k) = none := by simp [Function2.apply, subN, h]
    rw [e]; cases powRN.apply (some x) (some k) <;> exact missing _

theorem refines_complex_power_beyond (x : Option ℂ) (n k c : Option ℕ) (h : Refines (leN.apply (addN.apply k c) n) (some true)) :
    Refines (mul x (powCN.apply x (subN.apply n (addN.apply k c)))) (powCN.apply x (addN.apply (subN.apply n (addN.apply k c)) (some ((1) : ℕ)))) :=
  refines_complex_power_truncated x n _ h

theorem refines_complex_powers_beyond (x : Option ℂ) (n k c : Option ℕ) (j : ℕ) (h : Refines (leN.apply (addN.apply k c) n) (some true)) :
    Refines (mul (x.map (fun x => x ^ j)) (powCN.apply x (subN.apply n (addN.apply k c)))) (powCN.apply x (addN.apply (subN.apply n (addN.apply k c)) (some j))) :=
  refines_complex_powers_truncated x n _ j h

theorem refines_complex_power_distance (x : Option ℂ) (n k : Option ℕ) :
    Refines (mul (powCN.apply x k) (powCN.apply x (subN.apply n k))) (powCN.apply x n) := by
  rcases x with _ | x
  · exact missing _
  rcases k with _ | k
  · exact missing _
  rcases n with _ | n
  · rw [show subN.apply none (some k) = none from rfl]; cases powCN.apply (some x) (some k) <;> exact missing _
  by_cases h : k ≤ n
  · have e : subN.apply (some n) (some k) = some (n-k) := by simp [Function2.apply, subN, h]
    rw [e]; simp [powCN, mul, Function2.apply, ← pow_add, Nat.add_sub_cancel' h, refines_refl]
  · have e : subN.apply (some n) (some k) = none := by simp [Function2.apply, subN, h]
    rw [e]; cases powCN.apply (some x) (some k) <;> exact missing _

end QSym.Value
