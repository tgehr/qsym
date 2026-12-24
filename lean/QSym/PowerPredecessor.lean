import QSym.NaturalLog

/-! Powers at a natural less a smaller one, times their base or a power of it. -/
namespace QSym.Value
open OrderArithmetic NaturalLog Functions

theorem refines_natural_power_truncated (x : Option ℕ) (n c : Option ℕ) (_ : Refines (leN.apply c n) (some true)) :
    Refines (mulN.apply x (powNN.apply x (subN.apply n c))) (powNN.apply x (addN.apply (subN.apply n c) (some ((1) : ℕ)))) := by
  rcases x with _ | x
  · exact missing _
  rcases subN.apply n c with _ | k
  · exact missing _
  rw [addN_some]; simp [powNN, mulN, Function2.apply, pow_succ, mul_comm, refines_refl]

theorem refines_natural_powers_truncated (x : Option ℕ) (n c : Option ℕ) (j : ℕ) (_ : Refines (leN.apply c n) (some true)) :
    Refines (mulN.apply (x.map (fun x => x ^ j)) (powNN.apply x (subN.apply n c))) (powNN.apply x (addN.apply (subN.apply n c) (some j))) := by
  rcases x with _ | x
  · exact missing _
  rcases subN.apply n c with _ | k
  · exact missing _
  rw [addN_some]; simp [powNN, mulN, Function2.apply, pow_add, mul_comm, refines_refl]

theorem refines_integer_power_truncated (x : Option ℤ) (n c : Option ℕ) (_ : Refines (leN.apply c n) (some true)) :
    Refines (mulZ.apply x (powZN.apply x (subN.apply n c))) (powZN.apply x (addN.apply (subN.apply n c) (some ((1) : ℕ)))) := by
  rcases x with _ | x
  · exact missing _
  rcases subN.apply n c with _ | k
  · exact missing _
  rw [addN_some]; simp [powZN, mulZ, Function2.apply, pow_succ, mul_comm, refines_refl]

theorem refines_integer_powers_truncated (x : Option ℤ) (n c : Option ℕ) (j : ℕ) (_ : Refines (leN.apply c n) (some true)) :
    Refines (mulZ.apply (x.map (fun x => x ^ j)) (powZN.apply x (subN.apply n c))) (powZN.apply x (addN.apply (subN.apply n c) (some j))) := by
  rcases x with _ | x
  · exact missing _
  rcases subN.apply n c with _ | k
  · exact missing _
  rw [addN_some]; simp [powZN, mulZ, Function2.apply, pow_add, mul_comm, refines_refl]

theorem refines_rational_power_truncated (x : Option ℚ) (n c : Option ℕ) (_ : Refines (leN.apply c n) (some true)) :
    Refines (mulQ.apply x (powQN.apply x (subN.apply n c))) (powQN.apply x (addN.apply (subN.apply n c) (some ((1) : ℕ)))) := by
  rcases x with _ | x
  · exact missing _
  rcases subN.apply n c with _ | k
  · exact missing _
  rw [addN_some]; simp [powQN, mulQ, Function2.apply, pow_succ, mul_comm, refines_refl]

theorem refines_rational_powers_truncated (x : Option ℚ) (n c : Option ℕ) (j : ℕ) (_ : Refines (leN.apply c n) (some true)) :
    Refines (mulQ.apply (x.map (fun x => x ^ j)) (powQN.apply x (subN.apply n c))) (powQN.apply x (addN.apply (subN.apply n c) (some j))) := by
  rcases x with _ | x
  · exact missing _
  rcases subN.apply n c with _ | k
  · exact missing _
  rw [addN_some]; simp [powQN, mulQ, Function2.apply, pow_add, mul_comm, refines_refl]

theorem refines_real_power_truncated (x : Option ℝ) (n c : Option ℕ) (_ : Refines (leN.apply c n) (some true)) :
    Refines (mul x (powRN.apply x (subN.apply n c))) (powRN.apply x (addN.apply (subN.apply n c) (some ((1) : ℕ)))) := by
  rcases x with _ | x
  · exact missing _
  rcases subN.apply n c with _ | k
  · exact missing _
  rw [addN_some]; simp [powRN, mul, Function2.apply, pow_succ, mul_comm, refines_refl]

theorem refines_real_powers_truncated (x : Option ℝ) (n c : Option ℕ) (j : ℕ) (_ : Refines (leN.apply c n) (some true)) :
    Refines (mul (x.map (fun x => x ^ j)) (powRN.apply x (subN.apply n c))) (powRN.apply x (addN.apply (subN.apply n c) (some j))) := by
  rcases x with _ | x
  · exact missing _
  rcases subN.apply n c with _ | k
  · exact missing _
  rw [addN_some]; simp [powRN, mul, Function2.apply, pow_add, mul_comm, refines_refl]

theorem refines_complex_power_truncated (x : Option ℂ) (n c : Option ℕ) (_ : Refines (leN.apply c n) (some true)) :
    Refines (mul x (powCN.apply x (subN.apply n c))) (powCN.apply x (addN.apply (subN.apply n c) (some ((1) : ℕ)))) := by
  rcases x with _ | x
  · exact missing _
  rcases subN.apply n c with _ | k
  · exact missing _
  rw [addN_some]; simp [powCN, mul, Function2.apply, pow_succ, mul_comm, refines_refl]

theorem refines_complex_powers_truncated (x : Option ℂ) (n c : Option ℕ) (j : ℕ) (_ : Refines (leN.apply c n) (some true)) :
    Refines (mul (x.map (fun x => x ^ j)) (powCN.apply x (subN.apply n c))) (powCN.apply x (addN.apply (subN.apply n c) (some j))) := by
  rcases x with _ | x
  · exact missing _
  rcases subN.apply n c with _ | k
  · exact missing _
  rw [addN_some]; simp [powCN, mul, Function2.apply, pow_add, mul_comm, refines_refl]

end QSym.Value
