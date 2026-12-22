import QSym.OrderArithmetic

/-! Powers of -1 at exponents that differ by an even number. -/
namespace QSym.Value
open OrderArithmetic Functions

private theorem parity_of {K : Type} [Field K] {pow : Option K → Option ℕ → Option K} (hp : ∀ x n, pow (some x) n = n.map fun n => x ^ n)
    (e f k l : Option ℕ)
    (h : Refines (not (nonzero (add (add (realN e) (mul (some (((2) : Int) : ℝ)) (realN k))) (minus (add (realN f) (mul (some (((2) : Int) : ℝ)) (realN l))))))) (some true))
    (hf : Defined f) (hk : Defined k) (hl : Defined l) : Refines (pow (some (-1)) e) (pow (some (-1)) f) := by
  obtain ⟨f, rfl⟩ := hf; obtain ⟨k, rfl⟩ := hk; obtain ⟨l, rfl⟩ := hl
  rcases e with _ | e
  · rw [hp]; exact missing _
  rw [realN_some, realN_some, realN_some, realN_some] at h; simp only [minus, mul_some, add_some] at h
  have h := zero_of h; push_cast at h
  have h : e + 2 * k = f + 2 * l := by have : ((e + 2 * k : ℕ) : ℝ) = ((f + 2 * l : ℕ) : ℝ) := by push_cast; linarith
                                       exact_mod_cast this
  refine refines_of_eq ?_
  rw [hp, hp]
  have g : ((-1 : K)) ^ (e + 2 * k) = (-1) ^ (f + 2 * l) := by rw [h]
  simpa [pow_add, pow_mul] using g
theorem refines_integer_unit_power_parity (e f k l : Option ℕ)
    (h : Refines (not (nonzero (add (add (realN e) (mul (some (((2) : Int) : ℝ)) (realN k))) (minus (add (realN f) (mul (some (((2) : Int) : ℝ)) (realN l))))))) (some true))
    (hf : Defined f) (hk : Defined k) (hl : Defined l) : Refines (powZN.apply (some ((-1) : ℤ)) e) (powZN.apply (some ((-1) : ℤ)) f) := by
  obtain ⟨f, rfl⟩ := hf; obtain ⟨k, rfl⟩ := hk; obtain ⟨l, rfl⟩ := hl
  rcases e with _ | e
  · exact missing _
  rw [realN_some, realN_some, realN_some, realN_some] at h; simp only [minus, mul_some, add_some] at h
  have h := zero_of h; push_cast at h
  have h : e + 2 * k = f + 2 * l := by have : ((e + 2 * k : ℕ) : ℝ) = ((f + 2 * l : ℕ) : ℝ) := by push_cast; linarith
                                       exact_mod_cast this
  refine refines_of_eq ?_
  have g : ((-1 : ℤ)) ^ (e + 2 * k) = (-1) ^ (f + 2 * l) := by rw [h]
  simpa [Function2.apply, powZN, pow_add, pow_mul] using g
theorem refines_rational_unit_power_parity (e f k l : Option ℕ)
    (h : Refines (not (nonzero (add (add (realN e) (mul (some (((2) : Int) : ℝ)) (realN k))) (minus (add (realN f) (mul (some (((2) : Int) : ℝ)) (realN l))))))) (some true))
    (hf : Defined f) (hk : Defined k) (hl : Defined l) : Refines (powQN.apply (some (((-1) : ℚ) / (1))) e) (powQN.apply (some (((-1) : ℚ) / (1))) f) := by
  have u : (((-1) : ℚ) / (1)) = -1 := by norm_num
  rw [u]; exact parity_of (pow := powQN.apply) (fun x n => by cases n <;> simp [Function2.apply, powQN]) e f k l h hf hk hl
theorem refines_real_unit_power_parity (e f k l : Option ℕ)
    (h : Refines (not (nonzero (add (add (realN e) (mul (some (((2) : Int) : ℝ)) (realN k))) (minus (add (realN f) (mul (some (((2) : Int) : ℝ)) (realN l))))))) (some true))
    (hf : Defined f) (hk : Defined k) (hl : Defined l) : Refines (powRN.apply (some (((-1) : Int) : ℝ)) e) (powRN.apply (some (((-1) : Int) : ℝ)) f) := by
  have u : (((-1) : Int) : ℝ) = -1 := by norm_num
  rw [u]; exact parity_of (pow := powRN.apply) (fun x n => by cases n <;> simp [Function2.apply, powRN]) e f k l h hf hk hl
theorem refines_complex_unit_power_parity (e f k l : Option ℕ)
    (h : Refines (not (nonzero (add (add (realN e) (mul (some (((2) : Int) : ℝ)) (realN k))) (minus (add (realN f) (mul (some (((2) : Int) : ℝ)) (realN l))))))) (some true))
    (hf : Defined f) (hk : Defined k) (hl : Defined l) : Refines (powCN.apply (some ((((-1) : Int) : ℂ) + (((0) : Int) : ℂ) * Complex.I)) e) (powCN.apply (some ((((-1) : Int) : ℂ) + (((0) : Int) : ℂ) * Complex.I)) f) := by
  have u : ((((-1) : Int) : ℂ) + (((0) : Int) : ℂ) * Complex.I) = -1 := by norm_num
  rw [u]; exact parity_of (pow := powCN.apply) (fun x n => by cases n <;> simp [Function2.apply, powCN]) e f k l h hf hk hl

end QSym.Value
