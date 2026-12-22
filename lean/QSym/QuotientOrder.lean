import QSym.OrderArithmetic

/-! Orders of naturals and quotients of naturals as signs of the differences of the
dividend and multiples of the divisor, and such signs from known tests. -/
namespace QSym.Value.OrderArithmetic
open Functions

theorem of_none {α : Type} {x y : Option α} (h : x = none) : Refines x y := by subst h; exact missing _
theorem quotient_missing (n : Option ℕ) : divN.apply n (some 0) = none := by cases n <;> simp [divN, Function2.apply]
theorem quotient_some (n : ℕ) {d : ℕ} (hd : d ≠ 0) : divN.apply (some n) (some d) = some (n / d) := by
  simp only [divN, Function2.apply, Option.some_bind, ne_eq, hd, not_false_eq_true, if_true]; rfl
theorem exceeds_iff (x n : ℕ) {d : ℕ} (hd : d ≠ 0) : x < n / d ↔ (d : ℝ) * x + d ≤ n := by
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hd), ← Nat.cast_le (α := ℝ)]; push_cast; constructor <;> intro h <;> nlinarith
theorem reaches_iff (x n : ℕ) {d : ℕ} (hd : d ≠ 0) : x ≤ n / d ↔ (d : ℝ) * x ≤ n := by
  rw [Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hd), ← Nat.cast_le (α := ℝ)]; push_cast; constructor <;> intro h <;> nlinarith
theorem step {a b : ℕ} : (a : ℝ) + 1 ≤ b ↔ a < b := by
  rw [Nat.lt_iff_add_one_le, ← Nat.cast_le (α := ℝ)]; push_cast; rfl
theorem step_mul {n d x : ℕ} : (n : ℝ) + 1 ≤ (d : ℝ) * x ↔ ¬((d : ℝ) * x ≤ n) := by
  have := @step n (d * x); push_cast at this; rw [this, not_le, ← Nat.cast_lt (α := ℝ)]; push_cast; rfl
theorem step_mul_add {n d x : ℕ} : (n : ℝ) + 1 ≤ (d : ℝ) * x + d ↔ ¬((d : ℝ) * x + d ≤ n) := by
  have := @step n (d * x + d); push_cast at this; rw [this, not_le, ← Nat.cast_lt (α := ℝ)]; push_cast; rfl

end QSym.Value.OrderArithmetic
namespace QSym.Value
open OrderArithmetic Functions

theorem refines_quotient_exceeds (x n d : Option ℕ) (h : Refines (Value.le (some (((0) : Int) : ℝ)) (add (add (realN n) (minus (mul (realN d) (realN x)))) (minus (realN d)))) (some true)) :
    Refines (ltN.apply x (divN.apply n d)) (some true) := by
  rcases x with _ | x
  · exact of_none (by cases n <;> cases d <;> simp [divN, Function2.apply, ltN, leN])
  rcases n with _ | n
  · exact of_none (by simp [divN, Function2.apply, ltN, leN])
  rcases d with _ | d
  · exact of_none (by simp [divN, Function2.apply, ltN, leN])
  by_cases hd : d = 0
  · subst hd; rw [quotient_missing]; exact of_none (by simp [Function2.apply, ltN, leN])
  rw [realN_some, realN_some, realN_some] at h; simp only [minus, one, mul_some, add_some, le_some] at h
  have h := of_true h; push_cast at h
  rw [quotient_some n hd, ltN_some]
  exact holds ((exceeds_iff x n hd).mpr (by linarith))
theorem refines_quotient_exceeds_fails (x n d : Option ℕ) (h : Refines (Value.le (some (((0) : Int) : ℝ)) (add (add (add (mul (realN d) (realN x)) (realN d)) (minus (realN n))) (minus one))) (some true)) :
    Refines (ltN.apply x (divN.apply n d)) (some false) := by
  rcases x with _ | x
  · exact of_none (by cases n <;> cases d <;> simp [divN, Function2.apply, ltN, leN])
  rcases n with _ | n
  · exact of_none (by simp [divN, Function2.apply, ltN, leN])
  rcases d with _ | d
  · exact of_none (by simp [divN, Function2.apply, ltN, leN])
  by_cases hd : d = 0
  · subst hd; rw [quotient_missing]; exact of_none (by simp [Function2.apply, ltN, leN])
  rw [realN_some, realN_some, realN_some] at h; simp only [minus, one, mul_some, add_some, le_some] at h
  have h := of_true h; push_cast at h
  rw [quotient_some n hd, ltN_some]
  exact fails (fun k => absurd ((exceeds_iff x n hd).mp k) (step_mul_add.mp (by linarith)))
theorem refines_sign_quotient_exceeds (w : Option ℝ) (x n d r : Option ℕ) (h : Refines (ltN.apply x (divN.apply n d)) (some true))
    (e : Refines (not (nonzero (add w (minus (add (add (add (realN n) (minus (mul (realN d) (realN x)))) (minus (realN d))) (realN r)))))) (some true))
    (hx : Defined x) (hn : Defined n) (hd : Defined d) (hd₀ : Refines (nonzeroN.apply d) (some true)) (hr : Defined r) : Refines (Value.le (some (((0) : Int) : ℝ)) w) (some true) := by
  obtain ⟨x, rfl⟩ := hx; obtain ⟨n, rfl⟩ := hn; obtain ⟨d, rfl⟩ := hd; obtain ⟨r, rfl⟩ := hr
  rcases w with _ | w
  · exact missing _
  have hd : d ≠ 0 := by rw [nonzeroN_some] at hd₀; exact of_true hd₀
  rw [quotient_some n hd, ltN_some] at h; have h := of_true h
  rw [realN_some, realN_some, realN_some, realN_some] at e; simp only [minus, one, mul_some, add_some] at e
  have e := zero_of e; push_cast at e
  have h := (exceeds_iff x n hd).mp h
  rw [le_some]; exact holds (by push_cast; have := Nat.cast_nonneg (α := ℝ) r; linarith)
theorem refines_quotient_reaches (x n d : Option ℕ) (h : Refines (Value.le (some (((0) : Int) : ℝ)) (add (realN n) (minus (mul (realN d) (realN x))))) (some true)) :
    Refines (leN.apply x (divN.apply n d)) (some true) := by
  rcases x with _ | x
  · exact of_none (by cases n <;> cases d <;> simp [divN, Function2.apply, ltN, leN])
  rcases n with _ | n
  · exact of_none (by simp [divN, Function2.apply, ltN, leN])
  rcases d with _ | d
  · exact of_none (by simp [divN, Function2.apply, ltN, leN])
  by_cases hd : d = 0
  · subst hd; rw [quotient_missing]; exact of_none (by simp [Function2.apply, ltN, leN])
  rw [realN_some, realN_some, realN_some] at h; simp only [minus, one, mul_some, add_some, le_some] at h
  have h := of_true h; push_cast at h
  rw [quotient_some n hd, leN_some]
  exact holds ((reaches_iff x n hd).mpr (by linarith))
theorem refines_quotient_reaches_fails (x n d : Option ℕ) (h : Refines (Value.le (some (((0) : Int) : ℝ)) (add (add (mul (realN d) (realN x)) (minus (realN n))) (minus one))) (some true)) :
    Refines (leN.apply x (divN.apply n d)) (some false) := by
  rcases x with _ | x
  · exact of_none (by cases n <;> cases d <;> simp [divN, Function2.apply, ltN, leN])
  rcases n with _ | n
  · exact of_none (by simp [divN, Function2.apply, ltN, leN])
  rcases d with _ | d
  · exact of_none (by simp [divN, Function2.apply, ltN, leN])
  by_cases hd : d = 0
  · subst hd; rw [quotient_missing]; exact of_none (by simp [Function2.apply, ltN, leN])
  rw [realN_some, realN_some, realN_some] at h; simp only [minus, one, mul_some, add_some, le_some] at h
  have h := of_true h; push_cast at h
  rw [quotient_some n hd, leN_some]
  exact fails (fun k => absurd ((reaches_iff x n hd).mp k) (step_mul.mp (by linarith)))
theorem refines_sign_quotient_reaches (w : Option ℝ) (x n d r : Option ℕ) (h : Refines (leN.apply x (divN.apply n d)) (some true))
    (e : Refines (not (nonzero (add w (minus (add (add (realN n) (minus (mul (realN d) (realN x)))) (realN r)))))) (some true))
    (hx : Defined x) (hn : Defined n) (hd : Defined d) (hd₀ : Refines (nonzeroN.apply d) (some true)) (hr : Defined r) : Refines (Value.le (some (((0) : Int) : ℝ)) w) (some true) := by
  obtain ⟨x, rfl⟩ := hx; obtain ⟨n, rfl⟩ := hn; obtain ⟨d, rfl⟩ := hd; obtain ⟨r, rfl⟩ := hr
  rcases w with _ | w
  · exact missing _
  have hd : d ≠ 0 := by rw [nonzeroN_some] at hd₀; exact of_true hd₀
  rw [quotient_some n hd, leN_some] at h; have h := of_true h
  rw [realN_some, realN_some, realN_some, realN_some] at e; simp only [minus, one, mul_some, add_some] at e
  have e := zero_of e; push_cast at e
  have h := (reaches_iff x n hd).mp h
  rw [le_some]; exact holds (by push_cast; have := Nat.cast_nonneg (α := ℝ) r; linarith)
theorem refines_quotient_below (x n d : Option ℕ) (h : Refines (Value.le (some (((0) : Int) : ℝ)) (add (add (mul (realN d) (realN x)) (minus (realN n))) (minus one))) (some true)) :
    Refines (ltN.apply (divN.apply n d) x) (some true) := by
  rcases x with _ | x
  · exact of_none (by cases n <;> cases d <;> simp [divN, Function2.apply, ltN, leN])
  rcases n with _ | n
  · exact of_none (by simp [divN, Function2.apply, ltN, leN])
  rcases d with _ | d
  · exact of_none (by simp [divN, Function2.apply, ltN, leN])
  by_cases hd : d = 0
  · subst hd; rw [quotient_missing]; exact of_none (by simp [Function2.apply, ltN, leN])
  rw [realN_some, realN_some, realN_some] at h; simp only [minus, one, mul_some, add_some, le_some] at h
  have h := of_true h; push_cast at h
  rw [quotient_some n hd, ltN_some]
  exact holds (not_le.mp (fun k => absurd ((reaches_iff x n hd).mp k) (step_mul.mp (by linarith))))
theorem refines_quotient_below_fails (x n d : Option ℕ) (h : Refines (Value.le (some (((0) : Int) : ℝ)) (add (realN n) (minus (mul (realN d) (realN x))))) (some true)) :
    Refines (ltN.apply (divN.apply n d) x) (some false) := by
  rcases x with _ | x
  · exact of_none (by cases n <;> cases d <;> simp [divN, Function2.apply, ltN, leN])
  rcases n with _ | n
  · exact of_none (by simp [divN, Function2.apply, ltN, leN])
  rcases d with _ | d
  · exact of_none (by simp [divN, Function2.apply, ltN, leN])
  by_cases hd : d = 0
  · subst hd; rw [quotient_missing]; exact of_none (by simp [Function2.apply, ltN, leN])
  rw [realN_some, realN_some, realN_some] at h; simp only [minus, one, mul_some, add_some, le_some] at h
  have h := of_true h; push_cast at h
  rw [quotient_some n hd, ltN_some]
  exact fails (not_lt.mpr ((reaches_iff x n hd).mpr (by linarith)))
theorem refines_sign_quotient_below (w : Option ℝ) (x n d r : Option ℕ) (h : Refines (ltN.apply (divN.apply n d) x) (some true))
    (e : Refines (not (nonzero (add w (minus (add (add (add (mul (realN d) (realN x)) (minus (realN n))) (minus one)) (realN r)))))) (some true))
    (hx : Defined x) (hn : Defined n) (hd : Defined d) (hd₀ : Refines (nonzeroN.apply d) (some true)) (hr : Defined r) : Refines (Value.le (some (((0) : Int) : ℝ)) w) (some true) := by
  obtain ⟨x, rfl⟩ := hx; obtain ⟨n, rfl⟩ := hn; obtain ⟨d, rfl⟩ := hd; obtain ⟨r, rfl⟩ := hr
  rcases w with _ | w
  · exact missing _
  have hd : d ≠ 0 := by rw [nonzeroN_some] at hd₀; exact of_true hd₀
  rw [quotient_some n hd, ltN_some] at h; have h := of_true h
  rw [realN_some, realN_some, realN_some, realN_some] at e; simp only [minus, one, mul_some, add_some] at e
  have e := zero_of e; push_cast at e
  have h := step_mul.mpr (fun k => absurd ((reaches_iff x n hd).mpr k) (not_le.mpr h))
  rw [le_some]; exact holds (by push_cast; have := Nat.cast_nonneg (α := ℝ) r; linarith)
theorem refines_quotient_upto (x n d : Option ℕ) (h : Refines (Value.le (some (((0) : Int) : ℝ)) (add (add (add (mul (realN d) (realN x)) (realN d)) (minus (realN n))) (minus one))) (some true)) :
    Refines (leN.apply (divN.apply n d) x) (some true) := by
  rcases x with _ | x
  · exact of_none (by cases n <;> cases d <;> simp [divN, Function2.apply, ltN, leN])
  rcases n with _ | n
  · exact of_none (by simp [divN, Function2.apply, ltN, leN])
  rcases d with _ | d
  · exact of_none (by simp [divN, Function2.apply, ltN, leN])
  by_cases hd : d = 0
  · subst hd; rw [quotient_missing]; exact of_none (by simp [Function2.apply, ltN, leN])
  rw [realN_some, realN_some, realN_some] at h; simp only [minus, one, mul_some, add_some, le_some] at h
  have h := of_true h; push_cast at h
  rw [quotient_some n hd, leN_some]
  exact holds (not_lt.mp (fun k => absurd ((exceeds_iff x n hd).mp k) (step_mul_add.mp (by linarith))))
theorem refines_quotient_upto_fails (x n d : Option ℕ) (h : Refines (Value.le (some (((0) : Int) : ℝ)) (add (add (realN n) (minus (mul (realN d) (realN x)))) (minus (realN d)))) (some true)) :
    Refines (leN.apply (divN.apply n d) x) (some false) := by
  rcases x with _ | x
  · exact of_none (by cases n <;> cases d <;> simp [divN, Function2.apply, ltN, leN])
  rcases n with _ | n
  · exact of_none (by simp [divN, Function2.apply, ltN, leN])
  rcases d with _ | d
  · exact of_none (by simp [divN, Function2.apply, ltN, leN])
  by_cases hd : d = 0
  · subst hd; rw [quotient_missing]; exact of_none (by simp [Function2.apply, ltN, leN])
  rw [realN_some, realN_some, realN_some] at h; simp only [minus, one, mul_some, add_some, le_some] at h
  have h := of_true h; push_cast at h
  rw [quotient_some n hd, leN_some]
  exact fails (not_le.mpr ((exceeds_iff x n hd).mpr (by linarith)))
theorem refines_sign_quotient_upto (w : Option ℝ) (x n d r : Option ℕ) (h : Refines (leN.apply (divN.apply n d) x) (some true))
    (e : Refines (not (nonzero (add w (minus (add (add (add (add (mul (realN d) (realN x)) (realN d)) (minus (realN n))) (minus one)) (realN r)))))) (some true))
    (hx : Defined x) (hn : Defined n) (hd : Defined d) (hd₀ : Refines (nonzeroN.apply d) (some true)) (hr : Defined r) : Refines (Value.le (some (((0) : Int) : ℝ)) w) (some true) := by
  obtain ⟨x, rfl⟩ := hx; obtain ⟨n, rfl⟩ := hn; obtain ⟨d, rfl⟩ := hd; obtain ⟨r, rfl⟩ := hr
  rcases w with _ | w
  · exact missing _
  have hd : d ≠ 0 := by rw [nonzeroN_some] at hd₀; exact of_true hd₀
  rw [quotient_some n hd, leN_some] at h; have h := of_true h
  rw [realN_some, realN_some, realN_some, realN_some] at e; simp only [minus, one, mul_some, add_some] at e
  have e := zero_of e; push_cast at e
  have h := step_mul_add.mpr (fun k => absurd ((exceeds_iff x n hd).mpr k) (not_lt.mpr h))
  rw [le_some]; exact holds (by push_cast; have := Nat.cast_nonneg (α := ℝ) r; linarith)
theorem refines_sign_quotient_multiple (w : Option ℝ) (n d r : Option ℕ)
    (e : Refines (not (nonzero (add w (minus (add (add (realN n) (minus (mul (realN d) (realN (divN.apply n d))))) (realN r)))))) (some true))
    (hn : Defined n) (hd : Defined d) (hd₀ : Refines (nonzeroN.apply d) (some true)) (hr : Defined r) : Refines (Value.le (some (((0) : Int) : ℝ)) w) (some true) := by
  obtain ⟨n, rfl⟩ := hn; obtain ⟨d, rfl⟩ := hd; obtain ⟨r, rfl⟩ := hr
  rcases w with _ | w
  · exact missing _
  have hd : d ≠ 0 := by rw [nonzeroN_some] at hd₀; exact of_true hd₀
  rw [quotient_some n hd] at e
  rw [realN_some, realN_some, realN_some, realN_some] at e; simp only [minus, one, mul_some, add_some] at e
  have e := zero_of e; push_cast at e
  have h := (reaches_iff (n / d) n hd).mp le_rfl
  rw [le_some]; exact holds (by push_cast at h ⊢; have := Nat.cast_nonneg (α := ℝ) r; linarith)
theorem refines_sign_quotient_remainder (w : Option ℝ) (n d r : Option ℕ)
    (e : Refines (not (nonzero (add w (minus (add (add (add (add (mul (realN d) (realN (divN.apply n d))) (realN d)) (minus (realN n))) (minus one)) (realN r)))))) (some true))
    (hn : Defined n) (hd : Defined d) (hd₀ : Refines (nonzeroN.apply d) (some true)) (hr : Defined r) : Refines (Value.le (some (((0) : Int) : ℝ)) w) (some true) := by
  obtain ⟨n, rfl⟩ := hn; obtain ⟨d, rfl⟩ := hd; obtain ⟨r, rfl⟩ := hr
  rcases w with _ | w
  · exact missing _
  have hd : d ≠ 0 := by rw [nonzeroN_some] at hd₀; exact of_true hd₀
  rw [quotient_some n hd] at e
  rw [realN_some, realN_some, realN_some, realN_some] at e; simp only [minus, one, mul_some, add_some] at e
  have e := zero_of e; push_cast at e
  have h := step_mul_add.mpr (fun k => absurd ((exceeds_iff (n / d) n hd).mpr k) (lt_irrefl _))
  rw [le_some]; exact holds (by push_cast at h ⊢; have := Nat.cast_nonneg (α := ℝ) r; linarith)
theorem refines_quotient_nonzero (n d : Option ℕ) (h : Refines (Value.le (some (((0) : Int) : ℝ)) (add (realN n) (minus (realN d)))) (some true)) :
    Refines (nonzeroN.apply (divN.apply n d)) (some true) := by
  rcases n with _ | n
  · exact of_none (by simp [divN, Function1.apply, Function2.apply, nonzeroN])
  rcases d with _ | d
  · exact of_none (by simp [divN, Function1.apply, Function2.apply, nonzeroN])
  by_cases hd : d = 0
  · subst hd; rw [quotient_missing]; exact of_none (by simp [Function1.apply, nonzeroN])
  rw [realN_some, realN_some] at h; simp only [minus, mul_some, add_some, le_some] at h
  have h := of_true h; push_cast at h
  rw [quotient_some n hd, nonzeroN_some]
  exact holds (Nat.pos_iff_ne_zero.mp (Nat.div_pos (by exact_mod_cast (by linarith : (d : ℝ) ≤ n)) (Nat.pos_of_ne_zero hd)))

end QSym.Value
