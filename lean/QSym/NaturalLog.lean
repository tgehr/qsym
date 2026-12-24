import QSym.OrderArithmetic

/-! Where the logarithm of a natural is not zero, and that of a quotient by the
base, which is one less from the base on. -/
namespace QSym.Value.NaturalLog
open Functions

theorem log_some {b : ℕ} (hb : 1 < b) (n : ℕ) : logN.apply (some b) (some n) = some (Nat.log b n) := by
  simp [logN, Function2.apply, hb]
theorem log_none {b : ℕ} (hb : ¬1 < b) (n : ℕ) : logN.apply (some b) (some n) = none := by
  simp [logN, Function2.apply, hb]
theorem div_some {d : ℕ} (hd : d ≠ 0) (n : ℕ) : divN.apply (some n) (some d) = some (n / d) := by
  simp only [divN, Function2.apply, Option.some_bind, ne_eq, hd, not_false_eq_true, if_true]; rfl
theorem addN_some (a b : ℕ) : addN.apply (some a) (some b) = some (a + b) := by simp [addN, Function2.apply]
theorem mulN_some (a b : ℕ) : mulN.apply (some a) (some b) = some (a * b) := by simp [mulN, Function2.apply]
theorem powNN_some (a b : ℕ) : powNN.apply (some a) (some b) = some (a ^ b) := by simp [powNN, Function2.apply]

/-- From the base on, the logarithm is one more than that of the quotient. -/
theorem log_quotient {b n : ℕ} (hb : 1 < b) (h : b ≤ n) : Nat.log b (n / b) + 1 = Nat.log b n := by
  have p : 0 < Nat.log b n := Nat.log_pos hb h
  rw [Nat.log_div_base]; omega

end QSym.Value.NaturalLog
namespace QSym.Value
open OrderArithmetic NaturalLog Functions

theorem refines_natural_log_nonzero (b n : Option ℕ) :
    Refines (nonzeroN.apply (logN.apply b n)) (leN.apply b n) := by
  rcases b with _ | b
  · exact missing _
  rcases n with _ | n
  · exact missing _
  by_cases hb : 1 < b
  · rw [log_some hb, nonzeroN_some, leN_some]
    refine decided ⟨fun h => ?_, fun h => (Nat.log_pos hb h).ne'⟩
    by_contra k
    exact h (Nat.log_eq_zero_iff.mpr (Or.inl (by omega)))
  · rw [log_none hb]; exact missing _

theorem refines_natural_log_quotient (b n : Option ℕ) (h : Refines (leN.apply b n) (some true)) :
    Refines (addN.apply (logN.apply b (divN.apply n b)) (some ((1) : ℕ))) (logN.apply b n) := by
  rcases b with _ | b
  · exact missing _
  rcases n with _ | n
  · exact missing _
  rw [leN_some] at h; have h := of_true h
  by_cases hb : 1 < b
  · rw [div_some (by omega), log_some hb, log_some hb, addN_some, log_quotient hb h]; exact refines_refl _
  · rcases Nat.eq_zero_or_pos b with rfl | hp
    · exact fun _ e => by simp [logN, divN, addN, Function2.apply] at e
    · rw [div_some (by omega), log_none hb]; exact missing _

theorem refines_natural_log_quotient_power (b n : Option ℕ) (h : Refines (leN.apply b n) (some true)) :
    Refines (mulN.apply b (powNN.apply b (logN.apply b (divN.apply n b)))) (powNN.apply b (logN.apply b n)) := by
  rcases b with _ | b
  · exact missing _
  rcases n with _ | n
  · exact missing _
  rw [leN_some] at h; have h := of_true h
  by_cases hb : 1 < b
  · rw [div_some (by omega), log_some hb, log_some hb, powNN_some, powNN_some, mulN_some, ← log_quotient hb h, pow_succ, mul_comm]; exact refines_refl _
  · rcases Nat.eq_zero_or_pos b with rfl | hp
    · exact fun _ e => by simp [logN, divN, mulN, powNN, Function2.apply] at e
    · rw [div_some (by omega), log_none hb]; exact fun _ e => by simp [mulN, powNN, Function2.apply] at e

theorem refines_natural_mask_log (b n : Option ℕ) (hb : Refines (leN.apply (some ((2) : ℕ)) b) (some true)) (h : Defined b) :
    Refines (mask (leN.apply b n) (logN.apply b n)) (logN.apply b n) := by
  obtain ⟨b, rfl⟩ := h
  rw [leN_some] at hb; have hb := of_true hb
  rcases n with _ | n
  · exact missing _
  rw [leN_some]
  by_cases h : b ≤ n
  · rw [decide_eq_true h]; exact refines_refl _
  · rw [decide_eq_false h, log_some (by omega), Nat.log_eq_zero_iff.mpr (Or.inl (by omega))]; exact refines_refl _

end QSym.Value
