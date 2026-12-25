import QSym.FlooredExtremes

/-! Tests of the natural below the minimum or the maximum of a natural and a
literal, as tests of that natural. -/
namespace QSym.Value
open OrderArithmetic Functions FlooredExtremes

namespace FlooredTests

/-- A natural above the floor of a number. -/
theorem below {k : ℕ} {x : ℝ} : ⌊x⌋₊ ≤ k ↔ ¬(k : ℝ) + 1 ≤ x := by
  have h := Nat.le_floor_iff' (a := x) (Nat.succ_ne_zero k)
  rw [← not_lt, not_iff_not, ← Nat.succ_le_iff, h]; push_cast; rfl
theorem above {k : ℕ} {x : ℝ} (hk : k ≠ 0) : k ≤ ⌊x⌋₊ ↔ (k : ℝ) ≤ x := Nat.le_floor_iff' hk
theorem apart {x : ℝ} : ⌊x⌋₊ ≠ 0 ↔ 1 ≤ x := by rw [← Nat.one_le_iff_ne_zero, above one_ne_zero, Nat.cast_one]
theorem unit_of {c : ℝ} (h : Refines (Value.le (some (((1) : Int) : ℝ)) (some c)) (some true)) : (1 : ℝ) ≤ c := by
  have := of_true h; exact_mod_cast this
theorem upto_of {k : ℕ} {c : ℝ} (h : Refines (Value.le (realN (some k)) (some c)) (some true)) : (k : ℝ) ≤ c := by
  rw [realN_some] at h; exact of_true h
theorem over_of {k : ℕ} {c : ℝ} (h : Refines (Value.lt (some c) (realN (some k))) (some true)) : c < k := by
  rw [realN_some] at h; exact of_true h
theorem next_of {k : ℕ} {c : ℝ} (h : Refines (Value.le (add (realN (some k)) (some (((1) : Int) : ℝ))) (some c)) (some true)) : (k : ℝ) + 1 ≤ c := by
  rw [realN_some, add_some] at h; have := of_true h; exact_mod_cast this
theorem within_of {k : ℕ} {c : ℝ} (h : Refines (Value.lt (some c) (add (realN (some k)) (some (((1) : Int) : ℝ)))) (some true)) : c < (k : ℝ) + 1 := by
  rw [realN_some, add_some] at h; have := of_true h; exact_mod_cast this
theorem apart_of {k : ℕ} (h : Refines (nonzeroZ.apply (castNZ.apply (some k))) (some true)) : k ≠ 0 := by
  rintro rfl; have := h; simp [nonzeroZ, castNZ, Function1.apply] at this; exact absurd (this _ rfl) (by simp)
theorem real_le {a b : ℕ} : (a : ℝ) + 1 ≤ b ↔ ¬b ≤ a := by
  rw [not_le, ← Nat.succ_le_iff]; exact_mod_cast Iff.rfl

end FlooredTests
open FlooredTests

theorem refines_natural_floored_minimum_nonzero (n : Option ℕ) (c : Option ℝ) (h : Refines (Value.le (some (((1) : Int) : ℝ)) c) (some true)) :
    Refines (nonzeroN.apply (floorN.apply (minR.apply (realN n) c))) (nonzeroN.apply n) := by
  rcases n with _ | n
  · exact missing _
  rcases c with _ | c
  · rw [realN_some]; exact missing _
  have h := unit_of h
  rw [realN_some, min_some, floor_some, nonzeroN_some, nonzeroN_some]
  exact decided (by rw [apart, le_min_iff, Nat.one_le_cast, Nat.one_le_iff_ne_zero]; exact and_iff_left h)
theorem refines_natural_floored_maximum_nonzero (n : Option ℕ) (c : Option ℝ) (h : Refines (Value.le (some (((1) : Int) : ℝ)) c) (some true)) (_ : Defined n) :
    Refines (nonzeroN.apply (floorN.apply (maxR.apply (realN n) c))) (some true) := by
  rcases n with _ | n
  · exact missing _
  rcases c with _ | c
  · rw [realN_some]; exact missing _
  have h := unit_of h
  rw [realN_some, max_some, floor_some, nonzeroN_some]
  exact holds (apart.mpr (le_max_of_le_right h))
theorem refines_natural_floored_minimum_lower (n : Option ℕ) (c : Option ℝ) (k : Option ℕ) (h : Refines (Value.le (realN k) c) (some true)) :
    Refines (leN.apply k (floorN.apply (minR.apply (realN n) c))) (leN.apply k n) := by
  rcases k with _ | k
  · exact missing _
  rcases n with _ | n
  · exact missing _
  rcases c with _ | c
  · rw [realN_some]; exact missing _
  have h := upto_of h
  rw [realN_some, min_some, floor_some, leN_some, leN_some]
  exact decided (by rcases eq_or_ne k 0 with rfl | hk
                    · simp
                    · rw [above hk, le_min_iff, Nat.cast_le]; exact and_iff_left h)
theorem refines_natural_floored_minimum_below (n : Option ℕ) (c : Option ℝ) (k : Option ℕ) (hk : Refines (nonzeroZ.apply (castNZ.apply k)) (some true))
    (h : Refines (Value.lt c (realN k)) (some true)) (_ : Defined n) :
    Refines (leN.apply k (floorN.apply (minR.apply (realN n) c))) (some false) := by
  rcases k with _ | k
  · exact missing _
  rcases n with _ | n
  · exact missing _
  rcases c with _ | c
  · rw [realN_some]; exact missing _
  have h := over_of h
  rw [realN_some, min_some, floor_some, leN_some]
  exact fails (by rw [above (apart_of hk), le_min_iff]; exact fun e => absurd e.2 (not_le.mpr h))
theorem refines_natural_floored_minimum_upper (n : Option ℕ) (c : Option ℝ) (k : Option ℕ)
    (h : Refines (Value.le (add (realN k) (some (((1) : Int) : ℝ))) c) (some true)) :
    Refines (leN.apply (floorN.apply (minR.apply (realN n) c)) k) (leN.apply n k) := by
  rcases n with _ | n
  · exact missing _
  rcases c with _ | c
  · rw [realN_some]; exact missing _
  rcases k with _ | k
  · rw [realN_some, min_some, floor_some]; exact missing _
  have h := next_of h
  rw [realN_some, min_some, floor_some, leN_some, leN_some]
  exact decided (by rw [below, le_min_iff, and_iff_left h, real_le, not_not])
theorem refines_natural_floored_minimum_above (n : Option ℕ) (c : Option ℝ) (k : Option ℕ)
    (h : Refines (Value.lt c (add (realN k) (some (((1) : Int) : ℝ)))) (some true)) (_ : Defined n) :
    Refines (leN.apply (floorN.apply (minR.apply (realN n) c)) k) (some true) := by
  rcases n with _ | n
  · exact missing _
  rcases c with _ | c
  · rw [realN_some]; exact missing _
  rcases k with _ | k
  · rw [realN_some, min_some, floor_some]; exact missing _
  have h := within_of h
  rw [realN_some, min_some, floor_some, leN_some]
  exact holds (by rw [below, le_min_iff]; exact fun e => absurd e.2 (not_le.mpr h))
theorem refines_natural_floored_maximum_lower (n : Option ℕ) (c : Option ℝ) (k : Option ℕ) (h : Refines (Value.lt c (realN k)) (some true)) :
    Refines (leN.apply k (floorN.apply (maxR.apply (realN n) c))) (leN.apply k n) := by
  rcases k with _ | k
  · exact missing _
  rcases n with _ | n
  · exact missing _
  rcases c with _ | c
  · rw [realN_some]; exact missing _
  have h := over_of h
  rw [realN_some, max_some, floor_some, leN_some, leN_some]
  exact decided (by rcases eq_or_ne k 0 with rfl | hk
                    · simp
                    · rw [above hk, le_max_iff, Nat.cast_le]; exact or_iff_left (not_le.mpr h))
theorem refines_natural_floored_maximum_below (n : Option ℕ) (c : Option ℝ) (k : Option ℕ) (h : Refines (Value.le (realN k) c) (some true)) (_ : Defined n) :
    Refines (leN.apply k (floorN.apply (maxR.apply (realN n) c))) (some true) := by
  rcases k with _ | k
  · exact missing _
  rcases n with _ | n
  · exact missing _
  rcases c with _ | c
  · rw [realN_some]; exact missing _
  have h := upto_of h
  rw [realN_some, max_some, floor_some, leN_some]
  exact holds (Nat.le_floor (le_max_of_le_right h))
theorem refines_natural_floored_maximum_upper (n : Option ℕ) (c : Option ℝ) (k : Option ℕ)
    (h : Refines (Value.lt c (add (realN k) (some (((1) : Int) : ℝ)))) (some true)) :
    Refines (leN.apply (floorN.apply (maxR.apply (realN n) c)) k) (leN.apply n k) := by
  rcases n with _ | n
  · exact missing _
  rcases c with _ | c
  · rw [realN_some]; exact missing _
  rcases k with _ | k
  · rw [realN_some, max_some, floor_some]; exact missing _
  have h := within_of h
  rw [realN_some, max_some, floor_some, leN_some, leN_some]
  exact decided (by rw [below, le_max_iff, or_iff_left (not_le.mpr h), real_le, not_not])
theorem refines_natural_floored_maximum_above (n : Option ℕ) (c : Option ℝ) (k : Option ℕ)
    (h : Refines (Value.le (add (realN k) (some (((1) : Int) : ℝ))) c) (some true)) (_ : Defined n) :
    Refines (leN.apply (floorN.apply (maxR.apply (realN n) c)) k) (some false) := by
  rcases n with _ | n
  · exact missing _
  rcases c with _ | c
  · rw [realN_some]; exact missing _
  rcases k with _ | k
  · rw [realN_some, max_some, floor_some]; exact missing _
  have h := next_of h
  rw [realN_some, max_some, floor_some, leN_some]
  exact fails (by rw [below, not_not]; exact le_max_of_le_right h)

end QSym.Value
