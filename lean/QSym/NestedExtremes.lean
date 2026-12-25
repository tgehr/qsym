import QSym.FlooredTests

/-! The greater of three numbers, two of which compare, is that of the greater of
these and the other one, and so with the lesser; and the greater or the lesser of
a natural and an integer, or of two integers, made one by its floor, is it inside
of another one. -/
namespace QSym.Value
open OrderArithmetic Functions FlooredExtremes

namespace NestedExtremes
theorem lost {α β γ : Type} (f : Function2 α β γ) (x : Option α) (y : Option γ) : Refines (f.apply x none) y := by
  cases x <;> exact missing _
end NestedExtremes

theorem refines_real_nested_maximum_right (x y z : Option ℝ) (h : Refines (Value.le y z) (some true)) : Refines (maxR.apply (maxR.apply x y) z) (maxR.apply x z) := by
  rcases x with _ | x
  · exact missing _
  rcases y with _ | y
  · exact missing _
  rcases z with _ | z
  · exact NestedExtremes.lost _ _ _
  have h : y ≤ z := of_true h
  simp only [max_some]; exact refines_of_eq (congrArg some (by rw [max_assoc, max_eq_right h]))

theorem refines_real_nested_maximum_left (x y z : Option ℝ) (h : Refines (Value.le x z) (some true)) : Refines (maxR.apply (maxR.apply x y) z) (maxR.apply y z) := by
  rcases x with _ | x
  · exact missing _
  rcases y with _ | y
  · exact missing _
  rcases z with _ | z
  · exact NestedExtremes.lost _ _ _
  have h : x ≤ z := of_true h
  simp only [max_some]; exact refines_of_eq (congrArg some (by rw [max_comm x y, max_assoc, max_eq_right h]))

theorem refines_real_nested_maximum_right_turned (x y z : Option ℝ) (h : Refines (Value.le y z) (some true)) : Refines (maxR.apply z (maxR.apply x y)) (maxR.apply z x) := by
  rcases z with _ | z
  · exact missing _
  rcases x with _ | x
  · exact missing _
  rcases y with _ | y
  · exact missing _
  have h : y ≤ z := of_true h
  simp only [max_some]; exact refines_of_eq (congrArg some (by rw [max_comm x y, ← max_assoc, max_eq_left h]))

theorem refines_real_nested_maximum_left_turned (x y z : Option ℝ) (h : Refines (Value.le x z) (some true)) : Refines (maxR.apply z (maxR.apply x y)) (maxR.apply z y) := by
  rcases z with _ | z
  · exact missing _
  rcases x with _ | x
  · exact missing _
  rcases y with _ | y
  · exact missing _
  have h : x ≤ z := of_true h
  simp only [max_some]; exact refines_of_eq (congrArg some (by rw [← max_assoc, max_eq_left h]))

theorem refines_real_nested_minimum_right (x y z : Option ℝ) (h : Refines (Value.le z y) (some true)) : Refines (minR.apply (minR.apply x y) z) (minR.apply x z) := by
  rcases x with _ | x
  · exact missing _
  rcases y with _ | y
  · exact missing _
  rcases z with _ | z
  · exact NestedExtremes.lost _ _ _
  have h : z ≤ y := of_true h
  simp only [min_some]; exact refines_of_eq (congrArg some (by rw [min_assoc, min_eq_right h]))

theorem refines_real_nested_minimum_left (x y z : Option ℝ) (h : Refines (Value.le z x) (some true)) : Refines (minR.apply (minR.apply x y) z) (minR.apply y z) := by
  rcases x with _ | x
  · exact missing _
  rcases y with _ | y
  · exact missing _
  rcases z with _ | z
  · exact NestedExtremes.lost _ _ _
  have h : z ≤ x := of_true h
  simp only [min_some]; exact refines_of_eq (congrArg some (by rw [min_comm x y, min_assoc, min_eq_right h]))

theorem refines_real_nested_minimum_right_turned (x y z : Option ℝ) (h : Refines (Value.le z y) (some true)) : Refines (minR.apply z (minR.apply x y)) (minR.apply z x) := by
  rcases z with _ | z
  · exact missing _
  rcases x with _ | x
  · exact missing _
  rcases y with _ | y
  · exact missing _
  have h : z ≤ y := of_true h
  simp only [min_some]; exact refines_of_eq (congrArg some (by rw [min_comm x y, ← min_assoc, min_eq_left h]))

theorem refines_real_nested_minimum_left_turned (x y z : Option ℝ) (h : Refines (Value.le z x) (some true)) : Refines (minR.apply z (minR.apply x y)) (minR.apply z y) := by
  rcases z with _ | z
  · exact missing _
  rcases x with _ | x
  · exact missing _
  rcases y with _ | y
  · exact missing _
  have h : z ≤ x := of_true h
  simp only [min_some]; exact refines_of_eq (congrArg some (by rw [← min_assoc, min_eq_left h]))

namespace NestedExtremes
theorem floor_natural (m : ℕ) : floorN.apply (some (m : ℝ)) = some m := by rw [floor_some, Nat.floor_natCast]
theorem whole_max (m : ℕ) (z : ℤ) : realN (floorN.apply (some (max (m : ℝ) (z : ℝ)))) = some (max (m : ℝ) (z : ℝ)) := by
  rcases le_total (z : ℝ) (m : ℝ) with h | h
  · rw [max_eq_left h, floor_natural, realN_some]
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ z by exact_mod_cast (Nat.cast_nonneg (α := ℝ) m).trans h)
    rw [max_eq_right h, Int.cast_natCast, floor_natural, realN_some]
theorem whole_min (m : ℕ) (z : ℤ) (h0 : 0 ≤ z) : realN (floorN.apply (some (min (m : ℝ) (z : ℝ)))) = some (min (m : ℝ) (z : ℝ)) := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  rw [Int.cast_natCast, ← Nat.cast_min, floor_natural, realN_some]
theorem floored (r : ℝ) : floorR.apply (some r) = some ⌊r⌋ := by simp [floorR, Function1.apply]
theorem floored_max (z w : ℤ) : realZ (floorR.apply (some (max (z : ℝ) (w : ℝ)))) = some (max (z : ℝ) (w : ℝ)) := by
  rw [← Int.cast_max, floored, Int.floor_intCast, realZ_some]
theorem floored_min (z w : ℤ) : realZ (floorR.apply (some (min (z : ℝ) (w : ℝ)))) = some (min (z : ℝ) (w : ℝ)) := by
  rw [← Int.cast_min, floored, Int.floor_intCast, realZ_some]
end NestedExtremes

theorem refines_real_nested_whole_maximum (m : Option ℕ) (z : Option ℤ) (y : Option ℝ) :
    Refines (maxR.apply (realN (floorN.apply (maxR.apply (realN m) (realZ z)))) y) (maxR.apply (maxR.apply (realN m) (realZ z)) y) := by
  rcases m with _ | m
  · exact missing _
  rcases z with _ | z
  · rw [realN_some]; exact missing _
  rw [realN_some, realZ_some, max_some, NestedExtremes.whole_max]; exact refines_refl _
theorem refines_real_nested_whole_maximum_turned (m : Option ℕ) (z : Option ℤ) (y : Option ℝ) :
    Refines (maxR.apply (realN (floorN.apply (maxR.apply (realZ z) (realN m)))) y) (maxR.apply (maxR.apply (realZ z) (realN m)) y) := by
  rcases z with _ | z
  · exact missing _
  rcases m with _ | m
  · rw [realZ_some]; exact missing _
  rw [realN_some, realZ_some, max_some, max_comm, NestedExtremes.whole_max]; exact refines_refl _
theorem refines_real_nested_whole_minimum (m : Option ℕ) (z : Option ℤ) (y : Option ℝ) (h : Refines (leZ.apply (some ((0) : ℤ)) z) (some true)) :
    Refines (minR.apply (realN (floorN.apply (minR.apply (realN m) (realZ z)))) y) (minR.apply (minR.apply (realN m) (realZ z)) y) := by
  rcases m with _ | m
  · exact missing _
  rcases z with _ | z
  · rw [realN_some]; exact missing _
  rw [leZ_some] at h; rw [realN_some, realZ_some, min_some, NestedExtremes.whole_min m z (of_true h)]; exact refines_refl _
theorem refines_real_nested_whole_minimum_turned (m : Option ℕ) (z : Option ℤ) (y : Option ℝ) (h : Refines (leZ.apply (some ((0) : ℤ)) z) (some true)) :
    Refines (minR.apply (realN (floorN.apply (minR.apply (realZ z) (realN m)))) y) (minR.apply (minR.apply (realZ z) (realN m)) y) := by
  rcases z with _ | z
  · exact missing _
  rcases m with _ | m
  · rw [realZ_some]; exact missing _
  rw [leZ_some] at h; rw [realN_some, realZ_some, min_some, min_comm, NestedExtremes.whole_min m z (of_true h)]; exact refines_refl _
theorem refines_real_nested_integer_maximum (z w : Option ℤ) (y : Option ℝ) :
    Refines (maxR.apply (realZ (floorR.apply (maxR.apply (realZ z) (realZ w)))) y) (maxR.apply (maxR.apply (realZ z) (realZ w)) y) := by
  rcases z with _ | z
  · exact missing _
  rcases w with _ | w
  · rw [realZ_some]; exact missing _
  rw [realZ_some, realZ_some, max_some, NestedExtremes.floored_max]; exact refines_refl _
theorem refines_real_nested_integer_minimum (z w : Option ℤ) (y : Option ℝ) :
    Refines (minR.apply (realZ (floorR.apply (minR.apply (realZ z) (realZ w)))) y) (minR.apply (minR.apply (realZ z) (realZ w)) y) := by
  rcases z with _ | z
  · exact missing _
  rcases w with _ | w
  · rw [realZ_some]; exact missing _
  rw [realZ_some, realZ_some, min_some, NestedExtremes.floored_min]; exact refines_refl _

end QSym.Value
