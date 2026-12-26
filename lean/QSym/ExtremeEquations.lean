import QSym.OrderArithmetic

/-! An equation of the lesser or the greater of two numbers and one of the two as
their order, and the sums and products of both. -/
namespace QSym.Value
open OrderArithmetic Functions

private theorem greater_some (r s : ℝ) : maxR.apply (some r) (some s) = some (max r s) := by simp [maxR, Function2.apply]
private theorem lesser_some (r s : ℝ) : minR.apply (some r) (some s) = some (min r s) := by simp [minR, Function2.apply]
private theorem lt_some (r s : ℝ) : Value.lt (some r) (some s) = some (decide (r < s)) := rfl
private theorem nonzero_some (r : ℝ) : nonzero (some r) = some (decide (r ≠ 0)) := by simp [nonzero]
private theorem floor_some (x : ℝ) : floorN.apply (some x) = some ⌊x⌋₊ := by simp [floorN, Function1.apply]
private theorem whole (n : ℕ) : castNZ.apply (some n) = some (n : ℤ) := by simp [castNZ, Function1.apply]
private theorem addN_some (a b : ℕ) : addN.apply (some a) (some b) = some (a + b) := by simp [addN, Function2.apply]
private theorem mulN_some (a b : ℕ) : mulN.apply (some a) (some b) = some (a * b) := by simp [mulN, Function2.apply]
private theorem addZ_some (a b : ℤ) : addZ.apply (some a) (some b) = some (a + b) := by simp [addZ, Function2.apply]
private theorem mulZ_some (a b : ℤ) : mulZ.apply (some a) (some b) = some (a * b) := by simp [mulZ, Function2.apply]
private theorem nonzeroZ_some (a : ℤ) : nonzeroZ.apply (some a) = some (decide (a ≠ 0)) := by simp [Function1.apply, nonzeroZ]

theorem refines_real_max_ne_left (x y : Option ℝ) : Refines (nonzero (add (maxR.apply x y) (minus x))) (Value.lt x y) := by
  rcases x with _ | x
  · exact missing _
  rcases y with _ | y
  · exact missing _
  rw [greater_some]; simp only [minus, mul_some, add_some, nonzero_some, lt_some]
  refine decided ?_
  push_cast; rcases le_total x y with h | h
  · rw [max_eq_right h]; exact ⟨fun k => lt_of_le_of_ne h fun e => k (by rw [e]; ring), fun k e => absurd k (by linarith)⟩
  · rw [max_eq_left h]; exact ⟨fun k => absurd (by ring) k, fun k => absurd k (not_lt.mpr h)⟩
theorem refines_real_max_ne_right (x y : Option ℝ) : Refines (nonzero (add (maxR.apply x y) (minus y))) (Value.lt y x) := by
  rcases x with _ | x
  · exact missing _
  rcases y with _ | y
  · exact missing _
  rw [greater_some, max_comm, ← greater_some]; exact refines_real_max_ne_left (some y) (some x)
theorem refines_real_min_ne_left (x y : Option ℝ) : Refines (nonzero (add (minR.apply x y) (minus x))) (Value.lt y x) := by
  rcases x with _ | x
  · exact missing _
  rcases y with _ | y
  · exact missing _
  rw [lesser_some]; simp only [minus, mul_some, add_some, nonzero_some, lt_some]
  refine decided ?_
  push_cast; rcases le_total y x with h | h
  · rw [min_eq_right h]; exact ⟨fun k => lt_of_le_of_ne h fun e => k (by rw [e]; ring), fun k e => absurd k (by linarith)⟩
  · rw [min_eq_left h]; exact ⟨fun k => absurd (by ring) k, fun k => absurd k (not_lt.mpr h)⟩
theorem refines_real_min_ne_right (x y : Option ℝ) : Refines (nonzero (add (minR.apply x y) (minus y))) (Value.lt x y) := by
  rcases x with _ | x
  · exact missing _
  rcases y with _ | y
  · exact missing _
  rw [lesser_some, min_comm, ← lesser_some]; exact refines_real_min_ne_left (some y) (some x)

theorem refines_real_max_ne_literal (x c d : Option ℝ) (h : Refines (not (nonzero (add c d))) (some true)) :
    Refines (nonzero (add (maxR.apply x c) d)) (Value.lt c x) := by
  rcases x with _ | x
  · exact missing _
  rcases c with _ | c
  · exact missing _
  rcases d with _ | d
  · rw [greater_some]; exact missing _
  rw [add_some] at h; have h := zero_of h; obtain rfl : d = -c := by linarith
  have k := refines_real_max_ne_right (some x) (some c)
  simp only [minus, mul_some] at k; push_cast at k; rwa [neg_one_mul] at k
theorem refines_real_min_ne_literal (x c d : Option ℝ) (h : Refines (not (nonzero (add c d))) (some true)) :
    Refines (nonzero (add (minR.apply x c) d)) (Value.lt x c) := by
  rcases x with _ | x
  · exact missing _
  rcases c with _ | c
  · exact missing _
  rcases d with _ | d
  · rw [lesser_some]; exact missing _
  rw [add_some] at h; have h := zero_of h; obtain rfl : d = -c := by linarith
  have k := refines_real_min_ne_right (some x) (some c)
  simp only [minus, mul_some] at k; push_cast at k; rwa [neg_one_mul] at k
theorem refines_real_max_ne_literal_above (x c d : Option ℝ) (h : Refines (Value.lt (add c d) (some (((0) : Int) : ℝ))) (some true)) :
    Refines (nonzero (add (maxR.apply x c) d)) (nonzero (add x d)) := by
  rcases x with _ | x
  · exact missing _
  rcases c with _ | c
  · exact missing _
  rcases d with _ | d
  · rw [greater_some]; exact missing _
  rw [add_some, lt_some] at h; have h := of_true h; push_cast at h
  rw [greater_some, add_some, add_some, nonzero_some, nonzero_some]; refine decided (not_congr ?_)
  rcases le_total x c with k | k
  · rw [max_eq_right k]; constructor <;> intro e <;> linarith
  · rw [max_eq_left k]
theorem refines_real_max_ne_literal_below (x c d : Option ℝ) (h : Refines (Value.lt (some (((0) : Int) : ℝ)) (add c d)) (some true)) (hx : Defined x) :
    Refines (nonzero (add (maxR.apply x c) d)) (some true) := by
  obtain ⟨x, rfl⟩ := hx
  rcases c with _ | c
  · exact missing _
  rcases d with _ | d
  · rw [greater_some]; exact missing _
  rw [add_some, lt_some] at h; have h := of_true h; push_cast at h
  rw [greater_some, add_some, nonzero_some]; exact holds (by have := le_max_right x c; intro e; linarith)
theorem refines_real_min_ne_literal_below (x c d : Option ℝ) (h : Refines (Value.lt (some (((0) : Int) : ℝ)) (add c d)) (some true)) :
    Refines (nonzero (add (minR.apply x c) d)) (nonzero (add x d)) := by
  rcases x with _ | x
  · exact missing _
  rcases c with _ | c
  · exact missing _
  rcases d with _ | d
  · rw [lesser_some]; exact missing _
  rw [add_some, lt_some] at h; have h := of_true h; push_cast at h
  rw [lesser_some, add_some, add_some, nonzero_some, nonzero_some]; refine decided (not_congr ?_)
  rcases le_total x c with k | k
  · rw [min_eq_left k]
  · rw [min_eq_right k]; constructor <;> intro e <;> linarith
theorem refines_real_min_ne_literal_above (x c d : Option ℝ) (h : Refines (Value.lt (add c d) (some (((0) : Int) : ℝ))) (some true)) (hx : Defined x) :
    Refines (nonzero (add (minR.apply x c) d)) (some true) := by
  obtain ⟨x, rfl⟩ := hx
  rcases c with _ | c
  · exact missing _
  rcases d with _ | d
  · rw [lesser_some]; exact missing _
  rw [add_some, lt_some] at h; have h := of_true h; push_cast at h
  rw [lesser_some, add_some, nonzero_some]; exact holds (by have := min_le_right x c; intro e; linarith)

private theorem greater (m n : ℕ) : floorN.apply (maxR.apply (realN (some m)) (realN (some n))) = some (max m n) := by
  rw [realN_some, realN_some, greater_some, floor_some, ← Nat.cast_max, Nat.floor_natCast]
private theorem lesser (m n : ℕ) : floorN.apply (minR.apply (realN (some m)) (realN (some n))) = some (min m n) := by
  rw [realN_some, realN_some, lesser_some, floor_some, ← Nat.cast_min, Nat.floor_natCast]

theorem refines_natural_maximum_ne_left (m n : Option ℕ) :
    Refines (nonzeroZ.apply (addZ.apply (castNZ.apply (floorN.apply (maxR.apply (realN m) (realN n)))) (mulZ.apply (some ((-1) : ℤ)) (castNZ.apply m)))) (ltN.apply m n) := by
  rcases m with _ | m
  · exact missing _
  rcases n with _ | n
  · rw [realN_some]; exact missing _
  rw [greater, whole, whole, mulZ_some, addZ_some, nonzeroZ_some, ltN_some]; exact decided (by omega)
theorem refines_natural_maximum_ne_right (m n : Option ℕ) :
    Refines (nonzeroZ.apply (addZ.apply (castNZ.apply (floorN.apply (maxR.apply (realN m) (realN n)))) (mulZ.apply (some ((-1) : ℤ)) (castNZ.apply n)))) (ltN.apply n m) := by
  rcases m with _ | m
  · exact missing _
  rcases n with _ | n
  · rw [realN_some]; exact missing _
  rw [greater, whole, whole, mulZ_some, addZ_some, nonzeroZ_some, ltN_some]; exact decided (by omega)
theorem refines_natural_minimum_ne_left (m n : Option ℕ) :
    Refines (nonzeroZ.apply (addZ.apply (castNZ.apply (floorN.apply (minR.apply (realN m) (realN n)))) (mulZ.apply (some ((-1) : ℤ)) (castNZ.apply m)))) (ltN.apply n m) := by
  rcases m with _ | m
  · exact missing _
  rcases n with _ | n
  · rw [realN_some]; exact missing _
  rw [lesser, whole, whole, mulZ_some, addZ_some, nonzeroZ_some, ltN_some]; exact decided (by omega)
theorem refines_natural_minimum_ne_right (m n : Option ℕ) :
    Refines (nonzeroZ.apply (addZ.apply (castNZ.apply (floorN.apply (minR.apply (realN m) (realN n)))) (mulZ.apply (some ((-1) : ℤ)) (castNZ.apply n)))) (ltN.apply m n) := by
  rcases m with _ | m
  · exact missing _
  rcases n with _ | n
  · rw [realN_some]; exact missing _
  rw [lesser, whole, whole, mulZ_some, addZ_some, nonzeroZ_some, ltN_some]; exact decided (by omega)
theorem refines_natural_minimum_maximum_sum (m n : Option ℕ) :
    Refines (addN.apply (floorN.apply (minR.apply (realN m) (realN n))) (floorN.apply (maxR.apply (realN m) (realN n)))) (addN.apply m n) := by
  rcases m with _ | m
  · exact missing _
  rcases n with _ | n
  · rw [realN_some]; exact missing _
  rw [greater, lesser, addN_some, addN_some, min_add_max]; exact refines_of_eq rfl
theorem refines_natural_maximum_minimum_sum (m n : Option ℕ) :
    Refines (addN.apply (floorN.apply (maxR.apply (realN m) (realN n))) (floorN.apply (minR.apply (realN m) (realN n)))) (addN.apply m n) := by
  rcases m with _ | m
  · exact missing _
  rcases n with _ | n
  · rw [realN_some]; exact missing _
  rw [greater, lesser, addN_some, addN_some, max_add_min]; exact refines_of_eq rfl
theorem refines_natural_minimum_maximum_product (m n : Option ℕ) :
    Refines (mulN.apply (floorN.apply (minR.apply (realN m) (realN n))) (floorN.apply (maxR.apply (realN m) (realN n)))) (mulN.apply m n) := by
  rcases m with _ | m
  · exact missing _
  rcases n with _ | n
  · rw [realN_some]; exact missing _
  rw [greater, lesser, mulN_some, mulN_some, min_mul_max]; exact refines_of_eq rfl
theorem refines_natural_maximum_minimum_product (m n : Option ℕ) :
    Refines (mulN.apply (floorN.apply (maxR.apply (realN m) (realN n))) (floorN.apply (minR.apply (realN m) (realN n)))) (mulN.apply m n) := by
  rcases m with _ | m
  · exact missing _
  rcases n with _ | n
  · rw [realN_some]; exact missing _
  rw [greater, lesser, mulN_some, mulN_some, max_mul_min]; exact refines_of_eq rfl

end QSym.Value
