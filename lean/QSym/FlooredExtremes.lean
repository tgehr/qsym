import QSym.OrderArithmetic

/-! The minimum and the maximum of a natural and a literal, or of two naturals,
made naturals by their floor: inside of another minimum or maximum. -/
namespace QSym.Value
open OrderArithmetic Functions

namespace FlooredExtremes

theorem min_some (r s : ℝ) : minR.apply (some r) (some s) = some (min r s) := by simp [minR, Function2.apply]
theorem max_some (r s : ℝ) : maxR.apply (some r) (some s) = some (max r s) := by simp [maxR, Function2.apply]
theorem floor_some (r : ℝ) : floorN.apply (some r) = some ⌊r⌋₊ := by simp [floorN, Function1.apply]

/-- A literal that is a natural, from its floor. -/
theorem natural_of {r : ℝ} (h0 : Refines (Value.le (some (((0) : Int) : ℝ)) (some r)) (some true))
    (h : Refines (not (nonzero (add (castQR.apply (castZQ.apply (floorR.apply (some r)))) (mul (some (((-1) : Int) : ℝ)) (some r))))) (some true)) :
    ∃ m : ℕ, r = m := by
  have hr : (0 : ℝ) ≤ r := by have := of_true h0; exact_mod_cast this
  have e : castQR.apply (castZQ.apply (floorR.apply (some r))) = some ((⌊r⌋ : ℤ) : ℝ) := by simp [castQR, castZQ, floorR, Function1.apply]
  rw [e, mul_some, add_some] at h
  have h := zero_of h
  push_cast at h
  have k : (0 : ℤ) ≤ ⌊r⌋ := Int.floor_nonneg.mpr hr
  refine ⟨⌊r⌋.toNat, ?_⟩
  have t : ((⌊r⌋.toNat : ℕ) : ℝ) = (⌊r⌋ : ℝ) := by exact_mod_cast congrArg (Int.cast : ℤ → ℝ) (Int.toNat_of_nonneg k)
  rw [t]; linarith

theorem min_floored (a b : ℕ) : realN (floorN.apply (some (min (a : ℝ) b))) = some (min (a : ℝ) b) := by
  rw [floor_some, ← Nat.cast_min, Nat.floor_natCast, realN_some]
theorem min_naturals (m n : Option ℕ) : realN (floorN.apply (minR.apply (realN m) (realN n))) = minR.apply (realN m) (realN n) := by
  rcases m with _ | m
  · rfl
  rcases n with _ | n
  · rw [realN_some]; rfl
  rw [realN_some, realN_some, min_some]; exact min_floored m n
theorem min_literal (n : Option ℕ) (c : Option ℝ) (h0 : Refines (Value.le (some (((0) : Int) : ℝ)) c) (some true))
    (h : Refines (not (nonzero (add (castQR.apply (castZQ.apply (floorR.apply c))) (mul (some (((-1) : Int) : ℝ)) c)))) (some true)) :
    realN (floorN.apply (minR.apply (realN n) c)) = minR.apply (realN n) c := by
  rcases n with _ | n
  · rfl
  rcases c with _ | c
  · rw [realN_some]; rfl
  obtain ⟨m, rfl⟩ := natural_of h0 h
  rw [realN_some, min_some]; exact min_floored n m

theorem max_floored (a b : ℕ) : realN (floorN.apply (some (max (a : ℝ) b))) = some (max (a : ℝ) b) := by
  rw [floor_some, ← Nat.cast_max, Nat.floor_natCast, realN_some]
theorem max_naturals (m n : Option ℕ) : realN (floorN.apply (maxR.apply (realN m) (realN n))) = maxR.apply (realN m) (realN n) := by
  rcases m with _ | m
  · rfl
  rcases n with _ | n
  · rw [realN_some]; rfl
  rw [realN_some, realN_some, max_some]; exact max_floored m n
theorem max_literal (n : Option ℕ) (c : Option ℝ) (h0 : Refines (Value.le (some (((0) : Int) : ℝ)) c) (some true))
    (h : Refines (not (nonzero (add (castQR.apply (castZQ.apply (floorR.apply c))) (mul (some (((-1) : Int) : ℝ)) c)))) (some true)) :
    realN (floorN.apply (maxR.apply (realN n) c)) = maxR.apply (realN n) c := by
  rcases n with _ | n
  · rfl
  rcases c with _ | c
  · rw [realN_some]; rfl
  obtain ⟨m, rfl⟩ := natural_of h0 h
  rw [realN_some, max_some]; exact max_floored n m

end FlooredExtremes
open FlooredExtremes

theorem refines_real_min_floored_min_naturals (m n : Option ℕ) (y : Option ℝ) :
    Refines (minR.apply (realN (floorN.apply (minR.apply (realN m) (realN n)))) y) (minR.apply (minR.apply (realN m) (realN n)) y) :=
  refines_of_eq (congrArg (fun x => minR.apply x y) (min_naturals m n))
theorem refines_real_min_floored_min_literal (n : Option ℕ) (c y : Option ℝ) (h0 : Refines (Value.le (some (((0) : Int) : ℝ)) c) (some true))
    (h : Refines (not (nonzero (add (castQR.apply (castZQ.apply (floorR.apply c))) (mul (some (((-1) : Int) : ℝ)) c)))) (some true)) :
    Refines (minR.apply (realN (floorN.apply (minR.apply (realN n) c))) y) (minR.apply (minR.apply (realN n) c) y) :=
  refines_of_eq (congrArg (fun x => minR.apply x y) (min_literal n c h0 h))
theorem refines_real_min_floored_max_naturals (m n : Option ℕ) (y : Option ℝ) :
    Refines (minR.apply (realN (floorN.apply (maxR.apply (realN m) (realN n)))) y) (minR.apply (maxR.apply (realN m) (realN n)) y) :=
  refines_of_eq (congrArg (fun x => minR.apply x y) (max_naturals m n))
theorem refines_real_min_floored_max_literal (n : Option ℕ) (c y : Option ℝ) (h0 : Refines (Value.le (some (((0) : Int) : ℝ)) c) (some true))
    (h : Refines (not (nonzero (add (castQR.apply (castZQ.apply (floorR.apply c))) (mul (some (((-1) : Int) : ℝ)) c)))) (some true)) :
    Refines (minR.apply (realN (floorN.apply (maxR.apply (realN n) c))) y) (minR.apply (maxR.apply (realN n) c) y) :=
  refines_of_eq (congrArg (fun x => minR.apply x y) (max_literal n c h0 h))
theorem refines_real_max_floored_min_naturals (m n : Option ℕ) (y : Option ℝ) :
    Refines (maxR.apply (realN (floorN.apply (minR.apply (realN m) (realN n)))) y) (maxR.apply (minR.apply (realN m) (realN n)) y) :=
  refines_of_eq (congrArg (fun x => maxR.apply x y) (min_naturals m n))
theorem refines_real_max_floored_min_literal (n : Option ℕ) (c y : Option ℝ) (h0 : Refines (Value.le (some (((0) : Int) : ℝ)) c) (some true))
    (h : Refines (not (nonzero (add (castQR.apply (castZQ.apply (floorR.apply c))) (mul (some (((-1) : Int) : ℝ)) c)))) (some true)) :
    Refines (maxR.apply (realN (floorN.apply (minR.apply (realN n) c))) y) (maxR.apply (minR.apply (realN n) c) y) :=
  refines_of_eq (congrArg (fun x => maxR.apply x y) (min_literal n c h0 h))
theorem refines_real_max_floored_max_naturals (m n : Option ℕ) (y : Option ℝ) :
    Refines (maxR.apply (realN (floorN.apply (maxR.apply (realN m) (realN n)))) y) (maxR.apply (maxR.apply (realN m) (realN n)) y) :=
  refines_of_eq (congrArg (fun x => maxR.apply x y) (max_naturals m n))
theorem refines_real_max_floored_max_literal (n : Option ℕ) (c y : Option ℝ) (h0 : Refines (Value.le (some (((0) : Int) : ℝ)) c) (some true))
    (h : Refines (not (nonzero (add (castQR.apply (castZQ.apply (floorR.apply c))) (mul (some (((-1) : Int) : ℝ)) c)))) (some true)) :
    Refines (maxR.apply (realN (floorN.apply (maxR.apply (realN n) c))) y) (maxR.apply (maxR.apply (realN n) c) y) :=
  refines_of_eq (congrArg (fun x => maxR.apply x y) (max_literal n c h0 h))

end QSym.Value
