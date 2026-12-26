import QSym.OrderArithmetic

/-! An order of integers as that of two sums with the same difference. -/
namespace QSym.Value
open OrderArithmetic Functions

private theorem balanced {l r x y : ℝ} (e : Refines (not (nonzero (add (add (some l) (some y)) (minus (add (some r) (some x)))))) (some true)) :
    l + y = r + x := by
  simp only [minus, mul_some, add_some] at e
  have e := zero_of e; push_cast at e; linarith

theorem refines_balanced_integer_le (l r x y : Option ℤ) (e : Refines (not (nonzero (add (add (realZ l) (realZ y))
    (minus (add (realZ r) (realZ x)))))) (some true)) (hx : Defined x) (hy : Defined y) :
    Refines (leZ.apply l r) (leZ.apply x y) := by
  obtain ⟨x, rfl⟩ := hx; obtain ⟨y, rfl⟩ := hy
  rcases l with _ | l
  · exact missing _
  rcases r with _ | r
  · exact missing _
  simp only [realZ_some] at e; have e : l + y = r + x := by exact_mod_cast balanced e
  rw [leZ_some, leZ_some]; exact decided (by omega)
theorem refines_balanced_integer_lt (l r x y : Option ℤ) (e : Refines (not (nonzero (add (add (realZ l) (realZ y))
    (minus (add (realZ r) (realZ x)))))) (some true)) (hx : Defined x) (hy : Defined y) :
    Refines (ltZ.apply l r) (ltZ.apply x y) := by
  obtain ⟨x, rfl⟩ := hx; obtain ⟨y, rfl⟩ := hy
  rcases l with _ | l
  · exact missing _
  rcases r with _ | r
  · exact missing _
  simp only [realZ_some] at e; have e : l + y = r + x := by exact_mod_cast balanced e
  rw [ltZ_some, ltZ_some]; exact decided (by omega)

theorem refines_balanced_natural_le (l r : Option ℤ) (x y : Option ℕ) (e : Refines (not (nonzero (add (add (realZ l) (realN y))
    (minus (add (realZ r) (realN x)))))) (some true)) (hx : Defined x) (hy : Defined y) :
    Refines (leZ.apply l r) (leN.apply x y) := by
  obtain ⟨x, rfl⟩ := hx; obtain ⟨y, rfl⟩ := hy
  rcases l with _ | l
  · exact missing _
  rcases r with _ | r
  · exact missing _
  rw [realN_some, realN_some, realZ_some, realZ_some] at e; have e : l + y = r + x := by exact_mod_cast balanced e
  rw [leZ_some, leN_some]; exact decided (by omega)
theorem refines_balanced_natural_lt (l r : Option ℤ) (x y : Option ℕ) (e : Refines (not (nonzero (add (add (realZ l) (realN y))
    (minus (add (realZ r) (realN x)))))) (some true)) (hx : Defined x) (hy : Defined y) :
    Refines (ltZ.apply l r) (ltN.apply x y) := by
  obtain ⟨x, rfl⟩ := hx; obtain ⟨y, rfl⟩ := hy
  rcases l with _ | l
  · exact missing _
  rcases r with _ | r
  · exact missing _
  rw [realN_some, realN_some, realZ_some, realZ_some] at e; have e : l + y = r + x := by exact_mod_cast balanced e
  rw [ltZ_some, ltN_some]; exact decided (by omega)

end QSym.Value
