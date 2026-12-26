import QSym.OrderArithmetic

/-! Natural summands of a number that is not negative without them stand beside its floor in ℕ. -/
namespace QSym.Value
open OrderArithmetic Functions

private theorem floor_some (x : ℝ) : floorN.apply (some x) = some ⌊x⌋₊ := by simp [floorN, Function1.apply]
private theorem addN_some (a b : ℕ) : addN.apply (some a) (some b) = some (a + b) := by simp [addN, Function2.apply]

theorem refines_natural_floor_shift (x : Option ℝ) (n : Option ℕ) (h : Refines (Value.le (some (((0) : Int) : ℝ)) x) (some true)) :
    Refines (floorN.apply (add x (realN n))) (addN.apply (floorN.apply x) n) := by
  rcases x with _ | x
  · exact missing _
  rcases n with _ | n
  · exact missing _
  rw [le_some] at h; have h := of_true h; push_cast at h
  rw [realN_some, add_some, floor_some, floor_some, addN_some, Nat.floor_add_natCast h]; exact refines_of_eq rfl
theorem refines_natural_floor_shift_literal (x c : Option ℝ) (n : Option ℕ) (e : Refines (not (nonzero (add c (minus (realN n))))) (some true))
    (h : Refines (Value.le (some (((0) : Int) : ℝ)) x) (some true)) (hn : Defined n) :
    Refines (floorN.apply (add x c)) (addN.apply (floorN.apply x) n) := by
  obtain ⟨n, rfl⟩ := hn
  rcases x with _ | x
  · exact missing _
  rcases c with _ | c
  · exact missing _
  rw [le_some] at h; have h := of_true h; push_cast at h
  rw [realN_some] at e; simp only [minus, mul_some, add_some] at e
  have e := zero_of e; push_cast at e; have e : c = n := by linarith
  rw [e, add_some, floor_some, floor_some, addN_some, Nat.floor_add_natCast h]; exact refines_of_eq rfl

end QSym.Value
