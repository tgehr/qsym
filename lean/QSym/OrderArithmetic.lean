import QSym.RefinementBase
import QSym.Functions

/-! Orders of naturals and integers as signs of differences, and such signs from
known tests, whose differences they exceed by a natural. -/
namespace QSym.Value.OrderArithmetic
open Functions

theorem missing {α : Type} (y : Option α) : Refines none y := fun _ h => by cases h
theorem of_true {p : Prop} {d : Decidable p} (h : Refines (some (@decide p d)) (some true)) : p :=
  of_decide_eq_true (Option.some.inj (h _ rfl)).symm
theorem holds {p : Prop} {d : Decidable p} (h : p) : Refines (some (@decide p d)) (some true) :=
  refines_of_eq (congrArg some (decide_eq_true h))
theorem fails {p : Prop} {d : Decidable p} (h : ¬p) : Refines (some (@decide p d)) (some false) :=
  refines_of_eq (congrArg some (decide_eq_false h))
theorem decided {p q : Prop} {d : Decidable p} {e : Decidable q} (h : p ↔ q) : Refines (some (@decide p d)) (some (@decide q e)) :=
  refines_of_eq (congrArg some (by by_cases hp : p <;> simp [hp, h.symm, ← h]))

/-- An integer and a natural as real numbers, as the rules write them. -/
noncomputable abbrev realZ (n : Option ℤ) : Option ℝ := castQR.apply (castZQ.apply n)
noncomputable abbrev realN (n : Option ℕ) : Option ℝ := realZ (castNZ.apply n)
noncomputable abbrev minus (x : Option ℝ) : Option ℝ := mul (some (((-1) : Int) : ℝ)) x
noncomputable abbrev one : Option ℝ := some (((1) : Int) : ℝ)

theorem realZ_some (n : ℤ) : realZ (some n) = some (n : ℝ) := by simp [castQR, castZQ, Function1.apply]
theorem realN_some (n : ℕ) : realN (some n) = some (n : ℝ) := by simp [castQR, castZQ, castNZ, Function1.apply]
theorem add_some (r s : ℝ) : add (some r) (some s) = some (r + s) := rfl
theorem mul_some (r s : ℝ) : mul (some r) (some s) = some (r * s) := rfl
theorem le_some (r s : ℝ) : Value.le (some r) (some s) = some (decide (r ≤ s)) := rfl
theorem leN_some (a b : ℕ) : leN.apply (some a) (some b) = some (decide (a ≤ b)) := by simp [Function2.apply, leN]
theorem ltN_some (a b : ℕ) : ltN.apply (some a) (some b) = some (decide (a < b)) := by simp [Function2.apply, ltN]
theorem leZ_some (a b : ℤ) : leZ.apply (some a) (some b) = some (decide (a ≤ b)) := by simp [Function2.apply, leZ]
theorem ltZ_some (a b : ℤ) : ltZ.apply (some a) (some b) = some (decide (a < b)) := by simp [Function2.apply, ltZ]
theorem nonzeroN_some (a : ℕ) : nonzeroN.apply (some a) = some (decide (a ≠ 0)) := by simp [Function1.apply, nonzeroN]
theorem zero_of {r : ℝ} (h : Refines (not (nonzero (some r))) (some true)) : r = 0 := by
  by_contra n
  simp [nonzero, not, n] at h
  exact absurd (h _ rfl) (by simp)
theorem zero_some (a : ℤ) : not (nonzeroZ.apply (some a)) = some (decide (a = 0)) := by
  by_cases h : a = 0 <;> simp [Function1.apply, nonzeroZ, not, h]

end QSym.Value.OrderArithmetic
namespace QSym.Value
open OrderArithmetic Functions

/-! Orders as signs. -/

theorem refines_natural_le_difference (u v : Option ℕ) (h : Refines (Value.le (some (((0) : Int) : ℝ)) (add (realN v) (minus (realN u)))) (some true)) :
    Refines (leN.apply u v) (some true) := by
  rcases u with _ | u
  · exact missing _
  rcases v with _ | v
  · exact missing _
  rw [realN_some, realN_some] at h; simp only [minus, mul_some, add_some, le_some] at h
  have h := of_true h; push_cast at h
  rw [leN_some]; exact holds (by exact_mod_cast (by linarith : (u : ℝ) ≤ v))
theorem refines_natural_lt_difference (u v : Option ℕ) (h : Refines (Value.le (some (((0) : Int) : ℝ)) (add (add (realN v) (minus (realN u))) (minus one))) (some true)) :
    Refines (ltN.apply u v) (some true) := by
  rcases u with _ | u
  · exact missing _
  rcases v with _ | v
  · exact missing _
  rw [realN_some, realN_some] at h; simp only [minus, one, mul_some, add_some, le_some] at h
  have h := of_true h; push_cast at h
  rw [ltN_some]; exact holds (Nat.lt_of_succ_le (by exact_mod_cast (by push_cast; linarith : ((u + 1 : ℕ) : ℝ) ≤ v)))
theorem refines_natural_le_difference_fails (u v : Option ℕ) (h : Refines (Value.le (some (((0) : Int) : ℝ)) (add (add (realN u) (minus (realN v))) (minus one))) (some true)) :
    Refines (leN.apply u v) (some false) := by
  rcases u with _ | u
  · exact missing _
  rcases v with _ | v
  · exact missing _
  rw [realN_some, realN_some] at h; simp only [minus, one, mul_some, add_some, le_some] at h
  have h := of_true h; push_cast at h
  rw [leN_some]; exact fails (not_le.mpr (Nat.lt_of_succ_le (by exact_mod_cast (by push_cast; linarith : ((v + 1 : ℕ) : ℝ) ≤ u))))
theorem refines_natural_lt_difference_fails (u v : Option ℕ) (h : Refines (Value.le (some (((0) : Int) : ℝ)) (add (realN u) (minus (realN v)))) (some true)) :
    Refines (ltN.apply u v) (some false) := by
  rcases u with _ | u
  · exact missing _
  rcases v with _ | v
  · exact missing _
  rw [realN_some, realN_some] at h; simp only [minus, mul_some, add_some, le_some] at h
  have h := of_true h; push_cast at h
  rw [ltN_some]; exact fails (not_lt.mpr (by exact_mod_cast (by linarith : (v : ℝ) ≤ u)))
theorem refines_integer_le_difference (u v : Option ℤ) (h : Refines (Value.le (some (((0) : Int) : ℝ)) (add (realZ v) (minus (realZ u)))) (some true)) :
    Refines (leZ.apply u v) (some true) := by
  rcases u with _ | u
  · exact missing _
  rcases v with _ | v
  · exact missing _
  rw [realZ_some, realZ_some] at h; simp only [minus, mul_some, add_some, le_some] at h
  have h := of_true h; push_cast at h
  rw [leZ_some]; exact holds (by exact_mod_cast (by linarith : (u : ℝ) ≤ v))
theorem refines_integer_lt_difference (u v : Option ℤ) (h : Refines (Value.le (some (((0) : Int) : ℝ)) (add (add (realZ v) (minus (realZ u))) (minus one))) (some true)) :
    Refines (ltZ.apply u v) (some true) := by
  rcases u with _ | u
  · exact missing _
  rcases v with _ | v
  · exact missing _
  rw [realZ_some, realZ_some] at h; simp only [minus, one, mul_some, add_some, le_some] at h
  have h := of_true h; push_cast at h
  rw [ltZ_some]; exact holds (Int.lt_of_add_one_le (by exact_mod_cast (by push_cast; linarith : ((u + 1 : ℤ) : ℝ) ≤ v)))
theorem refines_integer_le_difference_fails (u v : Option ℤ) (h : Refines (Value.le (some (((0) : Int) : ℝ)) (add (add (realZ u) (minus (realZ v))) (minus one))) (some true)) :
    Refines (leZ.apply u v) (some false) := by
  rcases u with _ | u
  · exact missing _
  rcases v with _ | v
  · exact missing _
  rw [realZ_some, realZ_some] at h; simp only [minus, one, mul_some, add_some, le_some] at h
  have h := of_true h; push_cast at h
  rw [leZ_some]; exact fails (not_le.mpr (Int.lt_of_add_one_le (by exact_mod_cast (by push_cast; linarith : ((v + 1 : ℤ) : ℝ) ≤ u))))
theorem refines_integer_lt_difference_fails (u v : Option ℤ) (h : Refines (Value.le (some (((0) : Int) : ℝ)) (add (realZ u) (minus (realZ v)))) (some true)) :
    Refines (ltZ.apply u v) (some false) := by
  rcases u with _ | u
  · exact missing _
  rcases v with _ | v
  · exact missing _
  rw [realZ_some, realZ_some] at h; simp only [minus, mul_some, add_some, le_some] at h
  have h := of_true h; push_cast at h
  rw [ltZ_some]; exact fails (not_lt.mpr (by exact_mod_cast (by linarith : (v : ℝ) ≤ u)))

/-! Signs from known tests. -/

theorem refines_sign_natural_le (w : Option ℝ) (x y r : Option ℕ) (h : Refines (leN.apply x y) (some true))
    (e : Refines (not (nonzero (add w (minus (add (add (realN y) (minus (realN x))) (realN r)))))) (some true))
    (hx : Defined x) (hy : Defined y) (hr : Defined r) : Refines (Value.le (some (((0) : Int) : ℝ)) w) (some true) := by
  obtain ⟨x, rfl⟩ := hx; obtain ⟨y, rfl⟩ := hy; obtain ⟨r, rfl⟩ := hr
  rcases w with _ | w
  · exact missing _
  rw [leN_some] at h; have h : (x : ℝ) ≤ y := by exact_mod_cast of_true h
  rw [realN_some, realN_some, realN_some] at e; simp only [mul_some, add_some] at e
  have e := zero_of e; push_cast at e
  rw [le_some]; exact holds (by push_cast; have := Nat.cast_nonneg (α := ℝ) r; linarith)
theorem refines_sign_natural_lt (w : Option ℝ) (x y r : Option ℕ) (h : Refines (ltN.apply x y) (some true))
    (e : Refines (not (nonzero (add w (minus (add (add (add (realN y) (minus (realN x))) (minus one)) (realN r)))))) (some true))
    (hx : Defined x) (hy : Defined y) (hr : Defined r) : Refines (Value.le (some (((0) : Int) : ℝ)) w) (some true) := by
  obtain ⟨x, rfl⟩ := hx; obtain ⟨y, rfl⟩ := hy; obtain ⟨r, rfl⟩ := hr
  rcases w with _ | w
  · exact missing _
  rw [ltN_some] at h; have h : ((x + 1 : ℕ) : ℝ) ≤ y := by exact_mod_cast of_true h
  push_cast at h
  rw [realN_some, realN_some, realN_some] at e; simp only [one, mul_some, add_some] at e
  have e := zero_of e; push_cast at e
  rw [le_some]; exact holds (by push_cast; have := Nat.cast_nonneg (α := ℝ) r; linarith)
theorem refines_sign_integer_le (w : Option ℝ) (x y : Option ℤ) (r : Option ℕ) (h : Refines (leZ.apply x y) (some true))
    (e : Refines (not (nonzero (add w (minus (add (add (realZ y) (minus (realZ x))) (realN r)))))) (some true))
    (hx : Defined x) (hy : Defined y) (hr : Defined r) : Refines (Value.le (some (((0) : Int) : ℝ)) w) (some true) := by
  obtain ⟨x, rfl⟩ := hx; obtain ⟨y, rfl⟩ := hy; obtain ⟨r, rfl⟩ := hr
  rcases w with _ | w
  · exact missing _
  rw [leZ_some] at h; have h : (x : ℝ) ≤ y := by exact_mod_cast of_true h
  rw [realZ_some, realZ_some, realN_some] at e; simp only [mul_some, add_some] at e
  have e := zero_of e; push_cast at e
  rw [le_some]; exact holds (by push_cast; have := Nat.cast_nonneg (α := ℝ) r; linarith)
theorem refines_sign_integer_lt (w : Option ℝ) (x y : Option ℤ) (r : Option ℕ) (h : Refines (ltZ.apply x y) (some true))
    (e : Refines (not (nonzero (add w (minus (add (add (add (realZ y) (minus (realZ x))) (minus one)) (realN r)))))) (some true))
    (hx : Defined x) (hy : Defined y) (hr : Defined r) : Refines (Value.le (some (((0) : Int) : ℝ)) w) (some true) := by
  obtain ⟨x, rfl⟩ := hx; obtain ⟨y, rfl⟩ := hy; obtain ⟨r, rfl⟩ := hr
  rcases w with _ | w
  · exact missing _
  rw [ltZ_some] at h; have h : ((x + 1 : ℤ) : ℝ) ≤ y := by exact_mod_cast Int.add_one_le_of_lt (of_true h)
  push_cast at h
  rw [realZ_some, realZ_some, realN_some] at e; simp only [one, mul_some, add_some] at e
  have e := zero_of e; push_cast at e
  rw [le_some]; exact holds (by push_cast; have := Nat.cast_nonneg (α := ℝ) r; linarith)
theorem refines_sign_natural_nonzero (w : Option ℝ) (x r : Option ℕ) (h : Refines (nonzeroN.apply x) (some true))
    (e : Refines (not (nonzero (add w (minus (add (add (realN x) (minus one)) (realN r)))))) (some true))
    (hx : Defined x) (hr : Defined r) : Refines (Value.le (some (((0) : Int) : ℝ)) w) (some true) := by
  obtain ⟨x, rfl⟩ := hx; obtain ⟨r, rfl⟩ := hr
  rcases w with _ | w
  · exact missing _
  rw [nonzeroN_some] at h; have h : ((1 : ℕ) : ℝ) ≤ x := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (of_true h)
  push_cast at h
  rw [realN_some, realN_some] at e; simp only [one, mul_some, add_some] at e
  have e := zero_of e; push_cast at e
  rw [le_some]; exact holds (by push_cast; have := Nat.cast_nonneg (α := ℝ) r; linarith)
theorem refines_sign_integer_zero (w : Option ℝ) (x : Option ℤ) (r : Option ℕ) (h : Refines (not (nonzeroZ.apply x)) (some true))
    (e : Refines (not (nonzero (add w (minus (add (realZ x) (realN r)))))) (some true))
    (hx : Defined x) (hr : Defined r) : Refines (Value.le (some (((0) : Int) : ℝ)) w) (some true) := by
  obtain ⟨x, rfl⟩ := hx; obtain ⟨r, rfl⟩ := hr
  rcases w with _ | w
  · exact missing _
  rw [zero_some] at h; have h := of_true h; subst h
  rw [realZ_some, realN_some] at e; simp only [add_some] at e
  have e := zero_of e; push_cast at e
  rw [le_some]; exact holds (by push_cast; have := Nat.cast_nonneg (α := ℝ) r; linarith)
theorem refines_sign_integer_zero_negated (w : Option ℝ) (x : Option ℤ) (r : Option ℕ) (h : Refines (not (nonzeroZ.apply x)) (some true))
    (e : Refines (not (nonzero (add w (minus (add (minus (realZ x)) (realN r)))))) (some true))
    (hx : Defined x) (hr : Defined r) : Refines (Value.le (some (((0) : Int) : ℝ)) w) (some true) := by
  obtain ⟨x, rfl⟩ := hx; obtain ⟨r, rfl⟩ := hr
  rcases w with _ | w
  · exact missing _
  rw [zero_some] at h; have h := of_true h; subst h
  rw [realZ_some, realN_some] at e; simp only [mul_some, add_some] at e
  have e := zero_of e; push_cast at e
  rw [le_some]; exact holds (by push_cast; have := Nat.cast_nonneg (α := ℝ) r; linarith)

/-! Differences and quotients of naturals. -/

theorem refines_natural_floor_difference (x : Option ℝ) (n m : Option ℕ) (h : Refines (leN.apply m n) (some true))
    (e : Refines (not (nonzero (add x (minus (add (realN n) (minus (realN m))))))) (some true)) (hn : Defined n) (hm : Defined m) :
    Refines (floorN.apply x) (subN.apply n m) := by
  obtain ⟨n, rfl⟩ := hn; obtain ⟨m, rfl⟩ := hm
  rcases x with _ | x
  · exact missing _
  rw [leN_some] at h; have h := of_true h
  rw [realN_some, realN_some] at e; simp only [mul_some, add_some] at e
  have e := zero_of e; push_cast at e
  have k : x = ((n - m : ℕ) : ℝ) := by rw [Nat.cast_sub h]; linarith
  refine refines_of_eq ?_
  simp [floorN, subN, Function1.apply, Function2.apply, k, h]

theorem refines_natural_quotient_below (n d : Option ℕ) (h : Refines (leN.apply (some ((2) : ℕ)) d) (some true)) (hd : Defined d) :
    Refines (ltN.apply (divN.apply n d) n) (nonzeroN.apply n) := by
  obtain ⟨d, rfl⟩ := hd
  rcases n with _ | n
  · exact missing _
  rw [leN_some] at h; have h := of_true h
  have hd : d ≠ 0 := by omega
  have e : divN.apply (some n) (some d) = some (n / d) := by simp only [divN, Function2.apply, Option.some_bind, ne_eq, hd, not_false_eq_true, if_true]; rfl
  rw [e, ltN_some, nonzeroN_some]
  refine decided ⟨fun k hn => by subst hn; simp at k, fun k => Nat.div_lt_self (Nat.pos_of_ne_zero k) (by omega)⟩

end QSym.Value
