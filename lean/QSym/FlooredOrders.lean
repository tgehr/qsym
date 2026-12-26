import QSym.OrderArithmetic

/-! Orders and equations of naturals with a floor in ℕ as those of the number below
the floor, and those of the greater of two integers, written as the one and the
floor of the difference. -/
namespace QSym.Value
open OrderArithmetic Functions

private theorem lt_some (r s : ℝ) : Value.lt (some r) (some s) = some (decide (r < s)) := rfl
private theorem floor_some (x : ℝ) : floorN.apply (some x) = some ⌊x⌋₊ := by simp [floorN, Function1.apply]
private theorem whole (n : ℕ) : castNZ.apply (some n) = some (n : ℤ) := by simp [castNZ, Function1.apply]
private theorem addZ_some (a b : ℤ) : addZ.apply (some a) (some b) = some (a + b) := by simp [addZ, Function2.apply]
private theorem mulZ_some (a b : ℤ) : mulZ.apply (some a) (some b) = some (a * b) := by simp [mulZ, Function2.apply]
private theorem nonzeroZ_some (a : ℤ) : nonzeroZ.apply (some a) = some (decide (a ≠ 0)) := by simp [Function1.apply, nonzeroZ]

private theorem either (p q : Prop) [Decidable p] [Decidable q] : Value.or (some (decide p)) (some (decide q)) = some (decide (p ∨ q)) := by
  by_cases h : p <;> by_cases k : q <;> simp [Value.or, h, k]

theorem refines_natural_floor_le (x : Option ℝ) (n : Option ℕ) :
    Refines (leN.apply (floorN.apply x) n) (Value.lt x (add (realN n) one)) := by
  rcases x with _ | x
  · exact missing _
  rcases n with _ | n
  · rw [floor_some]; exact missing _
  rw [floor_some, leN_some, realN_some, add_some, lt_some]
  refine decided ?_
  rw [← Nat.lt_succ_iff, Nat.floor_lt' (Nat.succ_ne_zero n)]; push_cast; rfl
theorem refines_natural_floor_lt (x : Option ℝ) (n : Option ℕ) (h : Refines (leN.apply (some (1 : ℕ)) n) (some true)) :
    Refines (ltN.apply (floorN.apply x) n) (Value.lt x (realN n)) := by
  rcases x with _ | x
  · exact missing _
  rcases n with _ | n
  · rw [floor_some]; exact missing _
  rw [leN_some] at h; have h := of_true h
  rw [floor_some, ltN_some, realN_some, lt_some]; exact decided (Nat.floor_lt' (by omega))
theorem refines_natural_lt_floor (x : Option ℝ) (n : Option ℕ) :
    Refines (ltN.apply n (floorN.apply x)) (Value.le (add (realN n) one) x) := by
  rcases n with _ | n
  · exact missing _
  rcases x with _ | x
  · exact missing _
  rw [floor_some, ltN_some, realN_some, add_some, le_some]
  refine decided ?_
  rw [← Nat.succ_le_iff, Nat.le_floor_iff' (Nat.succ_ne_zero n)]; push_cast; rfl
theorem refines_natural_le_floor (x : Option ℝ) (n : Option ℕ) (h : Refines (leN.apply (some (1 : ℕ)) n) (some true)) :
    Refines (leN.apply n (floorN.apply x)) (Value.le (realN n) x) := by
  rcases n with _ | n
  · exact missing _
  rcases x with _ | x
  · exact missing _
  rw [leN_some] at h; have h := of_true h
  rw [floor_some, leN_some, realN_some, le_some]; exact decided (Nat.le_floor_iff' (by omega))
theorem refines_natural_le_floor_known (x : Option ℝ) (n : Option ℕ) (h : Refines (Value.le (realN n) x) (some true)) :
    Refines (leN.apply n (floorN.apply x)) (some true) := by
  rcases n with _ | n
  · exact missing _
  rcases x with _ | x
  · exact missing _
  rw [realN_some, le_some] at h; have h := of_true h
  rw [floor_some, leN_some]; exact holds (Nat.le_floor h)
theorem refines_natural_floor_lt_known (x : Option ℝ) (n : Option ℕ) (h : Refines (Value.le (realN n) x) (some true)) :
    Refines (ltN.apply (floorN.apply x) n) (some false) := by
  rcases x with _ | x
  · exact missing _
  rcases n with _ | n
  · rw [floor_some]; exact missing _
  rw [realN_some, le_some] at h; have h := of_true h
  rw [floor_some, ltN_some]; exact fails (Nat.not_lt.mpr (Nat.le_floor h))
theorem refines_natural_floor_nonzero (x : Option ℝ) : Refines (nonzeroN.apply (floorN.apply x)) (Value.le one x) := by
  rcases x with _ | x
  · exact missing _
  rw [floor_some, nonzeroN_some, le_some]
  refine decided ?_
  rw [← Nat.pos_iff_ne_zero, Nat.floor_pos]; push_cast; rfl
theorem refines_natural_floor_ne (x : Option ℝ) (n : Option ℤ) (h : Refines (leZ.apply (some (1 : ℤ)) n) (some true)) :
    Refines (nonzeroZ.apply (addZ.apply (castNZ.apply (floorN.apply x)) (mulZ.apply (some ((-1) : ℤ)) n)))
      (Value.or (Value.lt x (realZ n)) (Value.le (add (realZ n) one) x)) := by
  rcases x with _ | x
  · exact missing _
  rcases n with _ | n
  · rw [floor_some, whole]; exact missing _
  rw [leZ_some] at h; have h := of_true h; obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n)
  rw [floor_some, whole, mulZ_some, addZ_some, nonzeroZ_some, realZ_some, add_some, lt_some, le_some]
  have low := Nat.floor_lt' (a := x) (n := n) (by omega)
  have high := Nat.le_floor_iff' (a := x) (Nat.succ_ne_zero n)
  push_cast at high
  have e : ((⌊x⌋₊ : ℤ) + -1 * (n : ℤ) ≠ 0) ↔ (x < (n : ℝ) ∨ (n : ℝ) + 1 ≤ x) := by
    rw [← low, ← high]; omega
  push_cast; rw [either]; exact decided e

/-- The floor of a difference of integers, in ℕ. -/
private theorem rest {x : ℝ} {a b : ℤ} (e : Refines (not (nonzero (add (some x) (minus (add (realZ (some b)) (minus (realZ (some a)))))))) (some true)) :
    floorN.apply (some x) = some (b - a).toNat := by
  rw [realZ_some, realZ_some] at e; simp only [minus, mul_some, add_some] at e
  have e := zero_of e; push_cast at e
  have k : x = ((b - a : ℤ) : ℝ) := by push_cast; linarith
  rw [floor_some, k, ← Int.floor_toNat, Int.floor_intCast]

theorem refines_floored_rest_nonzero (d : Option ℤ) (x : Option ℝ) (a b : Option ℤ)
    (h : Refines (not (nonzero (add (realZ d) (minus (add (add (realZ a) (realN (floorN.apply x))) (minus (realZ b))))))) (some true))
    (e : Refines (not (nonzero (add x (minus (add (realZ b) (minus (realZ a))))))) (some true))
    (hx : Defined x) (ha : Defined a) (hb : Defined b) :
    Refines (nonzeroZ.apply d) (ltZ.apply b a) := by
  obtain ⟨x, rfl⟩ := hx; obtain ⟨a, rfl⟩ := ha; obtain ⟨b, rfl⟩ := hb
  rcases d with _ | d
  · exact missing _
  rw [rest e] at h; simp only [realN_some, realZ_some, minus, mul_some, add_some] at h; have h := zero_of h; push_cast at h
  have h : d = a + ((b - a).toNat : ℤ) - b := by
    have k : ((d : ℤ) : ℝ) = ((a + ((b - a).toNat : ℤ) - b : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast k
  rw [nonzeroZ_some, ltZ_some]; exact decided (by omega)

theorem refines_floored_rest_nonzero_negated (d : Option ℤ) (x : Option ℝ) (a b : Option ℤ)
    (h : Refines (not (nonzero (add (minus (realZ d)) (minus (add (add (realZ a) (realN (floorN.apply x))) (minus (realZ b))))))) (some true))
    (e : Refines (not (nonzero (add x (minus (add (realZ b) (minus (realZ a))))))) (some true))
    (hx : Defined x) (ha : Defined a) (hb : Defined b) :
    Refines (nonzeroZ.apply d) (ltZ.apply b a) := by
  obtain ⟨x, rfl⟩ := hx; obtain ⟨a, rfl⟩ := ha; obtain ⟨b, rfl⟩ := hb
  rcases d with _ | d
  · exact missing _
  rw [rest e] at h; simp only [realN_some, realZ_some, minus, mul_some, add_some] at h; have h := zero_of h; push_cast at h
  have h : -d = a + ((b - a).toNat : ℤ) - b := by
    have k : ((-d : ℤ) : ℝ) = ((a + ((b - a).toNat : ℤ) - b : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast k
  rw [nonzeroZ_some, ltZ_some]; exact decided (by omega)

theorem refines_floored_rest_natural_le (l r : Option ℕ) (x : Option ℝ) (a b : Option ℤ)
    (h : Refines (not (nonzero (add (add (realN l) (minus (realN r))) (minus (add (add (realZ a) (realN (floorN.apply x))) (minus (realZ b))))))) (some true))
    (e : Refines (not (nonzero (add x (minus (add (realZ b) (minus (realZ a))))))) (some true))
    (hx : Defined x) (ha : Defined a) (hb : Defined b) :
    Refines (leN.apply l r) (leZ.apply a b) := by
  obtain ⟨x, rfl⟩ := hx; obtain ⟨a, rfl⟩ := ha; obtain ⟨b, rfl⟩ := hb
  rcases l with _ | l
  · exact missing _
  rcases r with _ | r
  · exact missing _
  rw [rest e] at h; simp only [realN_some, realZ_some, minus, mul_some, add_some] at h; have h := zero_of h; push_cast at h
  have h : ((l : ℕ) : ℤ) - ((r : ℕ) : ℤ) = a + ((b - a).toNat : ℤ) - b := by
    have k : ((((l : ℕ) : ℤ) - ((r : ℕ) : ℤ) : ℤ) : ℝ) = ((a + ((b - a).toNat : ℤ) - b : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast k
  rw [leN_some, leZ_some]; exact decided (by omega)

theorem refines_floored_rest_natural_lt (l r : Option ℕ) (x : Option ℝ) (a b : Option ℤ)
    (h : Refines (not (nonzero (add (add (realN r) (minus (realN l))) (minus (add (add (realZ a) (realN (floorN.apply x))) (minus (realZ b))))))) (some true))
    (e : Refines (not (nonzero (add x (minus (add (realZ b) (minus (realZ a))))))) (some true))
    (hx : Defined x) (ha : Defined a) (hb : Defined b) :
    Refines (ltN.apply l r) (ltZ.apply b a) := by
  obtain ⟨x, rfl⟩ := hx; obtain ⟨a, rfl⟩ := ha; obtain ⟨b, rfl⟩ := hb
  rcases l with _ | l
  · exact missing _
  rcases r with _ | r
  · exact missing _
  rw [rest e] at h; simp only [realN_some, realZ_some, minus, mul_some, add_some] at h; have h := zero_of h; push_cast at h
  have h : ((r : ℕ) : ℤ) - ((l : ℕ) : ℤ) = a + ((b - a).toNat : ℤ) - b := by
    have k : ((((r : ℕ) : ℤ) - ((l : ℕ) : ℤ) : ℤ) : ℝ) = ((a + ((b - a).toNat : ℤ) - b : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast k
  rw [ltN_some, ltZ_some]; exact decided (by omega)

theorem refines_floored_rest_natural_above (l r : Option ℕ) (x : Option ℝ) (a b : Option ℤ)
    (h : Refines (not (nonzero (add (add (realN r) (minus (realN l))) (minus (add (add (realZ a) (realN (floorN.apply x))) (minus (realZ b))))))) (some true))
    (e : Refines (not (nonzero (add x (minus (add (realZ b) (minus (realZ a))))))) (some true))
    (hx : Defined x) (ha : Defined a) (hb : Defined b) :
    Refines (leN.apply l r) (some true) := by
  obtain ⟨x, rfl⟩ := hx; obtain ⟨a, rfl⟩ := ha; obtain ⟨b, rfl⟩ := hb
  rcases l with _ | l
  · exact missing _
  rcases r with _ | r
  · exact missing _
  rw [rest e] at h; simp only [realN_some, realZ_some, minus, mul_some, add_some] at h; have h := zero_of h; push_cast at h
  have h : ((r : ℕ) : ℤ) - ((l : ℕ) : ℤ) = a + ((b - a).toNat : ℤ) - b := by
    have k : ((((r : ℕ) : ℤ) - ((l : ℕ) : ℤ) : ℤ) : ℝ) = ((a + ((b - a).toNat : ℤ) - b : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast k
  rw [leN_some]; exact holds (by omega)

theorem refines_floored_rest_natural_below (l r : Option ℕ) (x : Option ℝ) (a b : Option ℤ)
    (h : Refines (not (nonzero (add (add (realN l) (minus (realN r))) (minus (add (add (realZ a) (realN (floorN.apply x))) (minus (realZ b))))))) (some true))
    (e : Refines (not (nonzero (add x (minus (add (realZ b) (minus (realZ a))))))) (some true))
    (hx : Defined x) (ha : Defined a) (hb : Defined b) :
    Refines (ltN.apply l r) (some false) := by
  obtain ⟨x, rfl⟩ := hx; obtain ⟨a, rfl⟩ := ha; obtain ⟨b, rfl⟩ := hb
  rcases l with _ | l
  · exact missing _
  rcases r with _ | r
  · exact missing _
  rw [rest e] at h; simp only [realN_some, realZ_some, minus, mul_some, add_some] at h; have h := zero_of h; push_cast at h
  have h : ((l : ℕ) : ℤ) - ((r : ℕ) : ℤ) = a + ((b - a).toNat : ℤ) - b := by
    have k : ((((l : ℕ) : ℤ) - ((r : ℕ) : ℤ) : ℤ) : ℝ) = ((a + ((b - a).toNat : ℤ) - b : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast k
  rw [ltN_some]; exact fails (by omega)

theorem refines_floored_rest_integer_le (l r : Option ℤ) (x : Option ℝ) (a b : Option ℤ)
    (h : Refines (not (nonzero (add (add (realZ l) (minus (realZ r))) (minus (add (add (realZ a) (realN (floorN.apply x))) (minus (realZ b))))))) (some true))
    (e : Refines (not (nonzero (add x (minus (add (realZ b) (minus (realZ a))))))) (some true))
    (hx : Defined x) (ha : Defined a) (hb : Defined b) :
    Refines (leZ.apply l r) (leZ.apply a b) := by
  obtain ⟨x, rfl⟩ := hx; obtain ⟨a, rfl⟩ := ha; obtain ⟨b, rfl⟩ := hb
  rcases l with _ | l
  · exact missing _
  rcases r with _ | r
  · exact missing _
  rw [rest e] at h; simp only [realN_some, realZ_some, minus, mul_some, add_some] at h; have h := zero_of h; push_cast at h
  have h : l - r = a + ((b - a).toNat : ℤ) - b := by
    have k : ((l - r : ℤ) : ℝ) = ((a + ((b - a).toNat : ℤ) - b : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast k
  rw [leZ_some, leZ_some]; exact decided (by omega)

theorem refines_floored_rest_integer_lt (l r : Option ℤ) (x : Option ℝ) (a b : Option ℤ)
    (h : Refines (not (nonzero (add (add (realZ r) (minus (realZ l))) (minus (add (add (realZ a) (realN (floorN.apply x))) (minus (realZ b))))))) (some true))
    (e : Refines (not (nonzero (add x (minus (add (realZ b) (minus (realZ a))))))) (some true))
    (hx : Defined x) (ha : Defined a) (hb : Defined b) :
    Refines (ltZ.apply l r) (ltZ.apply b a) := by
  obtain ⟨x, rfl⟩ := hx; obtain ⟨a, rfl⟩ := ha; obtain ⟨b, rfl⟩ := hb
  rcases l with _ | l
  · exact missing _
  rcases r with _ | r
  · exact missing _
  rw [rest e] at h; simp only [realN_some, realZ_some, minus, mul_some, add_some] at h; have h := zero_of h; push_cast at h
  have h : r - l = a + ((b - a).toNat : ℤ) - b := by
    have k : ((r - l : ℤ) : ℝ) = ((a + ((b - a).toNat : ℤ) - b : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast k
  rw [ltZ_some, ltZ_some]; exact decided (by omega)

theorem refines_floored_rest_integer_above (l r : Option ℤ) (x : Option ℝ) (a b : Option ℤ)
    (h : Refines (not (nonzero (add (add (realZ r) (minus (realZ l))) (minus (add (add (realZ a) (realN (floorN.apply x))) (minus (realZ b))))))) (some true))
    (e : Refines (not (nonzero (add x (minus (add (realZ b) (minus (realZ a))))))) (some true))
    (hx : Defined x) (ha : Defined a) (hb : Defined b) :
    Refines (leZ.apply l r) (some true) := by
  obtain ⟨x, rfl⟩ := hx; obtain ⟨a, rfl⟩ := ha; obtain ⟨b, rfl⟩ := hb
  rcases l with _ | l
  · exact missing _
  rcases r with _ | r
  · exact missing _
  rw [rest e] at h; simp only [realN_some, realZ_some, minus, mul_some, add_some] at h; have h := zero_of h; push_cast at h
  have h : r - l = a + ((b - a).toNat : ℤ) - b := by
    have k : ((r - l : ℤ) : ℝ) = ((a + ((b - a).toNat : ℤ) - b : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast k
  rw [leZ_some]; exact holds (by omega)

theorem refines_floored_rest_integer_below (l r : Option ℤ) (x : Option ℝ) (a b : Option ℤ)
    (h : Refines (not (nonzero (add (add (realZ l) (minus (realZ r))) (minus (add (add (realZ a) (realN (floorN.apply x))) (minus (realZ b))))))) (some true))
    (e : Refines (not (nonzero (add x (minus (add (realZ b) (minus (realZ a))))))) (some true))
    (hx : Defined x) (ha : Defined a) (hb : Defined b) :
    Refines (ltZ.apply l r) (some false) := by
  obtain ⟨x, rfl⟩ := hx; obtain ⟨a, rfl⟩ := ha; obtain ⟨b, rfl⟩ := hb
  rcases l with _ | l
  · exact missing _
  rcases r with _ | r
  · exact missing _
  rw [rest e] at h; simp only [realN_some, realZ_some, minus, mul_some, add_some] at h; have h := zero_of h; push_cast at h
  have h : l - r = a + ((b - a).toNat : ℤ) - b := by
    have k : ((l - r : ℤ) : ℝ) = ((a + ((b - a).toNat : ℤ) - b : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast k
  rw [ltZ_some]; exact fails (by omega)

theorem refines_natural_floor_difference_none (x : Option ℝ) (n m : Option ℕ) (h : Refines (leN.apply n m) (some true))
    (e : Refines (not (nonzero (add x (minus (add (realN n) (minus (realN m))))))) (some true)) (hx : Defined x) (hn : Defined n) (hm : Defined m) :
    Refines (floorN.apply x) (some (0 : ℕ)) := by
  obtain ⟨x, rfl⟩ := hx; obtain ⟨n, rfl⟩ := hn; obtain ⟨m, rfl⟩ := hm
  rw [leN_some] at h; have h := of_true h
  rw [realN_some, realN_some] at e; simp only [minus, mul_some, add_some] at e
  have e := zero_of e; push_cast at e
  have k : (n : ℝ) ≤ m := by exact_mod_cast h
  rw [floor_some, Nat.floor_of_nonpos (by linarith)]; exact refines_of_eq rfl

theorem refines_floored_rest_sum (t : Option ℕ) (x : Option ℝ) (a b c : Option ℕ) (h : Refines (leN.apply a b) (some true))
    (s : Refines (not (nonzero (add (realN t) (minus (add (add (realN a) (realN (floorN.apply x))) (realN c)))))) (some true))
    (e : Refines (not (nonzero (add x (minus (add (realN b) (minus (realN a))))))) (some true))
    (hx : Defined x) (ha : Defined a) (hb : Defined b) (hc : Defined c) : Refines t (addN.apply b c) := by
  obtain ⟨x, rfl⟩ := hx; obtain ⟨a, rfl⟩ := ha; obtain ⟨b, rfl⟩ := hb; obtain ⟨c, rfl⟩ := hc
  rcases t with _ | t
  · exact missing _
  rw [leN_some] at h; have h := of_true h
  rw [realN_some, realN_some] at e; simp only [minus, mul_some, add_some] at e
  have e := zero_of e; push_cast at e
  have k : x = ((b - a : ℕ) : ℝ) := by rw [Nat.cast_sub h]; linarith
  rw [floor_some, k, Nat.floor_natCast] at s; simp only [realN_some, minus, mul_some, add_some] at s
  have s := zero_of s; rw [Nat.cast_sub h] at s; push_cast at s
  have g : t = b + c := by exact_mod_cast (by linarith : (t : ℝ) = b + c)
  rw [g]; exact refines_of_eq (by simp [addN, Function2.apply])

end QSym.Value
