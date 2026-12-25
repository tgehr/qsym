import QSym.Binding

/-! Where a square root, a logarithm, a quotient of naturals or a power is
defined, read from its arguments: a test of these, or that one of them is
defined where the other is a number that it is defined with. -/

namespace QSym.Binding

theorem defined_sqrt (x : Option ℝ) {z : Option ℝ} (hz : z = some 0) :
    definedValue (Functions.sqrtR.apply x) = holdsValue (Value.le z x) := by
  subst hz; rcases x with _ | x
  · rfl
  · by_cases h : 0 ≤ x <;> simp [definedValue, holdsValue, Functions.sqrtR, Value.le, Function1.apply, h]

theorem defined_log (x : Option ℝ) {z : Option ℝ} (hz : z = some 0) :
    definedValue (Functions.logR.apply x) = holdsValue (Value.lt z x) := by
  subst hz; rcases x with _ | x
  · rfl
  · by_cases h : 0 < x <;> simp [definedValue, holdsValue, Functions.logR, Value.lt, Function1.apply, h]

theorem defined_log2 (x : Option ℝ) {z : Option ℝ} (hz : z = some 0) :
    definedValue (Functions.log2R.apply x) = holdsValue (Value.lt z x) := by
  subst hz; rcases x with _ | x
  · rfl
  · by_cases h : 0 < x <;> simp [definedValue, holdsValue, Functions.log2R, Value.lt, Function1.apply, h]

theorem defined_log10 (x : Option ℝ) {z : Option ℝ} (hz : z = some 0) :
    definedValue (Functions.log10R.apply x) = holdsValue (Value.lt z x) := by
  subst hz; rcases x with _ | x
  · rfl
  · by_cases h : 0 < x <;> simp [definedValue, holdsValue, Functions.log10R, Value.lt, Function1.apply, h]

theorem defined_quotient (x y : Option ℕ) :
    definedValue (Functions.divN.apply x y) =
      Value.and (definedValue x) (holdsValue (Functions.nonzeroN.apply y)) := by
  rcases x with _ | x <;> rcases y with _ | y
  · rfl
  · rfl
  · rfl
  · by_cases h : y = 0 <;>
      simp [definedValue, holdsValue, Functions.divN, Functions.nonzeroN, Function1.apply, Function2.apply, Value.and, h]

/-- A logarithm of a natural to a number above one is defined where the natural is. -/
theorem defined_log_literal {x : Option ℕ} (y : Option ℕ) {b : ℕ} (hx : x = some b)
    (hb : decide (1 < b) = true) : definedValue (Functions.logN.apply x y) = definedValue y := by
  subst hx; rcases y with _ | y
  · rfl
  · simp [definedValue, Functions.logN, Function2.apply, of_decide_eq_true hb]

/-- A power of a positive number is defined where the exponent is. -/
theorem defined_power_base {x : Option ℝ} (y : Option ℝ) {q : ℚ} (hx : x = some (q : ℝ))
    (hq : decide (0 < q) = true) : definedValue (Functions.powerR.apply x y) = definedValue y := by
  have h : (0 : ℝ) < (q : ℝ) := by exact_mod_cast of_decide_eq_true hq
  subst hx; rcases y with _ | y
  · rfl
  · simp [definedValue, Functions.powerR, Function2.apply, h]

/-- A power of a number apart from zero is defined where its integer exponent is. -/
theorem defined_power_rational {x : Option ℚ} (y : Option ℤ) {q : ℚ} (hx : x = some q)
    (hq : decide (q ≠ 0) = true) : definedValue (Functions.powQZ.apply x y) = definedValue y := by
  have h : q ≠ 0 := of_decide_eq_true hq
  subst hx; rcases y with _ | y
  · rfl
  · simp [definedValue, Functions.powQZ, Function2.apply, h]

theorem defined_power_real {x : Option ℝ} (y : Option ℤ) {q : ℚ} (hx : x = some (q : ℝ))
    (hq : decide (q ≠ 0) = true) : definedValue (Functions.powRZ.apply x y) = definedValue y := by
  have h : (q : ℝ) ≠ 0 := by exact_mod_cast of_decide_eq_true hq
  subst hx; rcases y with _ | y
  · rfl
  · simp [definedValue, Functions.powRZ, Function2.apply, h]

private theorem apart_integer {q : ℚ} (hd : decide (q.den ≠ 1) = true) (n : ℤ) : (q : ℝ) ≠ (n : ℝ) := by
  intro h
  have : q = (n : ℚ) := by exact_mod_cast h
  exact of_decide_eq_true hd (by rw [this]; rfl)

/-- A power with a positive exponent that is no integer is defined at the
numbers from zero on, and with a negative one at the positive numbers. -/
theorem defined_power_exponent (x : Option ℝ) {y z : Option ℝ} {q : ℚ} (hz : z = some 0)
    (hy : y = some (q : ℝ)) (hq : decide (0 < q) = true) (hd : decide (q.den ≠ 1) = true) :
    definedValue (Functions.powerR.apply x y) = holdsValue (Value.le z x) := by
  have h : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast le_of_lt (of_decide_eq_true hq)
  have k : ¬ ∃ n : ℤ, (q : ℝ) = (n : ℝ) := fun ⟨n, e⟩ => apart_integer hd n e
  subst hz hy; rcases x with _ | x
  · rfl
  · rcases lt_trichotomy x 0 with u | u | u
    · simp [definedValue, holdsValue, Functions.powerR, Value.le, Function2.apply, k, not_lt.mpr u.le, not_le.mpr u, u.ne]
    · simp [definedValue, holdsValue, Functions.powerR, Value.le, Function2.apply, u, h]
    · simp [definedValue, holdsValue, Functions.powerR, Value.le, Function2.apply, u, u.le]

theorem defined_power_negative (x : Option ℝ) {y z : Option ℝ} {q : ℚ} (hz : z = some 0)
    (hy : y = some (q : ℝ)) (hq : decide (q < 0) = true) (hd : decide (q.den ≠ 1) = true) :
    definedValue (Functions.powerR.apply x y) = holdsValue (Value.lt z x) := by
  have h : (q : ℝ) < 0 := by exact_mod_cast of_decide_eq_true hq
  have k : ¬ ∃ n : ℤ, (q : ℝ) = (n : ℝ) := fun ⟨n, e⟩ => apart_integer hd n e
  subst hz hy; rcases x with _ | x
  · rfl
  · rcases lt_trichotomy x 0 with u | u | u
    · simp [definedValue, holdsValue, Functions.powerR, Value.lt, Function2.apply, k, not_lt.mpr u.le, u.ne]
    · simp [definedValue, holdsValue, Functions.powerR, Value.lt, Function2.apply, u, not_le.mpr h]
    · simp [definedValue, holdsValue, Functions.powerR, Value.lt, Function2.apply, u]

end QSym.Binding
