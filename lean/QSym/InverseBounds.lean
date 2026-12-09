import QSym.RefinementBase

/-! A comparison of a number with the inverse of a term, as comparisons of
the term itself.

A positive number below the inverse says that the term is positive:
`y ≤ x⁻¹` holds exactly where `0 < x` and `x ≤ 1/y`. In the same way a
negative number above the inverse says that the term is negative,
`x⁻¹ ≤ y` exactly where `x < 0` and `1/y ≤ x`. On the other side of the
inverse the comparison holds for one sign of `x` altogether: `x⁻¹ ≤ y`
for a positive `y` exactly where `x < 0` or `1/y ≤ x`, and `y ≤ x⁻¹` for
a negative `y` exactly where `0 < x` or `x ≤ 1/y`. With a product,
`z·x⁻¹ ≤ y` for a positive `y`, the sign of `x` has to be known: for a
positive `x` that is `z/y ≤ x`, and for a negative one the comparison
turns round. A number in front of the inverse goes to the other side
first, `y ≤ z·x⁻¹` to `y/z ≤ x⁻¹` for a positive `z`.

At `x = 0` the inverse is missing and so is the comparison: there the
right-hand sides have a value where the left has none, which a rule may
do. -/
namespace QSym.Value

private theorem pos_lt {a : ℝ} (ha : 0 < a) (u v : ℝ) : a * u < a * v ↔ u < v :=
  mul_lt_mul_left ha
private theorem pos_le {a : ℝ} (ha : 0 < a) (u v : ℝ) : a * u ≤ a * v ↔ u ≤ v :=
  mul_le_mul_left ha
private theorem neg_lt {a : ℝ} (ha : a < 0) (u v : ℝ) : a * u < a * v ↔ v < u :=
  mul_lt_mul_left_of_neg ha
private theorem neg_le {a : ℝ} (ha : a < 0) (u v : ℝ) : a * u ≤ a * v ↔ v ≤ u :=
  mul_le_mul_left_of_neg ha
private theorem cancel {a : ℝ} (ha : a ≠ 0) (c : ℝ) : a * (c * a⁻¹) = c := by
  field_simp

private theorem positive {a : ℝ} (hx : Refines (lt (some (((0 : Int) : ℝ))) (some a)) (some true)) :
    0 < a := by simpa [Refines, lt] using hx

private theorem negative {a : ℝ} (hx : Refines (lt (some a) (some (((0 : Int) : ℝ)))) (some true)) :
    a < 0 := by simpa [Refines, lt] using hx

theorem refines_real_inverse_lt_positive_bound (x y : Option ℝ)
    (hy : Refines (lt (some (((0 : Int) : ℝ))) y) (some true)) :
    Refines (lt (inv x) y) (or (lt x (some (((0 : Int) : ℝ)))) (lt (mul (some (((1 : Int) : ℝ))) (inv y)) x)) := by
  classical
  cases x with
  | none => intro v h; simp [inv, lt, le] at h
  | some a =>
    cases y with
    | none => intro v h; simp [inv, lt, le] at h
    | some b =>
      have hb := positive hy
      have b0 : b ≠ 0 := hb.ne'
      by_cases h0 : a = 0
      · intro v h; simp [inv, lt, le, h0] at h
      · apply refines_of_eq
        rcases lt_or_gt_of_ne h0 with ha | ha
        · have hi : a⁻¹ < b := lt_trans (inv_lt_zero.mpr ha) hb
          have h1 : a⁻¹ < b := hi
          have hn : ¬ 0 < a := not_lt.mpr ha.le
          simp [inv, lt, le, mul, Value.and, Value.or, h0, b0, ha, hn, h1]
        · have h1 : a⁻¹ < b ↔ 1 < a * b := by rw [← pos_lt ha, mul_inv_cancel₀ ha.ne']
          have h2 : 1 * b⁻¹ < a ↔ 1 < b * a := by rw [← pos_lt hb, cancel hb.ne']
          have key : a⁻¹ < b ↔ 1 * b⁻¹ < a := by rw [h1, h2, mul_comm]
          have hn : ¬ a < 0 := not_lt.mpr ha.le
          simp [inv, lt, le, mul, Value.and, Value.or, h0, b0, ha, hn, key]

theorem refines_real_inverse_le_positive_bound (x y : Option ℝ)
    (hy : Refines (lt (some (((0 : Int) : ℝ))) y) (some true)) :
    Refines (le (inv x) y) (or (lt x (some (((0 : Int) : ℝ)))) (le (mul (some (((1 : Int) : ℝ))) (inv y)) x)) := by
  classical
  cases x with
  | none => intro v h; simp [inv, lt, le] at h
  | some a =>
    cases y with
    | none => intro v h; simp [inv, lt, le] at h
    | some b =>
      have hb := positive hy
      have b0 : b ≠ 0 := hb.ne'
      by_cases h0 : a = 0
      · intro v h; simp [inv, lt, le, h0] at h
      · apply refines_of_eq
        rcases lt_or_gt_of_ne h0 with ha | ha
        · have hi : a⁻¹ < b := lt_trans (inv_lt_zero.mpr ha) hb
          have h1 : a⁻¹ ≤ b := le_of_lt hi
          have hn : ¬ 0 < a := not_lt.mpr ha.le
          simp [inv, lt, le, mul, Value.and, Value.or, h0, b0, ha, hn, h1]
        · have h1 : a⁻¹ ≤ b ↔ 1 ≤ a * b := by rw [← pos_le ha, mul_inv_cancel₀ ha.ne']
          have h2 : 1 * b⁻¹ ≤ a ↔ 1 ≤ b * a := by rw [← pos_le hb, cancel hb.ne']
          have key : a⁻¹ ≤ b ↔ 1 * b⁻¹ ≤ a := by rw [h1, h2, mul_comm]
          have hn : ¬ a < 0 := not_lt.mpr ha.le
          simp [inv, lt, le, mul, Value.and, Value.or, h0, b0, ha, hn, key]

theorem refines_real_lt_inverse_positive_bound (x y : Option ℝ)
    (hy : Refines (lt (some (((0 : Int) : ℝ))) y) (some true)) :
    Refines (lt y (inv x)) (and (lt (some (((0 : Int) : ℝ))) x) (lt x (mul (some (((1 : Int) : ℝ))) (inv y)))) := by
  classical
  cases x with
  | none => intro v h; simp [inv, lt, le] at h
  | some a =>
    cases y with
    | none => intro v h; simp [inv, lt, le] at h
    | some b =>
      have hb := positive hy
      have b0 : b ≠ 0 := hb.ne'
      by_cases h0 : a = 0
      · intro v h; simp [inv, lt, le, h0] at h
      · apply refines_of_eq
        rcases lt_or_gt_of_ne h0 with ha | ha
        · have hi : a⁻¹ < b := lt_trans (inv_lt_zero.mpr ha) hb
          have h1 : ¬ b < a⁻¹ := not_lt.mpr (le_of_lt hi)
          have hn : ¬ 0 < a := not_lt.mpr ha.le
          simp [inv, lt, le, mul, Value.and, Value.or, h0, b0, ha, hn, h1]
        · have h1 : b < a⁻¹ ↔ a * b < 1 := by rw [← pos_lt ha, mul_inv_cancel₀ ha.ne']
          have h2 : a < 1 * b⁻¹ ↔ b * a < 1 := by rw [← pos_lt hb, cancel hb.ne']
          have key : b < a⁻¹ ↔ a < 1 * b⁻¹ := by rw [h1, h2, mul_comm]
          have hn : ¬ a < 0 := not_lt.mpr ha.le
          simp [inv, lt, le, mul, Value.and, Value.or, h0, b0, ha, hn, key]

theorem refines_real_le_inverse_positive_bound (x y : Option ℝ)
    (hy : Refines (lt (some (((0 : Int) : ℝ))) y) (some true)) :
    Refines (le y (inv x)) (and (lt (some (((0 : Int) : ℝ))) x) (le x (mul (some (((1 : Int) : ℝ))) (inv y)))) := by
  classical
  cases x with
  | none => intro v h; simp [inv, lt, le] at h
  | some a =>
    cases y with
    | none => intro v h; simp [inv, lt, le] at h
    | some b =>
      have hb := positive hy
      have b0 : b ≠ 0 := hb.ne'
      by_cases h0 : a = 0
      · intro v h; simp [inv, lt, le, h0] at h
      · apply refines_of_eq
        rcases lt_or_gt_of_ne h0 with ha | ha
        · have hi : a⁻¹ < b := lt_trans (inv_lt_zero.mpr ha) hb
          have h1 : ¬ b ≤ a⁻¹ := not_le.mpr hi
          have hn : ¬ 0 < a := not_lt.mpr ha.le
          simp [inv, lt, le, mul, Value.and, Value.or, h0, b0, ha, hn, h1]
        · have h1 : b ≤ a⁻¹ ↔ a * b ≤ 1 := by rw [← pos_le ha, mul_inv_cancel₀ ha.ne']
          have h2 : a ≤ 1 * b⁻¹ ↔ b * a ≤ 1 := by rw [← pos_le hb, cancel hb.ne']
          have key : b ≤ a⁻¹ ↔ a ≤ 1 * b⁻¹ := by rw [h1, h2, mul_comm]
          have hn : ¬ a < 0 := not_lt.mpr ha.le
          simp [inv, lt, le, mul, Value.and, Value.or, h0, b0, ha, hn, key]

theorem refines_real_inverse_lt_negative_bound (x y : Option ℝ)
    (hy : Refines (lt y (some (((0 : Int) : ℝ)))) (some true)) :
    Refines (lt (inv x) y) (and (lt x (some (((0 : Int) : ℝ)))) (lt (mul (some (((1 : Int) : ℝ))) (inv y)) x)) := by
  classical
  cases x with
  | none => intro v h; simp [inv, lt, le] at h
  | some a =>
    cases y with
    | none => intro v h; simp [inv, lt, le] at h
    | some b =>
      have hb := negative hy
      have b0 : b ≠ 0 := hb.ne
      by_cases h0 : a = 0
      · intro v h; simp [inv, lt, le, h0] at h
      · apply refines_of_eq
        rcases lt_or_gt_of_ne h0 with ha | ha
        · have h1 : a⁻¹ < b ↔ a * b < 1 := by rw [← neg_lt ha, mul_inv_cancel₀ ha.ne]
          have h2 : 1 * b⁻¹ < a ↔ b * a < 1 := by rw [← neg_lt hb, cancel hb.ne]
          have key : a⁻¹ < b ↔ 1 * b⁻¹ < a := by rw [h1, h2, mul_comm]
          have hn : ¬ 0 < a := not_lt.mpr ha.le
          simp [inv, lt, le, mul, Value.and, Value.or, h0, b0, ha, hn, key]
        · have hi : b < a⁻¹ := lt_trans hb (inv_pos.mpr ha)
          have h1 : ¬ a⁻¹ < b := not_lt.mpr (le_of_lt hi)
          have hn : ¬ a < 0 := not_lt.mpr ha.le
          simp [inv, lt, le, mul, Value.and, Value.or, h0, b0, ha, hn, h1]

theorem refines_real_inverse_le_negative_bound (x y : Option ℝ)
    (hy : Refines (lt y (some (((0 : Int) : ℝ)))) (some true)) :
    Refines (le (inv x) y) (and (lt x (some (((0 : Int) : ℝ)))) (le (mul (some (((1 : Int) : ℝ))) (inv y)) x)) := by
  classical
  cases x with
  | none => intro v h; simp [inv, lt, le] at h
  | some a =>
    cases y with
    | none => intro v h; simp [inv, lt, le] at h
    | some b =>
      have hb := negative hy
      have b0 : b ≠ 0 := hb.ne
      by_cases h0 : a = 0
      · intro v h; simp [inv, lt, le, h0] at h
      · apply refines_of_eq
        rcases lt_or_gt_of_ne h0 with ha | ha
        · have h1 : a⁻¹ ≤ b ↔ a * b ≤ 1 := by rw [← neg_le ha, mul_inv_cancel₀ ha.ne]
          have h2 : 1 * b⁻¹ ≤ a ↔ b * a ≤ 1 := by rw [← neg_le hb, cancel hb.ne]
          have key : a⁻¹ ≤ b ↔ 1 * b⁻¹ ≤ a := by rw [h1, h2, mul_comm]
          have hn : ¬ 0 < a := not_lt.mpr ha.le
          simp [inv, lt, le, mul, Value.and, Value.or, h0, b0, ha, hn, key]
        · have hi : b < a⁻¹ := lt_trans hb (inv_pos.mpr ha)
          have h1 : ¬ a⁻¹ ≤ b := not_le.mpr hi
          have hn : ¬ a < 0 := not_lt.mpr ha.le
          simp [inv, lt, le, mul, Value.and, Value.or, h0, b0, ha, hn, h1]

theorem refines_real_lt_inverse_negative_bound (x y : Option ℝ)
    (hy : Refines (lt y (some (((0 : Int) : ℝ)))) (some true)) :
    Refines (lt y (inv x)) (or (lt (some (((0 : Int) : ℝ))) x) (lt x (mul (some (((1 : Int) : ℝ))) (inv y)))) := by
  classical
  cases x with
  | none => intro v h; simp [inv, lt, le] at h
  | some a =>
    cases y with
    | none => intro v h; simp [inv, lt, le] at h
    | some b =>
      have hb := negative hy
      have b0 : b ≠ 0 := hb.ne
      by_cases h0 : a = 0
      · intro v h; simp [inv, lt, le, h0] at h
      · apply refines_of_eq
        rcases lt_or_gt_of_ne h0 with ha | ha
        · have h1 : b < a⁻¹ ↔ 1 < a * b := by rw [← neg_lt ha, mul_inv_cancel₀ ha.ne]
          have h2 : a < 1 * b⁻¹ ↔ 1 < b * a := by rw [← neg_lt hb, cancel hb.ne]
          have key : b < a⁻¹ ↔ a < 1 * b⁻¹ := by rw [h1, h2, mul_comm]
          have hn : ¬ 0 < a := not_lt.mpr ha.le
          simp [inv, lt, le, mul, Value.and, Value.or, h0, b0, ha, hn, key]
        · have hi : b < a⁻¹ := lt_trans hb (inv_pos.mpr ha)
          have h1 : b < a⁻¹ := hi
          have hn : ¬ a < 0 := not_lt.mpr ha.le
          simp [inv, lt, le, mul, Value.and, Value.or, h0, b0, ha, hn, h1]

theorem refines_real_le_inverse_negative_bound (x y : Option ℝ)
    (hy : Refines (lt y (some (((0 : Int) : ℝ)))) (some true)) :
    Refines (le y (inv x)) (or (lt (some (((0 : Int) : ℝ))) x) (le x (mul (some (((1 : Int) : ℝ))) (inv y)))) := by
  classical
  cases x with
  | none => intro v h; simp [inv, lt, le] at h
  | some a =>
    cases y with
    | none => intro v h; simp [inv, lt, le] at h
    | some b =>
      have hb := negative hy
      have b0 : b ≠ 0 := hb.ne
      by_cases h0 : a = 0
      · intro v h; simp [inv, lt, le, h0] at h
      · apply refines_of_eq
        rcases lt_or_gt_of_ne h0 with ha | ha
        · have h1 : b ≤ a⁻¹ ↔ 1 ≤ a * b := by rw [← neg_le ha, mul_inv_cancel₀ ha.ne]
          have h2 : a ≤ 1 * b⁻¹ ↔ 1 ≤ b * a := by rw [← neg_le hb, cancel hb.ne]
          have key : b ≤ a⁻¹ ↔ a ≤ 1 * b⁻¹ := by rw [h1, h2, mul_comm]
          have hn : ¬ 0 < a := not_lt.mpr ha.le
          simp [inv, lt, le, mul, Value.and, Value.or, h0, b0, ha, hn, key]
        · have hi : b < a⁻¹ := lt_trans hb (inv_pos.mpr ha)
          have h1 : b ≤ a⁻¹ := le_of_lt hi
          have hn : ¬ a < 0 := not_lt.mpr ha.le
          simp [inv, lt, le, mul, Value.and, Value.or, h0, b0, ha, hn, h1]

theorem refines_real_quotient_lt_bound (x y z : Option ℝ)
    (hx : Refines (lt (some (((0 : Int) : ℝ))) x) (some true))
    (hy : Refines (lt (some (((0 : Int) : ℝ))) y) (some true)) :
    Refines (lt (mul z (inv x)) y) (lt (mul z (inv y)) x) := by
  classical
  cases x with
  | none => intro v h; cases y <;> cases z <;> simp [inv, lt, le, mul] at h
  | some a =>
    cases y with
    | none => intro v h; cases z <;> simp [inv, lt, le, mul] at h
    | some b =>
      cases z with
      | none => intro v h; simp [inv, lt, le, mul] at h
      | some c =>
        have ha := positive hx
        have hb := positive hy
        have h0 : a ≠ 0 := ha.ne'
        have b0 : b ≠ 0 := hb.ne'
        apply refines_of_eq
        have h1 : c * a⁻¹ < b ↔ c < a * b := by rw [← pos_lt ha, cancel ha.ne']
        have h2 : c * b⁻¹ < a ↔ c < b * a := by rw [← pos_lt hb, cancel hb.ne']
        have key : c * a⁻¹ < b ↔ c * b⁻¹ < a := by rw [h1, h2, mul_comm]
        simp [inv, lt, le, mul, h0, b0, key]

theorem refines_real_quotient_le_bound (x y z : Option ℝ)
    (hx : Refines (lt (some (((0 : Int) : ℝ))) x) (some true))
    (hy : Refines (lt (some (((0 : Int) : ℝ))) y) (some true)) :
    Refines (le (mul z (inv x)) y) (le (mul z (inv y)) x) := by
  classical
  cases x with
  | none => intro v h; cases y <;> cases z <;> simp [inv, lt, le, mul] at h
  | some a =>
    cases y with
    | none => intro v h; cases z <;> simp [inv, lt, le, mul] at h
    | some b =>
      cases z with
      | none => intro v h; simp [inv, lt, le, mul] at h
      | some c =>
        have ha := positive hx
        have hb := positive hy
        have h0 : a ≠ 0 := ha.ne'
        have b0 : b ≠ 0 := hb.ne'
        apply refines_of_eq
        have h1 : c * a⁻¹ ≤ b ↔ c ≤ a * b := by rw [← pos_le ha, cancel ha.ne']
        have h2 : c * b⁻¹ ≤ a ↔ c ≤ b * a := by rw [← pos_le hb, cancel hb.ne']
        have key : c * a⁻¹ ≤ b ↔ c * b⁻¹ ≤ a := by rw [h1, h2, mul_comm]
        simp [inv, lt, le, mul, h0, b0, key]

theorem refines_real_lt_quotient_bound (x y z : Option ℝ)
    (hx : Refines (lt (some (((0 : Int) : ℝ))) x) (some true))
    (hy : Refines (lt (some (((0 : Int) : ℝ))) y) (some true)) :
    Refines (lt y (mul z (inv x))) (lt x (mul z (inv y))) := by
  classical
  cases x with
  | none => intro v h; cases y <;> cases z <;> simp [inv, lt, le, mul] at h
  | some a =>
    cases y with
    | none => intro v h; cases z <;> simp [inv, lt, le, mul] at h
    | some b =>
      cases z with
      | none => intro v h; simp [inv, lt, le, mul] at h
      | some c =>
        have ha := positive hx
        have hb := positive hy
        have h0 : a ≠ 0 := ha.ne'
        have b0 : b ≠ 0 := hb.ne'
        apply refines_of_eq
        have h1 : b < c * a⁻¹ ↔ a * b < c := by rw [← pos_lt ha, cancel ha.ne']
        have h2 : a < c * b⁻¹ ↔ b * a < c := by rw [← pos_lt hb, cancel hb.ne']
        have key : b < c * a⁻¹ ↔ a < c * b⁻¹ := by rw [h1, h2, mul_comm]
        simp [inv, lt, le, mul, h0, b0, key]

theorem refines_real_le_quotient_bound (x y z : Option ℝ)
    (hx : Refines (lt (some (((0 : Int) : ℝ))) x) (some true))
    (hy : Refines (lt (some (((0 : Int) : ℝ))) y) (some true)) :
    Refines (le y (mul z (inv x))) (le x (mul z (inv y))) := by
  classical
  cases x with
  | none => intro v h; cases y <;> cases z <;> simp [inv, lt, le, mul] at h
  | some a =>
    cases y with
    | none => intro v h; cases z <;> simp [inv, lt, le, mul] at h
    | some b =>
      cases z with
      | none => intro v h; simp [inv, lt, le, mul] at h
      | some c =>
        have ha := positive hx
        have hb := positive hy
        have h0 : a ≠ 0 := ha.ne'
        have b0 : b ≠ 0 := hb.ne'
        apply refines_of_eq
        have h1 : b ≤ c * a⁻¹ ↔ a * b ≤ c := by rw [← pos_le ha, cancel ha.ne']
        have h2 : a ≤ c * b⁻¹ ↔ b * a ≤ c := by rw [← pos_le hb, cancel hb.ne']
        have key : b ≤ c * a⁻¹ ↔ a ≤ c * b⁻¹ := by rw [h1, h2, mul_comm]
        simp [inv, lt, le, mul, h0, b0, key]

theorem refines_real_negative_quotient_lt_bound (x y z : Option ℝ)
    (hx : Refines (lt x (some (((0 : Int) : ℝ)))) (some true))
    (hy : Refines (lt (some (((0 : Int) : ℝ))) y) (some true)) :
    Refines (lt (mul z (inv x)) y) (lt x (mul z (inv y))) := by
  classical
  cases x with
  | none => intro v h; cases y <;> cases z <;> simp [inv, lt, le, mul] at h
  | some a =>
    cases y with
    | none => intro v h; cases z <;> simp [inv, lt, le, mul] at h
    | some b =>
      cases z with
      | none => intro v h; simp [inv, lt, le, mul] at h
      | some c =>
        have ha := negative hx
        have hb := positive hy
        have h0 : a ≠ 0 := ha.ne
        have b0 : b ≠ 0 := hb.ne'
        apply refines_of_eq
        have h1 : c * a⁻¹ < b ↔ a * b < c := by rw [← neg_lt ha, cancel ha.ne]
        have h2 : a < c * b⁻¹ ↔ b * a < c := by rw [← pos_lt hb, cancel hb.ne']
        have key : c * a⁻¹ < b ↔ a < c * b⁻¹ := by rw [h1, h2, mul_comm]
        simp [inv, lt, le, mul, h0, b0, key]

theorem refines_real_negative_quotient_le_bound (x y z : Option ℝ)
    (hx : Refines (lt x (some (((0 : Int) : ℝ)))) (some true))
    (hy : Refines (lt (some (((0 : Int) : ℝ))) y) (some true)) :
    Refines (le (mul z (inv x)) y) (le x (mul z (inv y))) := by
  classical
  cases x with
  | none => intro v h; cases y <;> cases z <;> simp [inv, lt, le, mul] at h
  | some a =>
    cases y with
    | none => intro v h; cases z <;> simp [inv, lt, le, mul] at h
    | some b =>
      cases z with
      | none => intro v h; simp [inv, lt, le, mul] at h
      | some c =>
        have ha := negative hx
        have hb := positive hy
        have h0 : a ≠ 0 := ha.ne
        have b0 : b ≠ 0 := hb.ne'
        apply refines_of_eq
        have h1 : c * a⁻¹ ≤ b ↔ a * b ≤ c := by rw [← neg_le ha, cancel ha.ne]
        have h2 : a ≤ c * b⁻¹ ↔ b * a ≤ c := by rw [← pos_le hb, cancel hb.ne']
        have key : c * a⁻¹ ≤ b ↔ a ≤ c * b⁻¹ := by rw [h1, h2, mul_comm]
        simp [inv, lt, le, mul, h0, b0, key]

theorem refines_real_negative_lt_quotient_bound (x y z : Option ℝ)
    (hx : Refines (lt x (some (((0 : Int) : ℝ)))) (some true))
    (hy : Refines (lt (some (((0 : Int) : ℝ))) y) (some true)) :
    Refines (lt y (mul z (inv x))) (lt (mul z (inv y)) x) := by
  classical
  cases x with
  | none => intro v h; cases y <;> cases z <;> simp [inv, lt, le, mul] at h
  | some a =>
    cases y with
    | none => intro v h; cases z <;> simp [inv, lt, le, mul] at h
    | some b =>
      cases z with
      | none => intro v h; simp [inv, lt, le, mul] at h
      | some c =>
        have ha := negative hx
        have hb := positive hy
        have h0 : a ≠ 0 := ha.ne
        have b0 : b ≠ 0 := hb.ne'
        apply refines_of_eq
        have h1 : b < c * a⁻¹ ↔ c < a * b := by rw [← neg_lt ha, cancel ha.ne]
        have h2 : c * b⁻¹ < a ↔ c < b * a := by rw [← pos_lt hb, cancel hb.ne']
        have key : b < c * a⁻¹ ↔ c * b⁻¹ < a := by rw [h1, h2, mul_comm]
        simp [inv, lt, le, mul, h0, b0, key]

theorem refines_real_negative_le_quotient_bound (x y z : Option ℝ)
    (hx : Refines (lt x (some (((0 : Int) : ℝ)))) (some true))
    (hy : Refines (lt (some (((0 : Int) : ℝ))) y) (some true)) :
    Refines (le y (mul z (inv x))) (le (mul z (inv y)) x) := by
  classical
  cases x with
  | none => intro v h; cases y <;> cases z <;> simp [inv, lt, le, mul] at h
  | some a =>
    cases y with
    | none => intro v h; cases z <;> simp [inv, lt, le, mul] at h
    | some b =>
      cases z with
      | none => intro v h; simp [inv, lt, le, mul] at h
      | some c =>
        have ha := negative hx
        have hb := positive hy
        have h0 : a ≠ 0 := ha.ne
        have b0 : b ≠ 0 := hb.ne'
        apply refines_of_eq
        have h1 : b ≤ c * a⁻¹ ↔ c ≤ a * b := by rw [← neg_le ha, cancel ha.ne]
        have h2 : c * b⁻¹ ≤ a ↔ c ≤ b * a := by rw [← pos_le hb, cancel hb.ne']
        have key : b ≤ c * a⁻¹ ↔ c * b⁻¹ ≤ a := by rw [h1, h2, mul_comm]
        simp [inv, lt, le, mul, h0, b0, key]

theorem refines_real_lt_inverse_scale_pos (x y z : Option ℝ)
    (hz : Refines (lt (some (((0 : Int) : ℝ))) z) (some true)) :
    Refines (lt y (mul z (inv x))) (lt (mul y (inv z)) (inv x)) := by
  classical
  cases x with
  | none => intro v h; cases y <;> cases z <;> simp [inv, lt, le, mul] at h
  | some a =>
    cases y with
    | none => intro v h; cases z <;> simp [inv, lt, le, mul] at h
    | some b =>
      cases z with
      | none => intro v h; simp [inv, lt, le, mul] at h
      | some c =>
        have hc := positive hz
        have c0 : c ≠ 0 := hc.ne'
        by_cases h0 : a = 0
        · intro v h; simp [inv, lt, le, mul, h0] at h
        · apply refines_of_eq
          have key : b < c * a⁻¹ ↔ b * c⁻¹ < a⁻¹ := by rw [← pos_lt hc (b * c⁻¹) a⁻¹, cancel c0]
          simp [inv, lt, le, mul, h0, c0, key]

theorem refines_real_le_inverse_scale_pos (x y z : Option ℝ)
    (hz : Refines (lt (some (((0 : Int) : ℝ))) z) (some true)) :
    Refines (le y (mul z (inv x))) (le (mul y (inv z)) (inv x)) := by
  classical
  cases x with
  | none => intro v h; cases y <;> cases z <;> simp [inv, lt, le, mul] at h
  | some a =>
    cases y with
    | none => intro v h; cases z <;> simp [inv, lt, le, mul] at h
    | some b =>
      cases z with
      | none => intro v h; simp [inv, lt, le, mul] at h
      | some c =>
        have hc := positive hz
        have c0 : c ≠ 0 := hc.ne'
        by_cases h0 : a = 0
        · intro v h; simp [inv, lt, le, mul, h0] at h
        · apply refines_of_eq
          have key : b ≤ c * a⁻¹ ↔ b * c⁻¹ ≤ a⁻¹ := by rw [← pos_le hc (b * c⁻¹) a⁻¹, cancel c0]
          simp [inv, lt, le, mul, h0, c0, key]

theorem refines_real_lt_inverse_scale_neg (x y z : Option ℝ)
    (hz : Refines (lt z (some (((0 : Int) : ℝ)))) (some true)) :
    Refines (lt y (mul z (inv x))) (lt (inv x) (mul y (inv z))) := by
  classical
  cases x with
  | none => intro v h; cases y <;> cases z <;> simp [inv, lt, le, mul] at h
  | some a =>
    cases y with
    | none => intro v h; cases z <;> simp [inv, lt, le, mul] at h
    | some b =>
      cases z with
      | none => intro v h; simp [inv, lt, le, mul] at h
      | some c =>
        have hc := negative hz
        have c0 : c ≠ 0 := hc.ne
        by_cases h0 : a = 0
        · intro v h; simp [inv, lt, le, mul, h0] at h
        · apply refines_of_eq
          have key : b < c * a⁻¹ ↔ a⁻¹ < b * c⁻¹ := by rw [← neg_lt hc (b * c⁻¹) a⁻¹, cancel c0]
          simp [inv, lt, le, mul, h0, c0, key]

theorem refines_real_le_inverse_scale_neg (x y z : Option ℝ)
    (hz : Refines (lt z (some (((0 : Int) : ℝ)))) (some true)) :
    Refines (le y (mul z (inv x))) (le (inv x) (mul y (inv z))) := by
  classical
  cases x with
  | none => intro v h; cases y <;> cases z <;> simp [inv, lt, le, mul] at h
  | some a =>
    cases y with
    | none => intro v h; cases z <;> simp [inv, lt, le, mul] at h
    | some b =>
      cases z with
      | none => intro v h; simp [inv, lt, le, mul] at h
      | some c =>
        have hc := negative hz
        have c0 : c ≠ 0 := hc.ne
        by_cases h0 : a = 0
        · intro v h; simp [inv, lt, le, mul, h0] at h
        · apply refines_of_eq
          have key : b ≤ c * a⁻¹ ↔ a⁻¹ ≤ b * c⁻¹ := by rw [← neg_le hc (b * c⁻¹) a⁻¹, cancel c0]
          simp [inv, lt, le, mul, h0, c0, key]

/-- Masks of a natural below a literal and from its successor on cover the
naturals once. -/
theorem refines_real_mask_natural_le_complement (v_x : Option ℕ) (v_a : Option ℕ)
    (v_b : Option ℕ) (v_v : Option ℝ)
    (hp0 : Value.Refines (Value.not (Functions.nonzeroZ.apply (Functions.addZ.apply (Functions.castNZ.apply v_b) (Functions.mulZ.apply (some ((-1) : ℤ)) (Functions.castNZ.apply (Functions.addN.apply v_a (some ((1) : ℕ)))))))) (some true))
    (hp1 : Value.Defined v_a) :
    Value.Refines (Value.add (Value.mask (Functions.leN.apply v_x v_a) v_v) (Value.mask (Functions.leN.apply v_b v_x) v_v)) v_v := by
  intro w hw
  cases v_x with
  | none => simp [Functions.leN, Function2.apply, Value.mask, Value.add] at hw
  | some x =>
  cases v_a with
  | none => simp [Functions.leN, Function2.apply, Value.mask, Value.add] at hw
  | some a =>
  cases v_b with
  | none => simp [Functions.leN, Function2.apply, Value.mask, Value.add] at hw
  | some b =>
  have hb : (b : ℤ) = (a : ℤ) + 1 := by
    have h := hp0 (!decide (((b : ℤ) + -1 * (((a + 1 : ℕ)) : ℤ)) ≠ 0)) (by
      simp [Functions.nonzeroZ, Functions.addZ, Functions.mulZ, Functions.castNZ, Functions.addN,
        Function1.apply, Function2.apply, Value.not])
    simp at h
    omega
  have hb' : b = a + 1 := by omega
  subst hb'
  by_cases hxa : x ≤ a
  · have h2 : ¬ (a + 1 ≤ x) := by omega
    cases v_v with
    | none => simp [Functions.leN, Function2.apply, Value.mask, hxa, h2, Value.add] at hw
    | some v => simp [Functions.leN, Function2.apply, Value.mask, hxa, h2, Value.add] at hw ⊢; exact hw
  · have h2 : a + 1 ≤ x := by omega
    cases v_v with
    | none => simp [Functions.leN, Function2.apply, Value.mask, hxa, h2, Value.add] at hw
    | some v => simp [Functions.leN, Function2.apply, Value.mask, hxa, h2, Value.add] at hw ⊢; exact hw

/-- Half a natural is an integer exactly where the natural is even. -/
theorem indexed_half_den_one (n : ℕ) : ((n : ℚ) * (2 : ℚ)⁻¹).den = 1 ↔ Even n := by
  constructor
  · intro h
    have h2 : ((((n : ℚ) * 2⁻¹).num : ℤ) : ℚ) = (n : ℚ) * 2⁻¹ := Rat.coe_int_num_of_den_eq_one h
    have h3 : ((n : ℤ) : ℚ) = ((2 * ((n : ℚ) * 2⁻¹).num : ℤ) : ℚ) := by push_cast; rw [h2]; ring
    have h4 : (n : ℤ) = 2 * ((n : ℚ) * 2⁻¹).num := by exact_mod_cast h3
    have h5 : Even (n : ℤ) := ⟨((n : ℚ) * 2⁻¹).num, by rw [h4]; ring⟩
    exact (Int.even_coe_nat n).mp h5
  · rintro ⟨k, rfl⟩
    push_cast
    have : ((k : ℚ) + k) * 2⁻¹ = ((k : ℤ) : ℚ) := by push_cast; ring
    rw [this]; exact Rat.den_intCast k

/-- A power of an integer is one exactly at the exponent zero, the base one,
or the base minus one at an even exponent. -/
theorem indexed_ZN_one_iff (x : ℤ) (n : ℕ) :
    x ^ n = 1 ↔ ((n : ℤ) = 0 ∨ x + -1 * 1 = 0 ∨ (x + -1 * -1 = 0 ∧ (((n : ℚ) * (2 / 1 : ℚ)⁻¹).den : ℤ) + -1 * 1 = 0)) := by
  rw [pow_eq_one_iff_cases]
  have h := indexed_half_den_one n
  have h2 : (2 / 1 : ℚ) = 2 := by norm_num
  rw [h2]
  constructor
  · rintro (h0 | h1 | ⟨hm, he⟩)
    · left; exact_mod_cast h0
    · right; left; omega
    · right; right; refine ⟨by omega, ?_⟩
      have := h.mpr he; omega
  · rintro (h0 | h1 | ⟨hm, he⟩)
    · left; exact_mod_cast h0
    · right; left; omega
    · right; right; refine ⟨by omega, h.mp (by omega)⟩

private theorem not_some_bool (a : Bool) : Value.not (some a) = some (!a) := rfl

/-- A power of an integer is not one exactly where it is none of the cases
of a power that is one: the generated rule `indexed_ZN_ne_one`, whose
cases the rule tactic does not find. -/
theorem refines_indexed_ZN_ne_one (v_x : Option (Ty.denote .integer)) (v_n : Option (Ty.denote .natural)) :
    Value.Refines (Functions.nonzeroZ.apply (Functions.addZ.apply (Functions.powZN.apply v_x v_n) (Functions.mulZ.apply (some ((-1) : ℤ)) (some ((1) : ℤ))))) (Value.not (Value.or (Value.or (Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply v_n))) (Value.not (Functions.nonzeroZ.apply (Functions.addZ.apply v_x (Functions.mulZ.apply (some ((-1) : ℤ)) (some ((1) : ℤ))))))) (Value.and (Value.not (Functions.nonzeroZ.apply (Functions.addZ.apply v_x (Functions.mulZ.apply (some ((-1) : ℤ)) (some ((-1) : ℤ)))))) (Value.not (Functions.nonzeroZ.apply (Functions.addZ.apply (Functions.castNZ.apply (Functions.denQ.apply (Functions.mulQ.apply (Functions.castZQ.apply (Functions.castNZ.apply v_n)) (Functions.invQ.apply (some (((2) : ℚ) / (1))))))) (Functions.mulZ.apply (some ((-1) : ℤ)) (some ((1) : ℤ))))))))) := by
  intro w hw
  cases v_x with
  | none => simp [Function1.apply, Function2.apply] at hw
  | some x =>
  cases v_n with
  | none => simp [Function1.apply, Function2.apply] at hw
  | some n =>
  have key := indexed_ZN_one_iff x n
  have hk : (x ^ n + -1 * 1 = 0) ↔ x ^ n = 1 := by constructor <;> intro h <;> linarith
  rw [← hk] at key
  have h2 : (2 / 1 : ℚ) ≠ 0 := by norm_num
  simp only [Functions.nonzeroZ, Functions.addZ, Functions.mulZ, Functions.powZN, Functions.castNZ, Functions.denQ,
    Functions.mulQ, Functions.castZQ, Functions.invQ, Function1.apply, Function2.apply, Option.bind,
    h2, ne_eq, not_false_eq_true, if_true, or_some, and_some, not_some_bool, Int.cast_natCast] at hw ⊢
  rw [← hw]
  congr 1
  simp only [Bool.not_or, Bool.not_and, Bool.not_not, decide_not, ← Bool.decide_or, ← Bool.decide_and]
  congr 1
  exact decide_eq_decide.mpr (by rw [key]; tauto)

end QSym.Value
