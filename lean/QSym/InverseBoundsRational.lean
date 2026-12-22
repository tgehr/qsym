import QSym.RefinementBase
import QSym.Functions

/-! The comparisons of the inverse of a rational with a number, and of a quotient
with a number, as comparisons of the rational itself, as `InverseBounds` reads
them for the reals: the embeddings of naturals and integers are read in ℚ, where
a geometric series whose ratio reads a natural meets them in its guard. -/
namespace QSym.Value

private theorem pos_lt {a : ℚ} (ha : 0 < a) (u v : ℚ) : a * u < a * v ↔ u < v :=
  mul_lt_mul_left ha
private theorem pos_le {a : ℚ} (ha : 0 < a) (u v : ℚ) : a * u ≤ a * v ↔ u ≤ v :=
  mul_le_mul_left ha
private theorem neg_lt {a : ℚ} (ha : a < 0) (u v : ℚ) : a * u < a * v ↔ v < u :=
  mul_lt_mul_left_of_neg ha
private theorem neg_le {a : ℚ} (ha : a < 0) (u v : ℚ) : a * u ≤ a * v ↔ v ≤ u :=
  mul_le_mul_left_of_neg ha
private theorem cancel {a : ℚ} (ha : a ≠ 0) (c : ℚ) : a * (c * a⁻¹) = c := by
  field_simp

private theorem positive {a : ℚ} (hx : Refines (Functions.ltQ.apply (some (((0) : ℚ) / (1))) (some a)) (some true)) :
    0 < a := by simpa [Refines, Function2.apply, Functions.ltQ] using hx

private theorem negative {a : ℚ} (hx : Refines (Functions.ltQ.apply (some a) (some (((0) : ℚ) / (1)))) (some true)) :
    a < 0 := by simpa [Refines, Function2.apply, Functions.ltQ] using hx

theorem refines_rational_inverse_lt_positive_bound (x y : Option ℚ)
    (hy : Refines (Functions.ltQ.apply (some (((0) : ℚ) / (1))) y) (some true)) :
    Refines (Functions.ltQ.apply (Functions.invQ.apply x) y) (Value.or (Functions.ltQ.apply x (some (((0) : ℚ) / (1)))) (Functions.ltQ.apply (Functions.mulQ.apply (some (((1) : ℚ) / (1))) (Functions.invQ.apply y)) x)) := by
  classical
  cases x with
  | none => intro v h; simp [Function1.apply, Function2.apply, Functions.invQ, Functions.ltQ, Functions.leQ, Functions.mulQ] at h
  | some a =>
    cases y with
    | none => intro v h; simp [Function1.apply, Function2.apply, Functions.invQ, Functions.ltQ, Functions.leQ, Functions.mulQ] at h
    | some b =>
      have hb := positive hy
      have b0 : b ≠ 0 := hb.ne'
      by_cases h0 : a = 0
      · intro v h; simp [Function1.apply, Function2.apply, Functions.invQ, Functions.ltQ, Functions.leQ, Functions.mulQ, h0] at h
      · apply refines_of_eq
        rcases lt_or_gt_of_ne h0 with ha | ha
        · have hi : a⁻¹ < b := lt_trans (inv_lt_zero.mpr ha) hb
          have h1 : a⁻¹ < b := hi
          have hn : ¬ 0 < a := not_lt.mpr ha.le
          simp [Function1.apply, Function2.apply, Functions.invQ, Functions.ltQ, Functions.leQ, Functions.mulQ, Value.and, Value.or, h0, b0, ha, hn, h1]
        · have h1 : a⁻¹ < b ↔ 1 < a * b := by rw [← pos_lt ha, mul_inv_cancel₀ ha.ne']
          have h2 : 1 * b⁻¹ < a ↔ 1 < b * a := by rw [← pos_lt hb, cancel hb.ne']
          have key : a⁻¹ < b ↔ 1 * b⁻¹ < a := by rw [h1, h2, mul_comm]
          have hn : ¬ a < 0 := not_lt.mpr ha.le
          simp [Function1.apply, Function2.apply, Functions.invQ, Functions.ltQ, Functions.leQ, Functions.mulQ, Value.and, Value.or, h0, b0, ha, hn, key]

theorem refines_rational_inverse_le_positive_bound (x y : Option ℚ)
    (hy : Refines (Functions.ltQ.apply (some (((0) : ℚ) / (1))) y) (some true)) :
    Refines (Functions.leQ.apply (Functions.invQ.apply x) y) (Value.or (Functions.ltQ.apply x (some (((0) : ℚ) / (1)))) (Functions.leQ.apply (Functions.mulQ.apply (some (((1) : ℚ) / (1))) (Functions.invQ.apply y)) x)) := by
  classical
  cases x with
  | none => intro v h; simp [Function1.apply, Function2.apply, Functions.invQ, Functions.ltQ, Functions.leQ, Functions.mulQ] at h
  | some a =>
    cases y with
    | none => intro v h; simp [Function1.apply, Function2.apply, Functions.invQ, Functions.ltQ, Functions.leQ, Functions.mulQ] at h
    | some b =>
      have hb := positive hy
      have b0 : b ≠ 0 := hb.ne'
      by_cases h0 : a = 0
      · intro v h; simp [Function1.apply, Function2.apply, Functions.invQ, Functions.ltQ, Functions.leQ, Functions.mulQ, h0] at h
      · apply refines_of_eq
        rcases lt_or_gt_of_ne h0 with ha | ha
        · have hi : a⁻¹ < b := lt_trans (inv_lt_zero.mpr ha) hb
          have h1 : a⁻¹ ≤ b := le_of_lt hi
          have hn : ¬ 0 < a := not_lt.mpr ha.le
          simp [Function1.apply, Function2.apply, Functions.invQ, Functions.ltQ, Functions.leQ, Functions.mulQ, Value.and, Value.or, h0, b0, ha, hn, h1]
        · have h1 : a⁻¹ ≤ b ↔ 1 ≤ a * b := by rw [← pos_le ha, mul_inv_cancel₀ ha.ne']
          have h2 : 1 * b⁻¹ ≤ a ↔ 1 ≤ b * a := by rw [← pos_le hb, cancel hb.ne']
          have key : a⁻¹ ≤ b ↔ 1 * b⁻¹ ≤ a := by rw [h1, h2, mul_comm]
          have hn : ¬ a < 0 := not_lt.mpr ha.le
          simp [Function1.apply, Function2.apply, Functions.invQ, Functions.ltQ, Functions.leQ, Functions.mulQ, Value.and, Value.or, h0, b0, ha, hn, key]

theorem refines_rational_lt_inverse_positive_bound (x y : Option ℚ)
    (hy : Refines (Functions.ltQ.apply (some (((0) : ℚ) / (1))) y) (some true)) :
    Refines (Functions.ltQ.apply y (Functions.invQ.apply x)) (Value.and (Functions.ltQ.apply (some (((0) : ℚ) / (1))) x) (Functions.ltQ.apply x (Functions.mulQ.apply (some (((1) : ℚ) / (1))) (Functions.invQ.apply y)))) := by
  classical
  cases x with
  | none => intro v h; simp [Function1.apply, Function2.apply, Functions.invQ, Functions.ltQ, Functions.leQ, Functions.mulQ] at h
  | some a =>
    cases y with
    | none => intro v h; simp [Function1.apply, Function2.apply, Functions.invQ, Functions.ltQ, Functions.leQ, Functions.mulQ] at h
    | some b =>
      have hb := positive hy
      have b0 : b ≠ 0 := hb.ne'
      by_cases h0 : a = 0
      · intro v h; simp [Function1.apply, Function2.apply, Functions.invQ, Functions.ltQ, Functions.leQ, Functions.mulQ, h0] at h
      · apply refines_of_eq
        rcases lt_or_gt_of_ne h0 with ha | ha
        · have hi : a⁻¹ < b := lt_trans (inv_lt_zero.mpr ha) hb
          have h1 : ¬ b < a⁻¹ := not_lt.mpr (le_of_lt hi)
          have hn : ¬ 0 < a := not_lt.mpr ha.le
          simp [Function1.apply, Function2.apply, Functions.invQ, Functions.ltQ, Functions.leQ, Functions.mulQ, Value.and, Value.or, h0, b0, ha, hn, h1]
        · have h1 : b < a⁻¹ ↔ a * b < 1 := by rw [← pos_lt ha, mul_inv_cancel₀ ha.ne']
          have h2 : a < 1 * b⁻¹ ↔ b * a < 1 := by rw [← pos_lt hb, cancel hb.ne']
          have key : b < a⁻¹ ↔ a < 1 * b⁻¹ := by rw [h1, h2, mul_comm]
          have hn : ¬ a < 0 := not_lt.mpr ha.le
          simp [Function1.apply, Function2.apply, Functions.invQ, Functions.ltQ, Functions.leQ, Functions.mulQ, Value.and, Value.or, h0, b0, ha, hn, key]

theorem refines_rational_le_inverse_positive_bound (x y : Option ℚ)
    (hy : Refines (Functions.ltQ.apply (some (((0) : ℚ) / (1))) y) (some true)) :
    Refines (Functions.leQ.apply y (Functions.invQ.apply x)) (Value.and (Functions.ltQ.apply (some (((0) : ℚ) / (1))) x) (Functions.leQ.apply x (Functions.mulQ.apply (some (((1) : ℚ) / (1))) (Functions.invQ.apply y)))) := by
  classical
  cases x with
  | none => intro v h; simp [Function1.apply, Function2.apply, Functions.invQ, Functions.ltQ, Functions.leQ, Functions.mulQ] at h
  | some a =>
    cases y with
    | none => intro v h; simp [Function1.apply, Function2.apply, Functions.invQ, Functions.ltQ, Functions.leQ, Functions.mulQ] at h
    | some b =>
      have hb := positive hy
      have b0 : b ≠ 0 := hb.ne'
      by_cases h0 : a = 0
      · intro v h; simp [Function1.apply, Function2.apply, Functions.invQ, Functions.ltQ, Functions.leQ, Functions.mulQ, h0] at h
      · apply refines_of_eq
        rcases lt_or_gt_of_ne h0 with ha | ha
        · have hi : a⁻¹ < b := lt_trans (inv_lt_zero.mpr ha) hb
          have h1 : ¬ b ≤ a⁻¹ := not_le.mpr hi
          have hn : ¬ 0 < a := not_lt.mpr ha.le
          simp [Function1.apply, Function2.apply, Functions.invQ, Functions.ltQ, Functions.leQ, Functions.mulQ, Value.and, Value.or, h0, b0, ha, hn, h1]
        · have h1 : b ≤ a⁻¹ ↔ a * b ≤ 1 := by rw [← pos_le ha, mul_inv_cancel₀ ha.ne']
          have h2 : a ≤ 1 * b⁻¹ ↔ b * a ≤ 1 := by rw [← pos_le hb, cancel hb.ne']
          have key : b ≤ a⁻¹ ↔ a ≤ 1 * b⁻¹ := by rw [h1, h2, mul_comm]
          have hn : ¬ a < 0 := not_lt.mpr ha.le
          simp [Function1.apply, Function2.apply, Functions.invQ, Functions.ltQ, Functions.leQ, Functions.mulQ, Value.and, Value.or, h0, b0, ha, hn, key]

theorem refines_rational_inverse_lt_negative_bound (x y : Option ℚ)
    (hy : Refines (Functions.ltQ.apply y (some (((0) : ℚ) / (1)))) (some true)) :
    Refines (Functions.ltQ.apply (Functions.invQ.apply x) y) (Value.and (Functions.ltQ.apply x (some (((0) : ℚ) / (1)))) (Functions.ltQ.apply (Functions.mulQ.apply (some (((1) : ℚ) / (1))) (Functions.invQ.apply y)) x)) := by
  classical
  cases x with
  | none => intro v h; simp [Function1.apply, Function2.apply, Functions.invQ, Functions.ltQ, Functions.leQ, Functions.mulQ] at h
  | some a =>
    cases y with
    | none => intro v h; simp [Function1.apply, Function2.apply, Functions.invQ, Functions.ltQ, Functions.leQ, Functions.mulQ] at h
    | some b =>
      have hb := negative hy
      have b0 : b ≠ 0 := hb.ne
      by_cases h0 : a = 0
      · intro v h; simp [Function1.apply, Function2.apply, Functions.invQ, Functions.ltQ, Functions.leQ, Functions.mulQ, h0] at h
      · apply refines_of_eq
        rcases lt_or_gt_of_ne h0 with ha | ha
        · have h1 : a⁻¹ < b ↔ a * b < 1 := by rw [← neg_lt ha, mul_inv_cancel₀ ha.ne]
          have h2 : 1 * b⁻¹ < a ↔ b * a < 1 := by rw [← neg_lt hb, cancel hb.ne]
          have key : a⁻¹ < b ↔ 1 * b⁻¹ < a := by rw [h1, h2, mul_comm]
          have hn : ¬ 0 < a := not_lt.mpr ha.le
          simp [Function1.apply, Function2.apply, Functions.invQ, Functions.ltQ, Functions.leQ, Functions.mulQ, Value.and, Value.or, h0, b0, ha, hn, key]
        · have hi : b < a⁻¹ := lt_trans hb (inv_pos.mpr ha)
          have h1 : ¬ a⁻¹ < b := not_lt.mpr (le_of_lt hi)
          have hn : ¬ a < 0 := not_lt.mpr ha.le
          simp [Function1.apply, Function2.apply, Functions.invQ, Functions.ltQ, Functions.leQ, Functions.mulQ, Value.and, Value.or, h0, b0, ha, hn, h1]

theorem refines_rational_inverse_le_negative_bound (x y : Option ℚ)
    (hy : Refines (Functions.ltQ.apply y (some (((0) : ℚ) / (1)))) (some true)) :
    Refines (Functions.leQ.apply (Functions.invQ.apply x) y) (Value.and (Functions.ltQ.apply x (some (((0) : ℚ) / (1)))) (Functions.leQ.apply (Functions.mulQ.apply (some (((1) : ℚ) / (1))) (Functions.invQ.apply y)) x)) := by
  classical
  cases x with
  | none => intro v h; simp [Function1.apply, Function2.apply, Functions.invQ, Functions.ltQ, Functions.leQ, Functions.mulQ] at h
  | some a =>
    cases y with
    | none => intro v h; simp [Function1.apply, Function2.apply, Functions.invQ, Functions.ltQ, Functions.leQ, Functions.mulQ] at h
    | some b =>
      have hb := negative hy
      have b0 : b ≠ 0 := hb.ne
      by_cases h0 : a = 0
      · intro v h; simp [Function1.apply, Function2.apply, Functions.invQ, Functions.ltQ, Functions.leQ, Functions.mulQ, h0] at h
      · apply refines_of_eq
        rcases lt_or_gt_of_ne h0 with ha | ha
        · have h1 : a⁻¹ ≤ b ↔ a * b ≤ 1 := by rw [← neg_le ha, mul_inv_cancel₀ ha.ne]
          have h2 : 1 * b⁻¹ ≤ a ↔ b * a ≤ 1 := by rw [← neg_le hb, cancel hb.ne]
          have key : a⁻¹ ≤ b ↔ 1 * b⁻¹ ≤ a := by rw [h1, h2, mul_comm]
          have hn : ¬ 0 < a := not_lt.mpr ha.le
          simp [Function1.apply, Function2.apply, Functions.invQ, Functions.ltQ, Functions.leQ, Functions.mulQ, Value.and, Value.or, h0, b0, ha, hn, key]
        · have hi : b < a⁻¹ := lt_trans hb (inv_pos.mpr ha)
          have h1 : ¬ a⁻¹ ≤ b := not_le.mpr hi
          have hn : ¬ a < 0 := not_lt.mpr ha.le
          simp [Function1.apply, Function2.apply, Functions.invQ, Functions.ltQ, Functions.leQ, Functions.mulQ, Value.and, Value.or, h0, b0, ha, hn, h1]

theorem refines_rational_lt_inverse_negative_bound (x y : Option ℚ)
    (hy : Refines (Functions.ltQ.apply y (some (((0) : ℚ) / (1)))) (some true)) :
    Refines (Functions.ltQ.apply y (Functions.invQ.apply x)) (Value.or (Functions.ltQ.apply (some (((0) : ℚ) / (1))) x) (Functions.ltQ.apply x (Functions.mulQ.apply (some (((1) : ℚ) / (1))) (Functions.invQ.apply y)))) := by
  classical
  cases x with
  | none => intro v h; simp [Function1.apply, Function2.apply, Functions.invQ, Functions.ltQ, Functions.leQ, Functions.mulQ] at h
  | some a =>
    cases y with
    | none => intro v h; simp [Function1.apply, Function2.apply, Functions.invQ, Functions.ltQ, Functions.leQ, Functions.mulQ] at h
    | some b =>
      have hb := negative hy
      have b0 : b ≠ 0 := hb.ne
      by_cases h0 : a = 0
      · intro v h; simp [Function1.apply, Function2.apply, Functions.invQ, Functions.ltQ, Functions.leQ, Functions.mulQ, h0] at h
      · apply refines_of_eq
        rcases lt_or_gt_of_ne h0 with ha | ha
        · have h1 : b < a⁻¹ ↔ 1 < a * b := by rw [← neg_lt ha, mul_inv_cancel₀ ha.ne]
          have h2 : a < 1 * b⁻¹ ↔ 1 < b * a := by rw [← neg_lt hb, cancel hb.ne]
          have key : b < a⁻¹ ↔ a < 1 * b⁻¹ := by rw [h1, h2, mul_comm]
          have hn : ¬ 0 < a := not_lt.mpr ha.le
          simp [Function1.apply, Function2.apply, Functions.invQ, Functions.ltQ, Functions.leQ, Functions.mulQ, Value.and, Value.or, h0, b0, ha, hn, key]
        · have hi : b < a⁻¹ := lt_trans hb (inv_pos.mpr ha)
          have h1 : b < a⁻¹ := hi
          have hn : ¬ a < 0 := not_lt.mpr ha.le
          simp [Function1.apply, Function2.apply, Functions.invQ, Functions.ltQ, Functions.leQ, Functions.mulQ, Value.and, Value.or, h0, b0, ha, hn, h1]

theorem refines_rational_le_inverse_negative_bound (x y : Option ℚ)
    (hy : Refines (Functions.ltQ.apply y (some (((0) : ℚ) / (1)))) (some true)) :
    Refines (Functions.leQ.apply y (Functions.invQ.apply x)) (Value.or (Functions.ltQ.apply (some (((0) : ℚ) / (1))) x) (Functions.leQ.apply x (Functions.mulQ.apply (some (((1) : ℚ) / (1))) (Functions.invQ.apply y)))) := by
  classical
  cases x with
  | none => intro v h; simp [Function1.apply, Function2.apply, Functions.invQ, Functions.ltQ, Functions.leQ, Functions.mulQ] at h
  | some a =>
    cases y with
    | none => intro v h; simp [Function1.apply, Function2.apply, Functions.invQ, Functions.ltQ, Functions.leQ, Functions.mulQ] at h
    | some b =>
      have hb := negative hy
      have b0 : b ≠ 0 := hb.ne
      by_cases h0 : a = 0
      · intro v h; simp [Function1.apply, Function2.apply, Functions.invQ, Functions.ltQ, Functions.leQ, Functions.mulQ, h0] at h
      · apply refines_of_eq
        rcases lt_or_gt_of_ne h0 with ha | ha
        · have h1 : b ≤ a⁻¹ ↔ 1 ≤ a * b := by rw [← neg_le ha, mul_inv_cancel₀ ha.ne]
          have h2 : a ≤ 1 * b⁻¹ ↔ 1 ≤ b * a := by rw [← neg_le hb, cancel hb.ne]
          have key : b ≤ a⁻¹ ↔ a ≤ 1 * b⁻¹ := by rw [h1, h2, mul_comm]
          have hn : ¬ 0 < a := not_lt.mpr ha.le
          simp [Function1.apply, Function2.apply, Functions.invQ, Functions.ltQ, Functions.leQ, Functions.mulQ, Value.and, Value.or, h0, b0, ha, hn, key]
        · have hi : b < a⁻¹ := lt_trans hb (inv_pos.mpr ha)
          have h1 : b ≤ a⁻¹ := le_of_lt hi
          have hn : ¬ a < 0 := not_lt.mpr ha.le
          simp [Function1.apply, Function2.apply, Functions.invQ, Functions.ltQ, Functions.leQ, Functions.mulQ, Value.and, Value.or, h0, b0, ha, hn, h1]

theorem refines_rational_quotient_lt_bound (x y z : Option ℚ)
    (hx : Refines (Functions.ltQ.apply (some (((0) : ℚ) / (1))) x) (some true))
    (hy : Refines (Functions.ltQ.apply (some (((0) : ℚ) / (1))) y) (some true)) :
    Refines (Functions.ltQ.apply (Functions.mulQ.apply z (Functions.invQ.apply x)) y) (Functions.ltQ.apply (Functions.mulQ.apply z (Functions.invQ.apply y)) x) := by
  classical
  cases x with
  | none => intro v h; cases y <;> cases z <;> simp [Function1.apply, Function2.apply, Functions.invQ, Functions.ltQ, Functions.leQ, Functions.mulQ, mul] at h
  | some a =>
    cases y with
    | none => intro v h; cases z <;> simp [Function1.apply, Function2.apply, Functions.invQ, Functions.ltQ, Functions.leQ, Functions.mulQ, mul] at h
    | some b =>
      cases z with
      | none => intro v h; simp [Function1.apply, Function2.apply, Functions.invQ, Functions.ltQ, Functions.leQ, Functions.mulQ, mul] at h
      | some c =>
        have ha := positive hx
        have hb := positive hy
        have h0 : a ≠ 0 := ha.ne'
        have b0 : b ≠ 0 := hb.ne'
        apply refines_of_eq
        have h1 : c * a⁻¹ < b ↔ c < a * b := by rw [← pos_lt ha, cancel ha.ne']
        have h2 : c * b⁻¹ < a ↔ c < b * a := by rw [← pos_lt hb, cancel hb.ne']
        have key : c * a⁻¹ < b ↔ c * b⁻¹ < a := by rw [h1, h2, mul_comm]
        simp [Function1.apply, Function2.apply, Functions.invQ, Functions.ltQ, Functions.leQ, Functions.mulQ, mul, h0, b0, key]

theorem refines_rational_quotient_le_bound (x y z : Option ℚ)
    (hx : Refines (Functions.ltQ.apply (some (((0) : ℚ) / (1))) x) (some true))
    (hy : Refines (Functions.ltQ.apply (some (((0) : ℚ) / (1))) y) (some true)) :
    Refines (Functions.leQ.apply (Functions.mulQ.apply z (Functions.invQ.apply x)) y) (Functions.leQ.apply (Functions.mulQ.apply z (Functions.invQ.apply y)) x) := by
  classical
  cases x with
  | none => intro v h; cases y <;> cases z <;> simp [Function1.apply, Function2.apply, Functions.invQ, Functions.ltQ, Functions.leQ, Functions.mulQ, mul] at h
  | some a =>
    cases y with
    | none => intro v h; cases z <;> simp [Function1.apply, Function2.apply, Functions.invQ, Functions.ltQ, Functions.leQ, Functions.mulQ, mul] at h
    | some b =>
      cases z with
      | none => intro v h; simp [Function1.apply, Function2.apply, Functions.invQ, Functions.ltQ, Functions.leQ, Functions.mulQ, mul] at h
      | some c =>
        have ha := positive hx
        have hb := positive hy
        have h0 : a ≠ 0 := ha.ne'
        have b0 : b ≠ 0 := hb.ne'
        apply refines_of_eq
        have h1 : c * a⁻¹ ≤ b ↔ c ≤ a * b := by rw [← pos_le ha, cancel ha.ne']
        have h2 : c * b⁻¹ ≤ a ↔ c ≤ b * a := by rw [← pos_le hb, cancel hb.ne']
        have key : c * a⁻¹ ≤ b ↔ c * b⁻¹ ≤ a := by rw [h1, h2, mul_comm]
        simp [Function1.apply, Function2.apply, Functions.invQ, Functions.ltQ, Functions.leQ, Functions.mulQ, mul, h0, b0, key]

theorem refines_rational_lt_quotient_bound (x y z : Option ℚ)
    (hx : Refines (Functions.ltQ.apply (some (((0) : ℚ) / (1))) x) (some true))
    (hy : Refines (Functions.ltQ.apply (some (((0) : ℚ) / (1))) y) (some true)) :
    Refines (Functions.ltQ.apply y (Functions.mulQ.apply z (Functions.invQ.apply x))) (Functions.ltQ.apply x (Functions.mulQ.apply z (Functions.invQ.apply y))) := by
  classical
  cases x with
  | none => intro v h; cases y <;> cases z <;> simp [Function1.apply, Function2.apply, Functions.invQ, Functions.ltQ, Functions.leQ, Functions.mulQ, mul] at h
  | some a =>
    cases y with
    | none => intro v h; cases z <;> simp [Function1.apply, Function2.apply, Functions.invQ, Functions.ltQ, Functions.leQ, Functions.mulQ, mul] at h
    | some b =>
      cases z with
      | none => intro v h; simp [Function1.apply, Function2.apply, Functions.invQ, Functions.ltQ, Functions.leQ, Functions.mulQ, mul] at h
      | some c =>
        have ha := positive hx
        have hb := positive hy
        have h0 : a ≠ 0 := ha.ne'
        have b0 : b ≠ 0 := hb.ne'
        apply refines_of_eq
        have h1 : b < c * a⁻¹ ↔ a * b < c := by rw [← pos_lt ha, cancel ha.ne']
        have h2 : a < c * b⁻¹ ↔ b * a < c := by rw [← pos_lt hb, cancel hb.ne']
        have key : b < c * a⁻¹ ↔ a < c * b⁻¹ := by rw [h1, h2, mul_comm]
        simp [Function1.apply, Function2.apply, Functions.invQ, Functions.ltQ, Functions.leQ, Functions.mulQ, mul, h0, b0, key]

theorem refines_rational_le_quotient_bound (x y z : Option ℚ)
    (hx : Refines (Functions.ltQ.apply (some (((0) : ℚ) / (1))) x) (some true))
    (hy : Refines (Functions.ltQ.apply (some (((0) : ℚ) / (1))) y) (some true)) :
    Refines (Functions.leQ.apply y (Functions.mulQ.apply z (Functions.invQ.apply x))) (Functions.leQ.apply x (Functions.mulQ.apply z (Functions.invQ.apply y))) := by
  classical
  cases x with
  | none => intro v h; cases y <;> cases z <;> simp [Function1.apply, Function2.apply, Functions.invQ, Functions.ltQ, Functions.leQ, Functions.mulQ, mul] at h
  | some a =>
    cases y with
    | none => intro v h; cases z <;> simp [Function1.apply, Function2.apply, Functions.invQ, Functions.ltQ, Functions.leQ, Functions.mulQ, mul] at h
    | some b =>
      cases z with
      | none => intro v h; simp [Function1.apply, Function2.apply, Functions.invQ, Functions.ltQ, Functions.leQ, Functions.mulQ, mul] at h
      | some c =>
        have ha := positive hx
        have hb := positive hy
        have h0 : a ≠ 0 := ha.ne'
        have b0 : b ≠ 0 := hb.ne'
        apply refines_of_eq
        have h1 : b ≤ c * a⁻¹ ↔ a * b ≤ c := by rw [← pos_le ha, cancel ha.ne']
        have h2 : a ≤ c * b⁻¹ ↔ b * a ≤ c := by rw [← pos_le hb, cancel hb.ne']
        have key : b ≤ c * a⁻¹ ↔ a ≤ c * b⁻¹ := by rw [h1, h2, mul_comm]
        simp [Function1.apply, Function2.apply, Functions.invQ, Functions.ltQ, Functions.leQ, Functions.mulQ, mul, h0, b0, key]

end QSym.Value
