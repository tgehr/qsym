import QSym.DistributionInterval

/-! A comparison of a quotient with a term, `ζ·w⁻¹ ≤ r`, solved for what
is under the inverse.

Where the denominator `w` is positive the comparison is `ζ ≤ r·w`, and
where it is negative it is `r·w ≤ ζ`: the product with the denominator on
both sides, which turns the comparison round for a negative one. So the
comparison is the disjunction of the two cases, each under the sign of
the inverse, `0 < w⁻¹` and `w⁻¹ < 0`, and not under that of the
denominator. A conjunction and a disjunction are evaluated from the left:
where the denominator is zero or missing, and the quotient with it, the
first sign is missing and the disjunction with it, as the comparison is.
So this is an equation for every value and every definedness pattern. -/
noncomputable section
namespace QSym.Distribution.StepSource

/-- A quotient by `w` as it is written: the term in front of the inverse
or behind it, or the inverse alone, which is the quotient of one. -/
inductive Quotient (w : Option ℝ) : Option ℝ → Option ℝ → Prop
  | left (ζ : Option ℝ) : Quotient w ζ (Value.mul ζ (Value.inv w))
  | right (ζ : Option ℝ) : Quotient w ζ (Value.mul (Value.inv w) ζ)
  | bare {ζ : Option ℝ} (h : ζ = some (Numeric.denote (s := .real) (1 : ℚ))) :
      Quotient w ζ (Value.inv w)

private theorem inv_none : Value.inv (none : Option ℝ) = none := rfl
private theorem inv_zero : Value.inv (some (0 : ℝ)) = none := by simp [Value.inv]
private theorem inv_real {x : ℝ} (hx : x ≠ 0) : Value.inv (some x) = some x⁻¹ := by simp [Value.inv, hx]
private theorem lt_real (a b : ℝ) : Value.lt (some a) (some b) = some (decide (a < b)) := rfl
private theorem compare_none_left (s : Bool) (b : Option ℝ) : compare s none b = none := by
  cases s <;> rfl
private theorem compare_none_right (s : Bool) (a : Option ℝ) : compare s a none = none := by
  cases s <;> cases a <;> rfl

private def holds (s : Bool) (a b : ℝ) : Prop := if s = true then a < b else a ≤ b
private instance (s : Bool) (a b : ℝ) : Decidable (holds s a b) := by unfold holds; infer_instance
private theorem compare_real (s : Bool) (a b : ℝ) :
    compare s (some a) (some b) = some (decide (holds s a b)) := by
  cases s <;> simp [compare, Value.lt, Value.le, holds]

/-- The quotient with the inverse that exists. -/
private theorem quotient_real {x : ℝ} {ζ q : Option ℝ} (hq : Quotient (some x) ζ q) (hx : x ≠ 0) :
    q = Value.mul ζ (some x⁻¹) := by
  cases hq with
  | left => rw [inv_real hx]
  | right => rw [inv_real hx]; cases ζ <;> simp [Value.mul, mul_comm]
  | bare h => subst h; rw [inv_real hx]; simp [Value.mul, Numeric.denote]

/-- The quotient where the inverse is missing. -/
private theorem quotient_none {w ζ q : Option ℝ} (hq : Quotient w ζ q) (hw : Value.inv w = none) :
    q = none := by
  cases hq with
  | left => rw [hw]; cases ζ <;> rfl
  | right => rw [hw]; rfl
  | bare h => exact hw

private theorem holds_pos (s : Bool) {x : ℝ} (hx : 0 < x) (c ρ : ℝ) :
    holds s (c * x⁻¹) ρ ↔ holds s c (ρ * x) := by
  cases s
  · show c * x⁻¹ ≤ ρ ↔ c ≤ ρ * x
    rw [← div_eq_mul_inv, div_le_iff₀ hx]
  · show c * x⁻¹ < ρ ↔ c < ρ * x
    rw [← div_eq_mul_inv, div_lt_iff₀ hx]

private theorem holds_neg (s : Bool) {x : ℝ} (hx : x < 0) (c ρ : ℝ) :
    holds s (c * x⁻¹) ρ ↔ holds s (ρ * x) c := by
  cases s
  · show c * x⁻¹ ≤ ρ ↔ ρ * x ≤ c
    rw [← div_eq_mul_inv, div_le_iff_of_neg hx]
  · show c * x⁻¹ < ρ ↔ ρ * x < c
    rw [← div_eq_mul_inv, div_lt_iff_of_neg hx]

private theorem holds_pos' (s : Bool) {x : ℝ} (hx : 0 < x) (c ρ : ℝ) :
    holds s ρ (c * x⁻¹) ↔ holds s (ρ * x) c := by
  cases s
  · show ρ ≤ c * x⁻¹ ↔ ρ * x ≤ c
    rw [← div_eq_mul_inv, le_div_iff₀ hx]
  · show ρ < c * x⁻¹ ↔ ρ * x < c
    rw [← div_eq_mul_inv, lt_div_iff₀ hx]

private theorem holds_neg' (s : Bool) {x : ℝ} (hx : x < 0) (c ρ : ℝ) :
    holds s ρ (c * x⁻¹) ↔ holds s c (ρ * x) := by
  cases s
  · show ρ ≤ c * x⁻¹ ↔ c ≤ ρ * x
    rw [← div_eq_mul_inv, le_div_iff_of_neg hx]
  · show ρ < c * x⁻¹ ↔ c < ρ * x
    rw [← div_eq_mul_inv, lt_div_iff_of_neg hx]

/-- The cases of a comparison that has a quotient by `w` on one side:
`pos` where `w` is positive and `neg` where it is negative, each the
comparison of the products with `w`. -/
private theorem cases_of {c pos neg : Option Bool} {z w : Option ℝ}
    (hz : z = some (Numeric.denote (s := .real) (0 : ℚ)))
    (h0 : Value.inv w = none → c = none)
    (hp : ∀ x : ℝ, w = some x → 0 < x → c = pos) (hn : ∀ x : ℝ, w = some x → x < 0 → c = neg) :
    c = Value.or (Value.and (Value.lt z (Value.inv w)) pos)
      (Value.and (Value.lt (Value.inv w) z) neg) := by
  subst hz
  have hzero : (Numeric.denote (s := .real) (0 : ℚ)) = (0 : ℝ) := by simp [Numeric.denote]
  rw [hzero]
  rcases w with _ | x
  · rw [h0 inv_none, inv_none]
    rfl
  by_cases h : x = 0
  · subst h
    rw [h0 inv_zero, inv_zero]
    rfl
  rw [inv_real h, lt_real, lt_real]
  rcases lt_or_gt_of_ne h with hx | hx
  · rw [hn x rfl hx, decide_eq_false (not_lt.2 (inv_lt_zero.2 hx).le), decide_eq_true (inv_lt_zero.2 hx)]
    rfl
  · rw [hp x rfl hx, decide_eq_true (inv_pos.2 hx), decide_eq_false (not_lt.2 (inv_pos.2 hx).le)]
    rcases pos with _ | _ | _ <;> rfl

/-- A comparison with a quotient on its left: the comparison of the
products with the denominator, in its order where the denominator is
positive and in the other order where it is negative. -/
theorem solve_quotient_left (σ : Bool) {ζ q z : Option ℝ} (r : Option ℝ) {w : Option ℝ}
    (hq : Quotient w ζ q) (hz : z = some (Numeric.denote (s := .real) (0 : ℚ))) :
    compare σ q r =
      Value.or (Value.and (Value.lt z (Value.inv w)) (compare σ ζ (Value.mul r w)))
        (Value.and (Value.lt (Value.inv w) z) (compare σ (Value.mul r w) ζ)) := by
  apply cases_of hz
  · intro h; rw [quotient_none hq h, compare_none_left]
  · intro x hw hx
    subst hw
    rw [quotient_real hq hx.ne']
    rcases ζ with _ | c
    · rw [show Value.mul (none : Option ℝ) (some x⁻¹) = none from rfl, compare_none_left, compare_none_left]
    rcases r with _ | ρ
    · rw [show Value.mul (none : Option ℝ) (some x) = none from rfl, compare_none_right, compare_none_right]
    show compare σ (some (c * x⁻¹)) (some ρ) = compare σ (some c) (some (ρ * x))
    rw [compare_real, compare_real, decide_eq_decide.2 (holds_pos σ hx c ρ)]
  · intro x hw hx
    subst hw
    rw [quotient_real hq hx.ne]
    rcases ζ with _ | c
    · rw [show Value.mul (none : Option ℝ) (some x⁻¹) = none from rfl, compare_none_left, compare_none_right]
    rcases r with _ | ρ
    · rw [show Value.mul (none : Option ℝ) (some x) = none from rfl, compare_none_right, compare_none_left]
    show compare σ (some (c * x⁻¹)) (some ρ) = compare σ (some (ρ * x)) (some c)
    rw [compare_real, compare_real, decide_eq_decide.2 (holds_neg σ hx c ρ)]

/-- The same with the quotient on the right. -/
theorem solve_quotient_right (σ : Bool) {ζ q z : Option ℝ} (r : Option ℝ) {w : Option ℝ}
    (hq : Quotient w ζ q) (hz : z = some (Numeric.denote (s := .real) (0 : ℚ))) :
    compare σ r q =
      Value.or (Value.and (Value.lt z (Value.inv w)) (compare σ (Value.mul r w) ζ))
        (Value.and (Value.lt (Value.inv w) z) (compare σ ζ (Value.mul r w))) := by
  apply cases_of hz
  · intro h; rw [quotient_none hq h, compare_none_right]
  · intro x hw hx
    subst hw
    rw [quotient_real hq hx.ne']
    rcases ζ with _ | c
    · rw [show Value.mul (none : Option ℝ) (some x⁻¹) = none from rfl, compare_none_right, compare_none_right]
    rcases r with _ | ρ
    · rw [show Value.mul (none : Option ℝ) (some x) = none from rfl, compare_none_left, compare_none_left]
    show compare σ (some ρ) (some (c * x⁻¹)) = compare σ (some (ρ * x)) (some c)
    rw [compare_real, compare_real, decide_eq_decide.2 (holds_pos' σ hx c ρ)]
  · intro x hw hx
    subst hw
    rw [quotient_real hq hx.ne]
    rcases ζ with _ | c
    · rw [show Value.mul (none : Option ℝ) (some x⁻¹) = none from rfl, compare_none_right, compare_none_left]
    rcases r with _ | ρ
    · rw [show Value.mul (none : Option ℝ) (some x) = none from rfl, compare_none_left, compare_none_right]
    show compare σ (some ρ) (some (c * x⁻¹)) = compare σ (some c) (some (ρ * x))
    rw [compare_real, compare_real, decide_eq_decide.2 (holds_neg' σ hx c ρ)]

end QSym.Distribution.StepSource
