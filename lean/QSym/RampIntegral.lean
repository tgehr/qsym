import QSym.JointRegion

/-! Integrate the positive part of an affine function over a clipped
interval. Oriented interval integration handles either sign of the slope. -/
noncomputable section
namespace QSym.Distribution.Orthant

/-- Length of the part of [l,r] to the left of x. -/
def clip (l r x : ℝ) := max 0 (x-l) - max 0 (x-r)

theorem clip_eq (l r x : ℝ) (h : l ≤ r) :
    l + clip l r x = min r (max l x) := by
  unfold clip
  rcases le_total x l with hx | hx
  · rw [max_eq_left (sub_nonpos.mpr hx), max_eq_left (sub_nonpos.mpr (hx.trans h)),
      max_eq_left hx, min_eq_right h, sub_zero, add_zero]
  rw [max_eq_right (sub_nonneg.mpr hx), max_eq_right hx]
  rcases le_total x r with hr | hr
  · rw [max_eq_left (sub_nonpos.mpr hr), min_eq_right hr]
    ring
  · rw [max_eq_right (sub_nonneg.mpr hr), min_eq_left hr]
    ring

def area (l r b k x y : ℝ) :=
  if k = 0 then clip l r x * max 0 (y - b)
  else (max 0 (y - (b + k*l)) ^ 2 - max 0 (y - (b + k * (l + clip l r x))) ^ 2) / (2*k)

private theorem primitive (v : ℝ) : (∫ t in (0:ℝ)..v, max 0 t) = max 0 v ^ 2 / 2 := by
  rcases le_total 0 v with h | h
  · rw [max_eq_right h, intervalIntegral.integral_congr (g := fun t => t), integral_id]
    · ring
    · rw [Set.uIcc_of_le h]
      exact fun _ ht => max_eq_right ht.1
  · rw [max_eq_left h, intervalIntegral.integral_congr (g := fun _ => 0)]
    · simp
    · rw [Set.uIcc_of_ge h]
      exact fun _ ht => max_eq_left ht.2

private theorem positive_part (u v : ℝ) :
    (∫ t in u..v, max 0 t) = (max 0 v ^ 2 - max 0 u ^ 2) / 2 := by
  have c : Continuous (fun t : ℝ => max 0 t) := continuous_const.max continuous_id
  have eq := intervalIntegral.integral_add_adjacent_intervals
    (c.intervalIntegrable (μ := MeasureTheory.volume) 0 u) (c.intervalIntegrable u v)
  rw [primitive, primitive] at eq
  linarith

theorem ramp (l r b k x y : ℝ) (h : l ≤ r) :
    (∫ t in l..min r (max l x), max 0 (y - (b + k * t))) = area l r b k x y := by
  rw [← clip_eq _ _ _ h, area]
  by_cases hk : k = 0
  · subst k
    simp [intervalIntegral.integral_const, smul_eq_mul]
  rw [if_neg hk]
  simp only [← sub_sub]
  rw [intervalIntegral.integral_comp_sub_mul (fun t : ℝ => max 0 t) hk,
    smul_eq_mul, positive_part]
  ring

end QSym.Distribution.Orthant
