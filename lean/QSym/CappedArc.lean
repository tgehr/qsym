import QSym.Semicircle

/-! Integrate a circular section truncated by the two sides of a square.
A negative radicand denotes zero height outside the disk. -/

noncomputable section
namespace QSym.Distribution.StepSource.Semicircle

open Set Real

/-- The quadrant area. The middle branch removes two congruent circular segments. -/
def capped (a R : ℝ) : ℝ :=
  (if 0 < R ∧ R < 2*a^2 then
    R*π/4 - (if a^2 < R then R * arccos (a / √R) - a * √(R-a^2) else 0)
   else 0) + (if 2*a^2 ≤ R then a^2 else 0)

private theorem splitAt (a R u x v : ℝ) :
    (∫ t in u..v, min a (√(R-t^2))) =
      (∫ t in u..x, min a (√(R-t^2))) + (∫ t in x..v, min a (√(R-t^2))) := by
  have h : Continuous fun t : ℝ => min a (√(R-t^2)) := by fun_prop
  exact (intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable _ _) (h.intervalIntegrable _ _)).symm

private theorem flat (a R x : ℝ) (hx : 0 ≤ x) (h : a^2+x^2 ≤ R) :
    (∫ t in (0:ℝ)..x, min a (√(R-t^2))) = a*x := by
  calc
    _ = ∫ _ in (0:ℝ)..x, a := by
      refine intervalIntegral.integral_congr fun t ht => min_eq_left ?_
      rw [uIcc_of_le hx] at ht
      exact le_sqrt_of_sq_le (by linarith [pow_le_pow_left₀ ht.1 ht.2 2])
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]

private theorem inside (a R : ℝ) (ha : 0 < a) (hr : 0 < R) (h : R ≤ a^2) :
    (∫ t in (0:ℝ)..a, min a (√(R-t^2))) = R*π/4 := by
  have zero : (∫ t in √R..a, min a (√(R-t^2))) = 0 := by
    calc
      _ = ∫ _ in √R..a, (0:ℝ) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le ((sqrt_le_left ha.le).mpr h)] at ht
        have hm := pow_le_pow_left₀ (sqrt_nonneg R) ht.1 2
        rw [sq_sqrt hr.le] at hm
        rw [sqrt_eq_zero_of_nonpos (sub_nonpos.mpr hm), min_eq_right ha.le]
      _ = _ := by simp
  rw [splitAt a R 0 (√R) a, zero, add_zero]
  calc
    _ = ∫ t in (0:ℝ)..√R, √(R-t^2) := by
      refine intervalIntegral.integral_congr fun t _ =>
        min_eq_right ((sqrt_le_left ha.le).mpr ?_)
      linarith [sq_nonneg t]
    _ = _ := by
      simpa only [sqrt_one, sq_sqrt hr.le, one_mul, sub_zero, _root_.zero_add] using
        rightArea 0 (√R) 1 (sqrt_pos.mpr hr) one_pos

private theorem companion {r x y : ℝ} (hr : 0 < r) (hy : 0 ≤ y)
    (eq : x^2 + y^2 = r^2) : √(1 - (x/r)^2) = y/r := by
  have h : 1 - (x/r)^2 = (y/r)^2 := by field_simp; linarith
  rw [h, sqrt_sq (div_nonneg hy hr.le)]

private theorem crossing (a R : ℝ) (ha : 0 < a) (hl : a^2 < R) (hu : R < 2*a^2) :
    (∫ t in (0:ℝ)..a, min a (√(R-t^2))) =
      R*π/4 - (R * arccos (a / √R) - a * √(R-a^2)) := by
  let s := √(R-a^2)
  have hs : 0 ≤ s := sqrt_nonneg _
  have es : s^2 = R-a^2 := sq_sqrt (sub_nonneg.mpr hl.le)
  have sa : s ≤ a := (sqrt_le_left ha.le).mpr (by linarith)
  have ar : a ≤ √R := le_sqrt_of_sq_le hl.le
  have hR := (sq_nonneg a).trans hl.le
  have hr := sqrt_pos.mpr ((sq_nonneg a).trans_lt hl)
  have eq : a^2+s^2 = (√R)^2 := by rw [es, sq_sqrt hR]; ring
  have c₁ := companion hr hs eq
  have c₂ := companion hr ha.le ((add_comm _ _).trans eq)
  have angle := arccos_eq_arcsin (div_nonneg ha.le hr.le)
  rw [c₁] at angle
  have curve : (∫ t in s..a, √(R-t^2)) =
      R * (primitive (a/√R) - primitive (s/√R)) / 2 := by
    have h : s ∈ Icc (0-√R) (0+√R) := ⟨by linarith, by linarith⟩
    have k : a ∈ Icc (0-√R) (0+√R) := ⟨by linarith, by linarith⟩
    simpa only [sqrt_one, sq_sqrt hR, one_mul, sub_zero] using
      areaBetween 0 (√R) 1 hr one_pos s a h k
  unfold primitive at curve
  rw [c₁, c₂, ← angle, arcsin_eq_pi_div_two_sub_arccos] at curve
  have tail : (∫ t in s..a, min a (√(R-t^2))) = ∫ t in s..a, √(R-t^2) := by
    refine intervalIntegral.integral_congr fun t ht => min_eq_right ((sqrt_le_left ha.le).mpr ?_)
    rw [uIcc_of_le sa] at ht
    linarith [pow_le_pow_left₀ hs ht.1 2]
  rw [splitAt a R 0 s a, flat a R s hs (by linarith), tail, curve]
  dsimp [s]
  ring

theorem cappedArea (a R : ℝ) (ha : 0 < a) :
    (∫ x in (0:ℝ)..a, min a (√(R-x^2))) = capped a R := by
  unfold capped
  by_cases h : 2*a^2 ≤ R
  · rw [if_neg (fun p => (not_lt_of_ge h) p.2), if_pos h, _root_.zero_add, flat a R a ha.le (by linarith), sq]
  rw [if_neg h, add_zero]
  by_cases hR : 0 < R
  · rw [if_pos ⟨hR, lt_of_not_ge h⟩]
    by_cases hi : a^2 < R
    · rw [if_pos hi, crossing a R ha hi (lt_of_not_ge h)]
    · rw [if_neg hi, sub_zero, inside a R ha hR (le_of_not_gt hi)]
  rw [if_neg (fun p => hR p.1)]
  have zero (x : ℝ) : √(R-x^2) = 0 := sqrt_eq_zero_of_nonpos
    (sub_nonpos.mpr ((le_of_not_gt hR).trans (sq_nonneg x)))
  simp [zero, min_eq_right ha.le]

theorem cappedAreaSymm (a R : ℝ) (ha : 0 < a) :
    (∫ x in -a..a, min a (√(R-x^2))) = 2 * capped a R := by
  have he : (∫ t in -a..0, min a (√(R-t^2))) = ∫ t in (0:ℝ)..a, min a (√(R-t^2)) := by
    calc
      _ = ∫ t in (0:ℝ)..a, min a (√(R-(-t)^2)) := by
        simpa only [neg_zero] using
          (intervalIntegral.integral_comp_neg (a := 0) (b := a) (fun t => min a (√(R-t^2)))).symm
      _ = _ := by
        refine intervalIntegral.integral_congr fun t _ => ?_
        rw [_root_.neg_sq]
  rw [splitAt a R (-a) 0 a, he, cappedArea a R ha, two_mul]

end QSym.Distribution.StepSource.Semicircle
