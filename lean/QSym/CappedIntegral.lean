import QSym.CappedArc
import QSym.DistributionInterval

/-! A bounded observation of a circular section. The pointwise masks guard
the partial square root on the input and the inverse cosine on the result. -/
noncomputable section
namespace QSym.Distribution.StepSource.Semicircle
open MeasureTheory Set

private def height (zero square coeff : Option ℝ) (plateau : Option ℚ) (d : Option ℝ) :=
  Value.mask (Value.le zero d)
    (Value.add (Value.mask (Value.lt d square) (Value.mul coeff (Functions.sqrtR.apply d)))
      (Functions.castQR.apply (Value.mask (Value.le square d) plateau)))

def cappedWeight (lo hi zero negone square coeff : Option ℝ) (plateau : Option ℚ)
    (R : Option ℝ) (x : ℝ) :=
  let d := Value.add R (Value.mul negone (some (x^2)))
  Value.mask (Value.and (Value.le lo (some x))
    (Value.and (Value.le (some x) hi) (Value.le zero d)))
    (Value.add (Value.mask (Value.lt d square) (Value.mul coeff (Functions.sqrtR.apply d)))
      (Functions.castQR.apply (Value.mask (Value.le square d) plateau)))

private theorem height_eq (a c : ℚ) (ha : 0 < (a:ℝ)) (d : ℝ) :
    height (some 0) (some ((a:ℝ)^2)) (some (c:ℝ)) (some (c*a)) (some d) =
      some ((c:ℝ) * min (a:ℝ) (Real.sqrt d)) := by
  by_cases hd : 0 ≤ d
  · by_cases hs : d < (a:ℝ)^2
    · have hm := (Real.sqrt_le_left ha.le).mpr hs.le
      simp [height, Value.le, Value.lt, Value.mask, Value.mul, Value.add, Functions.sqrtR,
        Functions.castQR, Function1.apply, hd, hs, not_le.mpr hs, min_eq_right hm]
    · have hm := Real.le_sqrt_of_sq_le (le_of_not_gt hs)
      simp [height, Value.le, Value.lt, Value.mask, Value.mul, Value.add, Functions.castQR,
        Function1.apply, hd, hs, le_of_not_gt hs, min_eq_left hm]
  · simp [height, Value.le, hd, Value.mask, Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hd),
      min_eq_right ha.le]

private theorem observed (a c : ℚ) (l : ℝ) (ha : 0 < (a:ℝ)) (hl : l ≤ a) (R : Option ℝ) :
    massValue (weightValue (some (cappedWeight (some l) (some (a:ℝ)) (some 0) (some (-1))
      (some ((a:ℝ)^2)) (some (c:ℝ)) (some (c*a)) R)) lebesgueValue) =
      R.map (fun t => (c:ℝ) * (∫ x in l..(a:ℝ), min (a:ℝ) (Real.sqrt (t-x^2)))) := by
  let w := cappedWeight (some l) (some (a:ℝ)) (some 0) (some (-1))
    (some ((a:ℝ)^2)) (some (c:ℝ)) (some (c*a)) R
  let v := fun x : ℝ => height (some 0) (some ((a:ℝ)^2)) (some (c:ℝ))
    (some (c*a)) (Value.add R (Value.mul (some (-1)) (some (x^2))))
  have hm : Masked w (intervalGuard false false false (some l) (some (a:ℝ))) v := by
    have eq (p q r : Option Bool) (z : Option ℝ) :
        Value.mask (Value.and p (Value.and q r)) z =
          Value.mask (Value.and p q) (Value.mask r z) := by
      rcases p with _ | _ | _ <;> rcases q with _ | _ | _ <;> rfl
    exact ⟨fun x => eq _ _ _ _⟩
  rw [weighted_lebesgue_mass_bridge, Model.densityMassValue_eq]
  change partialIntegral volume w = _
  cases R with
  | none => exact interval_observation_undefined false false false _ _ hm (fun _ => rfl) hl
  | some t =>
    let g (x : ℝ) := (c:ℝ) * min (a:ℝ) (Real.sqrt (t-x^2))
    have hp (x : ℝ) (_ : l ≤ x ∧ x ≤ a) : v x = some (g x) := by
      simp only [v, Value.mul, Value.add, neg_one_mul, ← sub_eq_add_neg]
      exact height_eq a c ha _
    have hc : Continuous g := by unfold g; fun_prop
    have hi : IntegrableOn g (Ioo l (a:ℝ)) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hl).mp (hc.intervalIntegrable _ _)
    rw [(interval_observation_value false false false _ _ hm (g := g) hp).1 hi,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hl]
    unfold g
    rw [intervalIntegral.integral_const_mul]
    rfl

private def segment (R hi square negA negSq : Option ℝ) :=
  Value.mask (Value.lt square R)
    (Value.add
      (Value.mul R (Functions.acosR.apply (Value.mul hi (Value.inv (Functions.sqrtR.apply R)))))
      (Value.mul negA (Functions.sqrtR.apply (Value.add R negSq))))

private theorem segment_eq (a R : ℝ) (ha : 0 < a) :
    segment (some R) (some a) (some (a^2)) (some (-a)) (some (-(a^2))) =
      some (if a^2 < R then R * Real.arccos (a / Real.sqrt R) - a * Real.sqrt (R-a^2) else 0) := by
  by_cases h : a^2 < R
  · have hr := (sq_nonneg a).trans_lt h
    have hs := Real.sqrt_pos.mpr hr
    have hx : -1 ≤ a * (Real.sqrt R)⁻¹ ∧ a * (Real.sqrt R)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv]
      exact ⟨(neg_nonpos.mpr zero_le_one).trans (div_nonneg ha.le hs.le),
        (div_le_one hs).mpr (Real.le_sqrt_of_sq_le h.le)⟩
    have hd : 0 ≤ R + -(a^2) := by linarith
    simp [segment, Value.lt, Value.mask, Value.mul, Value.add, Value.inv, Functions.sqrtR,
      Functions.acosR, Function1.apply, hr.le, h, hs.ne', hd, hx, hx.1, hx.2,
      div_eq_mul_inv, sub_eq_add_neg]
  · simp [segment, Value.lt, Value.mask, h]

def cappedAnswer (R hi zero negone square quarter pi negA negSq twice : Option ℝ) :=
  Value.add (Value.mask (Value.and (Value.lt zero R) (Value.lt R twice))
    (Value.add (Value.mul (Value.mul R quarter) pi)
      (Value.mul negone (segment R hi square negA negSq))))
    (Value.mask (Value.le twice R) square)

private theorem answer_eq (a : ℝ) (ha : 0 < a) (R : Option ℝ) :
    cappedAnswer R (some a) (some 0) (some (-1)) (some (a^2)) (some (1/4)) (some Real.pi)
      (some (-a)) (some (-(a^2))) (some (2*a^2)) = R.map (capped a) := by
  cases R with
  | none => rfl
  | some t =>
    rw [cappedAnswer, segment_eq a t ha]
    rcases le_or_gt (2*a^2) t with h | h
    · have hp : 0 < t := (show 0 < 2*a^2 by positivity).trans_le h
      simp [Value.lt, Value.le, Value.and, Value.mask, Value.add, capped, hp, h, not_lt.mpr h]
    by_cases hp : 0 < t
    · simp [Value.lt, Value.le, Value.and, Value.mask, Value.add, Value.mul, capped, hp,
        h, not_le.mpr h, sub_eq_add_neg]
      split_ifs <;> ring
    · simp [Value.lt, Value.le, Value.and, Value.mask, Value.add, capped, hp, not_le.mpr h]

theorem cappedMass (a c : ℚ) (symm : Bool) (R : Option ℝ) (valid : decide (0 < a) = true)
    {lo hi zero negone square coeff : Option ℝ} {plateau : Option ℚ}
    (hl : lo = some (Numeric.denote (s := .real) (if symm then -a else 0)))
    (hu : hi = some (Numeric.denote (s := .real) a))
    (hz : zero = some (Numeric.denote (s := .real) 0))
    (hn : negone = some (Numeric.denote (s := .real) (-1)))
    (hs : square = some (Numeric.denote (s := .real) (a*a)))
    (hc : coeff = some (Numeric.denote (s := .real) c))
    (hp : plateau = some (Numeric.denote (s := .rational) (c*a)))
    {scale quarter pi negA negSq twice : Option ℝ}
    (hscale : scale = some (Numeric.denote (s := .real) (c*(if symm then 2 else 1))))
    (hq : quarter = some (Numeric.denote (s := .real) (1/4)))
    (hpi : pi = some Functions.pi)
    (hna : negA = some (Numeric.denote (s := .real) (-a)))
    (hns : negSq = some (Numeric.denote (s := .real) (-(a*a))))
    (ht : twice = some (Numeric.denote (s := .real) (2*(a*a)))) :
    massValue (weightValue (some (cappedWeight lo hi zero negone square coeff plateau R))
      lebesgueValue) =
      Value.mul scale (cappedAnswer R hi zero negone square quarter pi negA negSq twice) := by
  have ha : 0 < (a:ℝ) := by exact_mod_cast (of_decide_eq_true valid)
  rw [hl, hu, hz, hn, hs, hc, hp, hscale, hq, hpi, hna, hns, ht]
  simp only [Numeric.denote, Functions.pi, ← sq]
  push_cast
  rw [answer_eq _ ha]
  cases symm
  · simp only [Bool.false_eq_true, ↓reduceIte]
    push_cast
    rw [observed a c 0 ha ha.le]
    cases R <;> simp [Value.mul, cappedArea _ _ ha]
  · simp only [↓reduceIte]
    push_cast
    rw [observed a c _ ha (neg_le_self ha.le)]
    cases R <;> simp [Value.mul, cappedAreaSymm _ _ ha, mul_assoc]

end QSym.Distribution.StepSource.Semicircle
