import QSym.VarianceScale
import QSym.ConditionalVariance
import QSym.GaussianAffine
import QSym.MixtureObservation
import QSym.RawObservation
import QSym.Statistics

/-! A checked normal draw whose variance changes sign at the location
of an earlier Gaussian draw. Evaluate the failure and zero-variance
branches pointwise before restricting the continuous integral. -/
noncomputable section
namespace QSym.Distribution.Gaussian.VarianceScale
open MeasureTheory Real Set
open ConditionalVariance (draw)

def row (μ A B u : ℝ) : D (D ℝ) :=
  if 0 < u then
    .integral fun y => .scale (pdf μ u y) (.dirac (.dirac (A*(y-μ)+B)))
  else if u = 0 then .dirac (.dirac B) else .dirac .zero

def model (m w s μ A B : ℝ) : Option (D (D ℝ)) :=
  some (.integral fun x => .scale (pdf m w x) (row μ A B (s*(x-m))))

theorem failed {k : ℝ → Option (D (D ℝ))} :
    Binding.conditionalValue (Value.not (Value.nonzero (massValue (some (.zero : D ℝ)))))
      (some (.dirac .zero)) (bindValue (some .zero) (some k)) = some (.dirac .zero) := by
  simp [Value.nonzero, Value.not, Binding.conditionalValue, massValue, integrate]

theorem success (y : ℝ) {z : ℝ} {k : ℝ → Option (D (D ℝ))}
    (h : k y = some (.dirac (.dirac z))) :
    Binding.conditionalValue (Value.not (Value.nonzero (massValue (some (.dirac y)))))
      (some (.dirac .zero)) (bindValue (some (.dirac y)) (some k)) = some (.dirac (.dirac z)) := by
  rw [show massValue (some (.dirac y)) = some 1 by rfl]
  simp only [Value.nonzero, Value.not, Binding.conditionalValue, Option.map_some, Option.some_bind,
    one_ne_zero, if_true, if_false]
  simpa [Value.nonzero, Value.not, Binding.conditionalValue, bindValue, Distribution.bind] using h

private theorem readRow (u μ A B : ℝ) {l : D ℝ → Option (D (D ℝ))}
    (hz : l .zero = some (.dirac .zero))
    (hl : ∀ y, l (.dirac y) = some (.dirac (.dirac (A*(y-μ)+B)))) :
    bindValue (draw μ u) (some l) = some (row μ A B u) := by
  rcases lt_trichotomy u 0 with h|h|h
  · simp [draw, row, not_le.mpr h, h.ne, not_lt.mpr h.le, bindValue, Distribution.bind, hz]
  · subst u
    simp [draw, row, bindValue, Distribution.bind, hl]
  simp [draw, h.le, h.ne', row, h, bindValue, Distribution.bind, Convolution.law, scaleValue, hl]

theorem read (m w s μ A B : ℝ) {p : ℝ → Option ℝ}
    {k : ℝ → Option (D (D ℝ))} {l : ℝ → D ℝ → Option (D (D ℝ))}
    (hp : ∀ x, p x = some (pdf m w x))
    (hk : ∀ x, k x = draw μ (s*(x-m)))
    (hz : ∀ x, l x .zero = some (.dirac .zero))
    (hl : ∀ x y, l x (.dirac y) = some (.dirac (.dirac (A*(y-μ)+B)))) :
    bindValue (weightValue (some p) lebesgueValue)
      (some fun x => bindValue (k x) (some (l x))) = model m w s μ A B := by
  rw [Convolution.weight_law hp]
  simp_rw [hk, fun x => readRow (s*(x-m)) μ A B (hz x) (hl x)]
  rfl

private theorem rowMass (μ A B u : ℝ) : integrate (row μ A B u) (fun _ => some 1) = some 1 := by
  unfold row
  split_ifs with h
  · change partialIntegral volume (fun y => some (pdf μ u y * 1)) = some 1
    simpa only [mul_one, integral μ h] using Convolution.partial_of_integrable (integrable μ h)
  · rfl
  · rfl

theorem mass (m w s μ A B : ℝ) (hw : 0 < w) (_hs : s ≠ 0) (_hA : A ≠ 0) :
    massValue (model m w s μ A B) = some 1 := by
  change Affine.expect m w (fun x => integrate (row μ A B (s*(x-m))) (fun _ => some 1)) = _
  simp_rw [rowMass]
  exact Affine.constant m hw _

private def innerScore (A B : ℝ) (f : ℝ → ℝ) (u : ℝ) :=
  ∫ y, pdf 0 u y * f (A*y+B)

private theorem rowScore (μ A B u : ℝ) (f : ℝ → ℝ) (hf : Measurable f)
    (hb : ∃ C, ∀ x, ‖f x‖ ≤ C) :
    integrate (row μ A B u) (fun p => integrate p (some ∘ f)) =
      some (if 0 < u then innerScore A B f u else if u = 0 then f B else 0) := by
  unfold row
  split_ifs with h
  · obtain ⟨C,hC⟩ := hb
    have hi : Integrable (fun y => pdf μ u y * f (A*(y-μ)+B)) :=
      ((integrable μ h).bdd_mul (hf.comp (by fun_prop)).aestronglyMeasurable
        ⟨C, fun y => hC _⟩).congr (Filter.Eventually.of_forall fun _ => mul_comm _ _)
    change partialIntegral volume (fun y => some (pdf μ u y * f (A*(y-μ)+B))) = _
    rw [Convolution.partial_of_integrable hi, innerScore,
      ← integral_add_left_eq_self (fun y => pdf μ u y * f (A*(y-μ)+B)) μ]
    simp [pdf]
  · rfl
  · rfl

#qsym_check_axioms read
#qsym_check_axioms mass

private theorem bound (A B : ℝ) {u C : ℝ} (hu : 0 < u) (f : ℝ → ℝ) (hf : Measurable f)
    (hb : ∀ x, ‖f x‖ ≤ C) : ‖innerScore A B f u‖ ≤ C := by
  let k := fun y => pdf 0 u y * f (A*y+B)
  have hi : Integrable k :=
    ((integrable 0 hu).bdd_mul (hf.comp (by fun_prop)).aestronglyMeasurable
      ⟨C, fun y => hb _⟩).congr (Filter.Eventually.of_forall fun _ => mul_comm _ _)
  refine (norm_integral_le_integral_norm k).trans ?_
  calc
    _ ≤ ∫ y, pdf 0 u y * C := by
      refine integral_mono hi.norm ((integrable 0 hu).mul_const C) fun y => ?_
      have p : 0 ≤ pdf 0 u y := by unfold pdf; positivity
      simp only [k, norm_mul, Real.norm_of_nonneg p]
      exact mul_le_mul_of_nonneg_left (hb _) p
    _ = C := by rw [integral_mul_const, integral 0 hu, one_mul]

private theorem orient (m : ℝ) {w s : ℝ} (hw : 0 < w) (hs : s ≠ 0) (f : ℝ → Option ℝ) :
    Affine.expect m w (fun x => f (s*(x-m))) =
      Affine.expect 0 w (fun t => f (|s| * t)) := by
  rcases lt_or_gt_of_ne hs with h|h
  · have e := Affine.change_axis 0 m hw (by norm_num : (-1:ℝ) ≠ 0) (fun x => f (s*(x-m)))
    simpa [abs_of_neg h] using e.symm
  have e := Affine.change_axis 0 m hw one_ne_zero (fun x => f (s*(x-m)))
  simpa [abs_of_pos h] using e.symm

/-- Only after every individual row converges may the single zero-variance
atom be ignored in the ordinary Lebesgue integral. -/
private theorem restrict (A B : ℝ) {w v : ℝ} (hw : 0 < w) (hv : 0 < v)
    (f : ℝ → ℝ) (hf : Measurable f) (hb : ∃ C, ∀ x, ‖f x‖ ≤ C) :
    Affine.expect 0 w (fun t => some
      (if 0 < v*t then innerScore A B f (v*t) else if v*t = 0 then f B else 0)) =
      some (∫ t in Ioi (0:ℝ), pdf 0 w t * innerScore A B f (v*t)) := by
  obtain ⟨C,hC⟩ := hb
  let g (t : ℝ) := if 0 < v*t then innerScore A B f (v*t) else if v*t = 0 then f B else 0
  let clipped := (Ioi (0:ℝ)).indicator (fun t => innerScore A B f (v*t))
  have meas : Measurable clipped := by
    have h : Measurable (Function.uncurry fun t y => pdf 0 (v*t) y * f (A*y+B)) := by
      unfold Function.uncurry pdf
      fun_prop
    exact h.stronglyMeasurable.integral_prod_right.measurable.indicator measurableSet_Ioi
  have he : (fun t => pdf 0 w t * g t) =ᵐ[volume] fun t => pdf 0 w t * clipped t := by
    filter_upwards [show ∀ᵐ t : ℝ, t ≠ 0 by simp [ae_iff, measure_singleton]] with t ht
    rcases lt_or_gt_of_ne ht with h|h
    · have hv' := mul_neg_of_pos_of_neg hv h
      simp [clipped, g, not_lt.mpr h.le, not_lt.mpr hv'.le, hv.ne', ht]
    simp [clipped, g, h, mul_pos hv h]
  have cb : ∃ C, ∀ t, ‖clipped t‖ ≤ C := by
    refine ⟨C, fun t => ?_⟩
    by_cases h : 0 < t
    · simpa [clipped,h] using bound A B (mul_pos hv h) f hf hC
    simpa [clipped,h] using (norm_nonneg _).trans (hC t)
  have hi : Integrable (fun t => pdf 0 w t * clipped t) :=
    ((integrable 0 hw).bdd_mul meas.aestronglyMeasurable cb).congr
      (Filter.Eventually.of_forall fun _ => mul_comm _ _)
  change partialIntegral volume (fun t => some (pdf 0 w t * g t)) = _
  rw [Convolution.partial_of_integrable (hi.congr he.symm), integral_congr_ae he]
  simp only [clipped, ← indicator_mul_right, integral_indicator measurableSet_Ioi]

/-- The complete bounded-probe semantics of the successful part. -/
theorem score (m w s μ A B : ℝ) (hw : 0 < w) (hs : s ≠ 0)
    (f : ℝ → ℝ) (hf : Measurable f) (hb : ∃ C, ∀ x, ‖f x‖ ≤ C) :
    RawIntegral (bindValue (model m w s μ A B) (some some)) f
      (∫ t in Ioi (0:ℝ), pdf 0 w t * ∫ x, pdf 0 (|s| * t) x * f (A*x+B)) := by
  rw [RawIntegral, MixtureObservation.bind_test]
  change Affine.expect m w (fun x =>
    integrate (row μ A B (s*(x-m))) (fun p => integrate p (some ∘ f))) = _
  rw [orient m hw hs (fun u => integrate (row μ A B u) (fun p => integrate p (some ∘ f)))]
  simp_rw [rowScore μ A B _ f hf hb]
  exact restrict A B hw (abs_pos.mpr hs) f hf hb

theorem failure (m w s μ A B : ℝ) (hw : 0 < w) (hs : s ≠ 0) (hA : A ≠ 0) :
    FailureShare (model m w s μ A B) (bindValue (model m w s μ A B) (some some)) (1/2) := by
  refine ⟨1, 1/2, mass m w s μ A B hw hs hA, ?_, by norm_num, by norm_num, by norm_num⟩
  have h := score m w s μ A B hw hs (fun _ => 1) measurable_const ⟨1, fun _ => by simp⟩
  have e : (∫ t in Ioi (0:ℝ), pdf 0 w t * ∫ x, pdf 0 (|s| * t) x * 1) =
      ∫ t in Ioi (0:ℝ), pdf 0 w t := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp [integral 0 (mul_pos (abs_pos.mpr hs) (mem_Ioi.mp ht))]
  rw [e, Partition.upper 0 hw] at h
  norm_num [Partition.cdf, primitive, Functions.erfR] at h
  exact h

theorem reported (m w s μ A B : ℝ) (hw : 0 < w) (hs : s ≠ 0) (hA : A ≠ 0) :
    FailureShare (model m w s μ A B) (bindValue (model m w s μ A B) (some some)) (1/2) ∧
      massValue (model m w s μ A B) = some 1 :=
  ⟨failure m w s μ A B hw hs hA, mass m w s μ A B hw hs hA⟩

#qsym_check_axioms score
#qsym_check_axioms reported

theorem cumulative_of_score (m w s μ A B : ℝ) (hw : 0 < w) (hs : s ≠ 0) (t : ℝ)
    {value : ℝ} (h : (∫ u in Ioi (0:ℝ), pdf 0 w u * ∫ x,
      pdf 0 (|s| * u) x * (if A*x+B ≤ t then 1 else 0)) = value) :
    RawIntegral (bindValue (model m w s μ A B) (some some))
      (fun x => if (x:ℝ) ≤ t then 1 else 0) value := by
  rw [← h]
  exact score m w s μ A B hw hs (fun x => if x ≤ t then 1 else 0)
    (Measurable.ite measurableSet_Iic measurable_const measurable_const)
    ⟨1, fun x => by dsimp only; split <;> simp⟩

#qsym_check_axioms cumulative_of_score

/-- Absorb a signed gain into the conditional variance. -/
theorem affineRow {v A : ℝ} (hv : 0 < v) (hA : A ≠ 0) (B t : ℝ) :
    (∫ x, pdf 0 v x * (if A*x+B ≤ t then 1 else 0)) =
      ∫ x in Iic (t-B), pdf 0 (A^2*v) x := by
  let g := (Iic (t-B)).indicator (pdf 0 (A^2*v))
  have h (x : ℝ) : pdf 0 v x * (if A*x+B ≤ t then 1 else 0) = |A| * g (A*x) := by
    rw [Affine.scaled_pdf 0 0 hv hA]
    simp only [g, add_zero, mul_zero, indicator, mem_Iic, le_sub_iff_add_le]
    split <;> simp
  simp_rw [h]
  rw [integral_const_mul, Measure.integral_comp_mul_left g A, smul_eq_mul,
    abs_inv, ← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hA), one_mul]
  exact integral_indicator measurableSet_Iic

theorem scaledScore (m w s μ A B : ℝ) (hw : 0 < w) (hs : s ≠ 0) (hA : A ≠ 0) (t : ℝ) :
    RawIntegral (bindValue (model m w s μ A B) (some some))
      (fun x => if (x:ℝ) ≤ t then 1 else 0)
      (∫ u in Ioi (0:ℝ), pdf 0 w u * ∫ x in Iic (t-B), pdf 0 ((A^2 * |s|) * u) x) := by
  refine cumulative_of_score m w s μ A B hw hs t ?_
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  rw [affineRow (mul_pos (abs_pos.mpr hs) hu) hA B t, mul_assoc (A^2) |s| u]

#qsym_check_axioms scaledScore

theorem cumulative (m w s μ A B : ℝ) (hw : 0 < w) (hs : s ≠ 0) (hA : A ≠ 0) (t : ℝ) :
    RawIntegral (bindValue (model m w s μ A B) (some some))
      (fun x => if (x:ℝ) ≤ t then 1 else 0)
      (closed w (A^2 * |s|) (t-B)) := by
  rw [← cdf hw (mul_pos (sq_pos_of_ne_zero hA) (abs_pos.mpr hs)) (t-B)]
  exact scaledScore m w s μ A B hw hs hA t

#qsym_check_axioms cumulative
end QSym.Distribution.Gaussian.VarianceScale
