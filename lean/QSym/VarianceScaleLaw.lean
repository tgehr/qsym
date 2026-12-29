import QSym.VarianceScaleChecked

/-! A signed Gaussian scale has a continuous part of mass one half
and a failure marker of the same mass. Compute the law on bounded
tests and the first moment independently, in source order. -/
noncomputable section
namespace QSym.Distribution.Gaussian.VarianceScale
open MeasureTheory Set Real

/-- Translate the marginal after absorbing the gain into the variance.
The center is given the continuous value of the gamma product. -/
def density (w v B r : ℝ) :=
  if r = B then
    (2/w)^((1:ℝ)/4) * Gamma (1/4) / (4 * √v * π)
  else marginal w v (r-B)

private theorem affine_test {v A : ℝ} (hv : 0 < v) (ha : A ≠ 0) (B : ℝ) (g : ℝ → ℝ) :
    (∫ x, pdf 0 v x * g (A*x+B)) =
      ∫ y, pdf 0 (A^2*v) y * g (y+B) := by
  let k := fun y => pdf 0 (A^2*v) y * g (y+B)
  have h (x : ℝ) : pdf 0 v x * g (A*x+B) = |A| * k (A*x) := by
    rw [Affine.scaled_pdf 0 0 hv ha]
    simp [k, mul_assoc]
  simp_rw [h]
  rw [integral_const_mul, Measure.integral_comp_mul_left k A, smul_eq_mul, abs_inv,
    ← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr ha), one_mul]

variable {w s A : ℝ}

theorem pairing (m μ B : ℝ) (hw : 0 < w) (hs : s ≠ 0) (ha : A ≠ 0)
    (f : ℝ → ℝ) (hf : Measurable f) (hb : ∃ C, ∀ x, ‖f x‖ ≤ C) :
    RawIntegral (bindValue (model m w s μ A B) (some some)) f
      (∫ r, density w (A^2*|s|) B r * f r) ∧
    Integrable (fun r => density w (A^2*|s|) B r * f r) := by
  have hv := mul_pos (sq_pos_of_ne_zero ha) (abs_pos.mpr hs)
  have h := (mixing hw hv).pairing (fun x => f (x+B)) (hf.comp (by fun_prop))
    (by obtain ⟨C,hC⟩ := hb; exact ⟨C,fun x => hC _⟩)
  have he : (fun x => marginal w (A^2*|s|) x * f (x+B)) =ᵐ[volume]
      (fun x => density w (A^2*|s|) B (x+B) * f (x+B)) := by
    filter_upwards [show ∀ᵐ x : ℝ, x ≠ 0 by simp [ae_iff, measure_singleton]] with x hx
    simp [density,hx]
  refine ⟨(score m w s μ A B hw hs f hf hb).trans ?_, ?_⟩
  · rw [← integral_add_right_eq_self (fun r => density w (A^2*|s|) B r * f r) B,
      ← integral_congr_ae he, ← h.2.2]
    apply congrArg some
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [affine_test (mul_pos (abs_pos.mpr hs) ht) ha, mul_assoc (A^2)]
  · simpa using (h.2.1.congr he).comp_sub_right B

private theorem failure_test (m : ℝ) (hw : 0 < w) (hs : s ≠ 0) (r : ℝ) :
    Affine.expect m w (fun x => some (if s*(x-m) < 0 then r else 0)) = some (1/2*r) := by
  rw [orient m hw hs (fun u => some (if u < 0 then r else 0))]
  have he : (fun t => Value.mul (some (pdf 0 w t)) (some (if |s| * t < 0 then r else 0))) =
      (fun t => some ((Iio (0:ℝ)).indicator (fun t => pdf 0 w t * r) t)) := by
    funext t
    by_cases ht : t < 0
    · simp [indicator,ht,mul_neg_of_pos_of_neg (abs_pos.mpr hs) ht,Value.mul]
    · have h := mul_nonneg (abs_nonneg s) (le_of_not_gt ht)
      simp [indicator,ht,not_lt.mpr h,Value.mul]
  rw [Affine.expect, he, Convolution.partial_of_integrable
    (((integrable 0 hw).mul_const r).indicator measurableSet_Iio),
    integral_indicator measurableSet_Iio, integral_mul_const, ← integral_Iic_eq_integral_Iio,
    Partition.lower 0 hw]
  norm_num [Partition.cdf, primitive, Functions.erfR]

private theorem distribute (c : ℝ) (x y : Option ℝ) :
    Value.mul (some c) (Value.add x y) =
      Value.add (Value.mul (some c) x) (Value.mul (some c) y) := by
  cases x <;> cases y <;> simp [Value.mul,Value.add,mul_add]

theorem law (m w s μ A B : ℝ) (hw : 0 < w) (hs : s ≠ 0) (ha : A ≠ 0) :
    MarkedBoundedEq (model m w s μ A B)
      (withFailure (Convolution.law (density w (A^2*|s|) B)) (1/2)) := by
  intro f hf hb
  let g (r : ℝ) := f (.dirac r)
  let k (x : ℝ) := integrate (row μ A B (s*(x-m))) (fun p => integrate p (some ∘ g))
  let e (x : ℝ) := some (if s*(x-m) < 0 then f .zero else 0)
  have h := pairing m μ B hw hs ha g hf hb
  have h1 := h.1
  rw [RawIntegral, MixtureObservation.bind_test] at h1
  change Affine.expect m w k = _ at h1
  have h2 : Affine.expect m w e = some (1/2 * f .zero) := failure_test m hw hs _
  have he (x : ℝ) : integrate (row μ A B (s*(x-m))) (fun a => some (f a)) =
      Value.add (k x) (e x) := by
    unfold k e row
    rcases lt_trichotomy (s*(x-m)) 0 with h|h|h
    · simp [h, not_lt.mpr h.le, h.ne, integrate, Value.add]
    · simp [h, integrate, Value.add, g]
    · rw [if_pos h, if_neg (not_lt.mpr h.le), Value.add_zero_right]
      rfl
  rw [withFailure, integrate_addValue, MixtureObservation.bind_test]
  change Affine.expect m w (fun x => integrate (row μ A B (s*(x-m))) (fun a => some (f a))) =
    Value.add (partialIntegral volume (fun r => some (density w (A^2*|s|) B r * g r)))
      (some (1/2*f .zero))
  rw [Convolution.partial_of_integrable h.2, ← h1, ← h2]
  simp_rw [he]
  unfold Affine.expect
  rw [← partialIntegral_add_defined _ _ _ ⟨_,h1⟩ ⟨_,h2⟩]
  apply congrArg (partialIntegral volume)
  funext x
  exact distribute _ _ _

private theorem row_first (μ A B u : ℝ) (ha : A ≠ 0) :
    integrate (row μ A B u) (fun p => integrate p some) =
    Value.mul (some B) (integrate (row μ A B u) (fun p => integrate p (fun _ => some 1))) := by
  unfold row
  split_ifs with h
  · change Affine.expect μ u (fun y => some (A*(y-μ)+B)) =
      Value.mul (some B) (Affine.expect μ u (fun _ => some 1))
    rw [Affine.constant μ h]
    have e := Affine.change_axis μ (B-A*μ) h ha some
    simp_rw [show ∀ x, A*x+(B-A*μ) = A*(x-μ)+B by intro; ring] at e
    rw [e, sub_self, mul_zero, zero_add]
    simpa [Value.mul] using first_moment B (mul_pos (sq_pos_of_ne_zero ha) h)
  · simp [integrate, Value.mul]
  · simp [integrate, Value.mul]

theorem successMass (m w s μ A B : ℝ) (hw : 0 < w) (hs : s ≠ 0) (ha : A ≠ 0) :
    massValue (bindValue (model m w s μ A B) (some some)) = some (1/2) := by
  obtain ⟨z,t,hz,ht,_,_,he⟩ := failure m w s μ A B hw hs ha
  have := (Option.some.inj (hz.symm.trans (mass m w s μ A B hw hs ha)))
  rw [ht]
  simp [this] at he
  exact congrArg some (by linarith)

theorem mean (m w s μ A B : ℝ) (hw : 0 < w) (hs : s ≠ 0) (ha : A ≠ 0) :
    ConditionalMean (bindValue (model m w s μ A B) (some some)) id B := by
  have h := successMass m w s μ A B hw hs ha
  refine ⟨1/2, by norm_num, h, ?_⟩
  rw [massValue, MixtureObservation.bind_test] at h
  rw [MixtureObservation.bind_test]
  let k := fun x => integrate (row μ A B (s*(x-m))) (fun p => integrate p (fun _ => some 1))
  change Affine.expect m w k = _ at h
  change Affine.expect m w (fun x => integrate (row μ A B (s*(x-m))) (fun p => integrate p some)) = _
  simp_rw [row_first μ A B _ ha]
  rw [mul_comm (1/2:ℝ) B, show some (B*(1/2)) = Value.mul (some B) (some (1/2)) by rfl, ← h]
  unfold Affine.expect
  rw [← partialIntegral_scale_defined _ _ _ ⟨_,h⟩]
  apply congrArg (partialIntegral volume)
  funext x
  have commute (p : ℝ) (u : Option ℝ) : Value.mul (some p) (Value.mul (some B) u) =
      Value.mul (some B) (Value.mul (some p) u) := by
    cases u <;> simp [Value.mul,mul_left_comm]
  exact commute _ _

theorem raw (m w s μ A B : ℝ) (hw : 0 < w) (hs : s ≠ 0) (ha : A ≠ 0) :
    RawIntegral (bindValue (model m w s μ A B) (some some)) id (1/2 * B) := by
  obtain ⟨z,_,hz,h⟩ := mean m w s μ A B hw hs ha
  rw [Option.some.inj (hz.symm.trans (successMass m w s μ A B hw hs ha))] at h
  exact h

#qsym_check_axioms raw
#qsym_check_axioms law
#qsym_check_axioms mean
end QSym.Distribution.Gaussian.VarianceScale
