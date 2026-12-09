import QSym.Integration
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace QSym.Distribution.StepSource
open MeasureTheory

/-- A partial integral over the line does not change when the integrand is
reflected at a point. -/
theorem partialIntegral_reflect (s : ℝ) (f : ℝ → Option ℝ) :
    partialIntegral volume (fun y => f (s - y)) = partialIntegral volume f := by
  have hdef : (∀ y, Value.Defined (f (s - y))) ↔ ∀ x, Value.Defined (f x) :=
    ⟨fun h x => by simpa using h (s - x), fun h y => h (s - y)⟩
  have hint : Integrable (fun y => (f (s - y)).getD 0) volume ↔
      Integrable (fun x => (f x).getD 0) volume :=
    ⟨fun h => by simpa using h.comp_sub_left s, fun h => h.comp_sub_left s⟩
  by_cases h : (∀ x, Value.Defined (f x)) ∧ Integrable (fun x => (f x).getD 0) volume
  · rw [partialIntegral_valid volume f h.1 h.2,
      partialIntegral_valid volume _ (hdef.2 h.1) (hint.2 h.2)]
    congr 1
    exact integral_sub_left_eq_self (fun x => (f x).getD 0) volume s
  · rw [show partialIntegral volume f = none from if_neg h,
      show partialIntegral volume (fun y => f (s - y)) = none from
        if_neg fun h' => h ⟨hdef.1 h'.1, hint.1 h'.2⟩]

/-- A partial integral over the line at the axis scaled by a factor other
than zero and moved: the integral of the absolute value of the factor times
the integrand at `q * (y - s)`. -/
theorem partialIntegral_scaled {q : ℝ} (hq : q ≠ 0) (s : ℝ) (f : ℝ → Option ℝ) :
    partialIntegral volume (fun y => Value.mul (some |q|) (f (q * (y - s)))) =
      partialIntegral volume f := by
  have hg : ∀ y, (Value.mul (some |q|) (f (q * (y - s)))).getD 0 =
      |q| * (f (q * (y - s))).getD 0 := by
    intro y
    cases f (q * (y - s)) <;> simp [Value.mul]
  have hdef : (∀ y, Value.Defined (Value.mul (some |q|) (f (q * (y - s))))) ↔
      ∀ x, Value.Defined (f x) := by
    constructor
    · intro h x
      have hx := h (x / q + s)
      rw [show q * (x / q + s - s) = x by rw [add_sub_cancel_right]; field_simp] at hx
      cases hf : f x with
      | none => rw [hf] at hx; obtain ⟨r, hr⟩ := hx; cases hr
      | some r => exact ⟨r, rfl⟩
    · intro h y
      obtain ⟨r, hr⟩ := h (q * (y - s))
      exact ⟨|q| * r, by rw [hr]; rfl⟩
  have hint : Integrable (fun y => (Value.mul (some |q|) (f (q * (y - s)))).getD 0) volume ↔
      Integrable (fun x => (f x).getD 0) volume := by
    simp only [hg]
    constructor
    · intro h
      have h0 : Integrable (fun y => (f (q * (y - s))).getD 0) volume := by
        have := h.const_mul |q|⁻¹
        simpa [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.2 hq)] using this
      have h1 : Integrable (fun y => (f (q * y)).getD 0) volume := by
        simpa using h0.comp_add_right s
      exact (integrable_comp_mul_left_iff (fun x => (f x).getD 0) hq).1 h1
    · intro h
      exact (((integrable_comp_mul_left_iff (fun x => (f x).getD 0) hq).2 h).comp_sub_right s).const_mul _
  by_cases h : (∀ x, Value.Defined (f x)) ∧ Integrable (fun x => (f x).getD 0) volume
  · rw [partialIntegral_valid volume f h.1 h.2,
      partialIntegral_valid volume _ (hdef.2 h.1) (hint.2 h.2)]
    congr 1
    simp only [hg]
    rw [integral_const_mul, integral_sub_right_eq_self (fun y => (f (q * y)).getD 0) s,
      Measure.integral_comp_mul_left (fun x => (f x).getD 0) q, smul_eq_mul, ← mul_assoc, abs_inv,
      mul_inv_cancel₀ (abs_ne_zero.2 hq), one_mul]
  · rw [show partialIntegral volume f = none from if_neg h,
      show partialIntegral volume (fun y => Value.mul (some |q|) (f (q * (y - s)))) = none from
        if_neg fun h' => h ⟨hdef.1 h'.1, hint.1 h'.2⟩]

/-- A partial integral over the line of a weight that is zero up to zero:
the integral of the exponential of the axis times the weight there. -/
theorem partialIntegral_exponential (f : ℝ → Option ℝ) (h0 : ∀ x, x ≤ 0 → f x = some 0) :
    partialIntegral volume (fun y => Value.mul (some (Real.exp y)) (f (Real.exp y))) =
      partialIntegral volume f := by
  have hg : ∀ y, (Value.mul (some (Real.exp y)) (f (Real.exp y))).getD 0 =
      Real.exp y * (f (Real.exp y)).getD 0 := by
    intro y
    cases f (Real.exp y) <;> simp [Value.mul]
  have hdef : (∀ y, Value.Defined (Value.mul (some (Real.exp y)) (f (Real.exp y)))) ↔
      ∀ x, Value.Defined (f x) := by
    constructor
    · intro h x
      by_cases hx : 0 < x
      · have hy := h (Real.log x)
        rw [Real.exp_log hx] at hy
        cases hf : f x with
        | none => rw [hf] at hy; obtain ⟨r, hr⟩ := hy; cases hr
        | some r => exact ⟨r, rfl⟩
      · exact ⟨0, h0 x (not_lt.1 hx)⟩
    · intro h y
      obtain ⟨r, hr⟩ := h (Real.exp y)
      exact ⟨Real.exp y * r, by rw [hr]; rfl⟩
  have hzero : ∀ x, x ≤ 0 → (f x).getD 0 = 0 := fun x hx => by rw [h0 x hx]; rfl
  have himage : Real.exp '' Set.univ = Set.Ioi 0 := by rw [Set.image_univ, Real.range_exp]
  have hderiv : ∀ x ∈ (Set.univ : Set ℝ), HasDerivWithinAt Real.exp (Real.exp x) Set.univ x :=
    fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt
  have hinj : Set.InjOn Real.exp Set.univ := Real.exp_injective.injOn
  have hon : IntegrableOn (fun x => (f x).getD 0) (Set.Ioi 0) volume ↔
      Integrable (fun x => (f x).getD 0) volume := by
    constructor
    · intro h
      have hleft : IntegrableOn (fun x => (f x).getD 0) (Set.Iic 0) volume :=
        (integrableOn_zero (μ := volume) (s := Set.Iic 0)).congr_fun
          (fun x hx => (hzero x hx).symm) measurableSet_Iic
      have hu := hleft.union h
      rwa [Set.Iic_union_Ioi, integrableOn_univ] at hu
    · exact fun h => h.integrableOn
  have hint : Integrable (fun y => (Value.mul (some (Real.exp y)) (f (Real.exp y))).getD 0)
      volume ↔ Integrable (fun x => (f x).getD 0) volume := by
    simp only [hg]
    rw [← hon, ← himage, integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
      hderiv hinj, integrableOn_univ]
    simp [abs_of_pos (Real.exp_pos _)]
  by_cases h : (∀ x, Value.Defined (f x)) ∧ Integrable (fun x => (f x).getD 0) volume
  · rw [partialIntegral_valid volume f h.1 h.2,
      partialIntegral_valid volume _ (hdef.2 h.1) (hint.2 h.2)]
    congr 1
    simp only [hg]
    have h1 : ∫ x in Set.Ioi 0, (f x).getD 0 = ∫ x, (f x).getD 0 :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hzero x (not_lt.1 hx)
    have h2 := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hderiv hinj
      (fun x => (f x).getD 0)
    rw [himage, h1] at h2
    rw [h2, Measure.restrict_univ]
    simp [abs_of_pos (Real.exp_pos _)]
  · rw [show partialIntegral volume f = none from if_neg h,
      show partialIntegral volume (fun y => Value.mul (some (Real.exp y)) (f (Real.exp y))) = none
        from if_neg fun h' => h ⟨hdef.1 h'.1, hint.1 h'.2⟩]

end QSym.Distribution.StepSource
