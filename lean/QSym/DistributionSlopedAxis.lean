import QSym.DistributionMovedAxis
import QSym.DistributionGaussianSymbolic

/-! A value of the axis at a line whose slope is a term.

Between two bounds, a weight that mentions the axis at a line `k₀ + k₁·x`,
the root `sqrt(a·x + 1)`, is a weight at the axis `y = k₀ + k₁·x` where the
slope is not zero: that scales the measure by `|k₁|` and takes the bounds
along, in their order where the slope is positive and exchanged where it is
negative. What else the weight says of the axis it says of `(y - k₀)·k₁⁻¹`.
Where the slope is zero the line is the constant `k₀`. So the mass is one of
three, by the sign of the slope:

`[0<k₁]·k₁⁻¹·∫ [k₀+k₁·l ⊲ y ⊲ k₀+k₁·u]·V((y-k₀)·k₁⁻¹, y)`,
`[k₁<0]·(-k₁)⁻¹·∫ [k₀+k₁·u ⊲ y ⊲ k₀+k₁·l]·V((y-k₀)·k₁⁻¹, y)` and
`[k₁=0]·∫ [l ⊲ x ⊲ u]·V(x, k₀)`.

The slope and the constant are terms that are defined. The equation holds
for every definedness pattern of the weight and of the bounds: each part is
the mass of the old weight where its mask holds. -/

noncomputable section
namespace QSym.Distribution.StepSource
open MeasureTheory

/-- The integral of a function at a line of a slope that is not zero. -/
theorem partialIntegral_slope {κ : ℝ} (hκ : κ ≠ 0) (c : ℝ) (f : ℝ → Option ℝ) :
    partialIntegral volume (fun x => f (c + κ * x)) =
      Value.mul (some |κ|⁻¹) (partialIntegral volume f) := by
  have hs := partialIntegral_scaled hκ (-c / κ) f
  have he : (fun y : ℝ => Value.mul (some |κ|) (f (κ * (y - -c / κ)))) =
      fun y => Value.mul (some |κ|) (f (c + κ * y)) := by
    funext y
    congr 2
    field_simp
    ring
  rw [he, partialIntegral_const_mul (abs_ne_zero.2 hκ)] at hs
  have ha : |κ| ≠ 0 := abs_ne_zero.2 hκ
  rw [← hs]
  cases partialIntegral volume (fun x => f (c + κ * x)) with
  | none => rfl
  | some p =>
    show some p = some (|κ|⁻¹ * (|κ| * p))
    rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]

private theorem compare_slope_pos (t : Bool) {κ : ℝ} (hκ : 0 < κ) (c : ℝ) (l : Option ℝ)
    (x : ℝ) :
    compare t (Value.add (some c) (Value.mul (some κ) l)) (some (c + κ * x)) =
        compare t l (some x) ∧
      compare t (some (c + κ * x)) (Value.add (some c) (Value.mul (some κ) l)) =
        compare t (some x) l := by
  cases l with
  | none => cases t <;> exact ⟨rfl, rfl⟩
  | some l =>
    have h1 : c + κ * l < c + κ * x ↔ l < x := by
      rw [add_lt_add_iff_left, mul_lt_mul_left hκ]
    have h2 : c + κ * l ≤ c + κ * x ↔ l ≤ x := by
      rw [add_le_add_iff_left, mul_le_mul_left hκ]
    have h3 : c + κ * x < c + κ * l ↔ x < l := by
      rw [add_lt_add_iff_left, mul_lt_mul_left hκ]
    have h4 : c + κ * x ≤ c + κ * l ↔ x ≤ l := by
      rw [add_le_add_iff_left, mul_le_mul_left hκ]
    cases t <;> simp [compare, Value.lt, Value.le, Value.add, Value.mul, h1, h2, h3, h4]

private theorem compare_slope_neg (t : Bool) {κ : ℝ} (hκ : κ < 0) (c : ℝ) (l : Option ℝ)
    (x : ℝ) :
    compare t (some (c + κ * x)) (Value.add (some c) (Value.mul (some κ) l)) =
        compare t l (some x) ∧
      compare t (Value.add (some c) (Value.mul (some κ) l)) (some (c + κ * x)) =
        compare t (some x) l := by
  cases l with
  | none => cases t <;> exact ⟨rfl, rfl⟩
  | some l =>
    have h1 : c + κ * x < c + κ * l ↔ l < x := by
      rw [add_lt_add_iff_left, mul_lt_mul_left_of_neg hκ]
    have h2 : c + κ * x ≤ c + κ * l ↔ l ≤ x := by
      rw [add_le_add_iff_left, mul_le_mul_left_of_neg hκ]
    have h3 : c + κ * l < c + κ * x ↔ x < l := by
      rw [add_lt_add_iff_left, mul_lt_mul_left_of_neg hκ]
    have h4 : c + κ * l ≤ c + κ * x ↔ x ≤ l := by
      rw [add_le_add_iff_left, mul_le_mul_left_of_neg hκ]
    cases t <;> simp [compare, Value.lt, Value.le, Value.add, Value.mul, h1, h2, h3, h4]

/-- The axis back from the line, where the slope is not zero. -/
private theorem back_slope {κ : ℝ} (hκ : κ ≠ 0) (c x : ℝ) :
    Value.mul (Value.add (some (c + κ * x)) (Value.mul (some (-1 : ℝ)) (some c)))
      (Value.inv (some κ)) = some x := by
  have h : Value.inv (some κ) = some κ⁻¹ := by simp [Value.inv, hκ]
  rw [h]
  show some ((c + κ * x + -1 * c) * κ⁻¹) = some x
  congr 1
  field_simp

/-- The guard of the bounds at a positive slope: the bounds go along. -/
private theorem intervalGuard_slope_pos (swap sl su : Bool) {κ : ℝ} (hκ : 0 < κ) (c : ℝ)
    (l u : Option ℝ) (x : ℝ) :
    intervalGuard swap sl su (Value.add (some c) (Value.mul (some κ) l))
        (Value.add (some c) (Value.mul (some κ) u)) (c + κ * x) =
      intervalGuard swap sl su l u x := by
  cases swap <;>
    simp only [intervalGuard, (compare_slope_pos sl hκ c l x).1, (compare_slope_pos su hκ c u x).2]

/-- At a negative slope they are exchanged, and so are the two comparisons. -/
private theorem intervalGuard_slope_neg (swap sl su : Bool) {κ : ℝ} (hκ : κ < 0) (c : ℝ)
    (l u : Option ℝ) (x : ℝ) :
    intervalGuard (!swap) su sl (Value.add (some c) (Value.mul (some κ) u))
        (Value.add (some c) (Value.mul (some κ) l)) (c + κ * x) =
      intervalGuard swap sl su l u x := by
  cases swap <;>
    simp only [intervalGuard, Bool.not_false, Bool.not_true,
      (compare_slope_neg sl hκ c l x).1, (compare_slope_neg su hκ c u x).2]

end QSym.Distribution.StepSource

namespace QSym.Distribution.DensityProgram
open MeasureTheory StepSource

/-- The mass of a weight between two bounds that mentions the axis at a line,
`V x (k₀ + k₁·x)`: by the sign of the slope, the mass of `V` at the line as
its axis between the bounds taken along, over the slope; the same between
the bounds exchanged, over the negated slope; or the mass of the weight with
the constant for the line. `z` and `m` are the literals zero and minus
one. -/
theorem mass_sloped (swap sl su : Bool) (V : Option ℝ → Option ℝ → Option ℝ)
    {f φ : ℝ → Option ℝ} {k0 k1 l u z m : Option ℝ} {d0 d1 : Option Bool}
    (hf : ∀ x, f x = Value.mask (intervalGuard swap sl su l u x) (V (some x) (φ x)))
    (hφ : Quadratic φ (some k0) (some k1) none)
    (h0 : Domain.Correct k0 d0) (hd0 : d0 = some true)
    (h1 : Domain.Correct k1 d1) (hd1 : d1 = some true)
    (hz : z = some (Numeric.denote (s := .real) (0 : ℚ)))
    (hm : m = some (Numeric.denote (s := .real) (-1 : ℚ))) :
    massValue (DensityProgram.weight f .lebesgue).presentation =
      Value.add (Value.add
        (Value.mask (Value.lt z k1) (Value.mul (Value.inv k1)
          (massValue (DensityProgram.weight (fun y : ℝ => Value.mask
            (intervalGuard swap sl su (Value.add k0 (Value.mul k1 l))
              (Value.add k0 (Value.mul k1 u)) y)
            (V (Value.mul (Value.add (some y) (Value.mul m k0)) (Value.inv k1)) (some y)))
            .lebesgue).presentation)))
        (Value.mask (Value.lt k1 z) (Value.mul (Value.inv (Value.mul m k1))
          (massValue (DensityProgram.weight (fun y : ℝ => Value.mask
            (intervalGuard (!swap) su sl (Value.add k0 (Value.mul k1 u))
              (Value.add k0 (Value.mul k1 l)) y)
            (V (Value.mul (Value.add (some y) (Value.mul m k0)) (Value.inv k1)) (some y)))
            .lebesgue).presentation))))
        (Value.mask (Value.not (Value.nonzero k1))
          (massValue (DensityProgram.weight (fun x : ℝ => Value.mask
            (intervalGuard swap sl su l u x) (V (some x) k0)) .lebesgue).presentation)) := by
  obtain ⟨c, rfl⟩ : ∃ c, k0 = some c := by
    cases k0 with
    | none => rw [hd0] at h0; simp [Domain.Correct] at h0
    | some c => exact ⟨c, rfl⟩
  obtain ⟨κ, rfl⟩ : ∃ κ, k1 = some κ := by
    cases k1 with
    | none => rw [hd1] at h1; simp [Domain.Correct] at h1
    | some κ => exact ⟨κ, rfl⟩
  have hZ : z = some (0 : ℝ) := by rw [hz]; simp [Numeric.denote]
  have hM : m = some (-1 : ℝ) := by rw [hm]; simp [Numeric.denote]
  subst hZ hM
  have hφx : ∀ x, φ x = some (c + κ * x) := by
    intro x
    rw [hφ.equation]
    simp [coefValue, Value.add, Value.mul]
  have hfun : f = fun x => Value.mask (intervalGuard swap sl su l u x)
      (V (some x) (some (c + κ * x))) :=
    funext fun x => by rw [hf, hφx]
  have hw : ∀ w : ℝ → Option ℝ,
      massValue (DensityProgram.weight w .lebesgue).presentation = partialIntegral volume w := by
    intro w
    rw [mass_bridge, DensityProgram.mass, Model.densityMassValue_eq]
    have he : (DensityProgram.weight w .lebesgue).density = w := by
      funext x
      simp only [DensityProgram.density, Value.mul_one_left]
    rw [he]
    rfl
  simp only [hw]
  rw [hfun]
  have mf : ∀ x : Option ℝ, Value.mask (some false) x = some 0 := fun _ => rfl
  have mt : ∀ x : Option ℝ, Value.mask (some true) x = x := fun _ => rfl
  rcases lt_trichotomy κ 0 with hκ | hκ | hκ
  · -- A negative slope: the bounds are exchanged.
    have hs := partialIntegral_slope hκ.ne c (fun y : ℝ => Value.mask
      (intervalGuard (!swap) su sl (Value.add (some c) (Value.mul (some κ) u))
        (Value.add (some c) (Value.mul (some κ) l)) y)
      (V (Value.mul (Value.add (some y) (Value.mul (some (-1 : ℝ)) (some c)))
        (Value.inv (some κ))) (some y)))
    simp only [intervalGuard_slope_neg swap sl su hκ c l u, back_slope hκ.ne c] at hs
    have h1' : Value.lt (some (0 : ℝ)) (some κ) = some false := by
      simp [Value.lt, not_lt.2 hκ.le]
    have h2' : Value.lt (some κ) (some (0 : ℝ)) = some true := by simp [Value.lt, hκ]
    have h3' : Value.not (Value.nonzero (some κ)) = some false := by
      simp [Value.not, Value.nonzero, hκ.ne]
    have h4' : Value.inv (Value.mul (some (-1 : ℝ)) (some κ)) = some (-κ)⁻¹ := by
      have : -κ ≠ 0 := neg_ne_zero.2 hκ.ne
      simp [Value.inv, Value.mul, this]
    rw [hs, abs_of_neg hκ, h1', h2', h3', h4', mf, mf, mt, Value.add_zero_left,
      Value.add_zero_right]
  · -- No slope: the line is the constant.
    subst hκ
    have h1' : Value.lt (some (0 : ℝ)) (some (0 : ℝ)) = some false := by simp [Value.lt]
    have h3' : Value.not (Value.nonzero (some (0 : ℝ))) = some true := by
      simp [Value.not, Value.nonzero]
    simp only [zero_mul, add_zero]
    rw [h1', h3', mf, mf, mt, Value.add_zero_left, Value.add_zero_left]
  · -- A positive slope: the bounds go along.
    have hs := partialIntegral_slope hκ.ne' c (fun y : ℝ => Value.mask
      (intervalGuard swap sl su (Value.add (some c) (Value.mul (some κ) l))
        (Value.add (some c) (Value.mul (some κ) u)) y)
      (V (Value.mul (Value.add (some y) (Value.mul (some (-1 : ℝ)) (some c)))
        (Value.inv (some κ))) (some y)))
    simp only [intervalGuard_slope_pos swap sl su hκ c l u, back_slope hκ.ne' c] at hs
    have h1' : Value.lt (some (0 : ℝ)) (some κ) = some true := by simp [Value.lt, hκ]
    have h2' : Value.lt (some κ) (some (0 : ℝ)) = some false := by
      simp [Value.lt, not_lt.2 hκ.le]
    have h3' : Value.not (Value.nonzero (some κ)) = some false := by
      simp [Value.not, Value.nonzero, hκ.ne']
    have h4' : Value.inv (some κ) = some κ⁻¹ := by simp [Value.inv, hκ.ne']
    rw [hs, abs_of_pos hκ, h1', h2', h3', h4', mt, mf, mf, Value.add_zero_right,
      Value.add_zero_right]

end QSym.Distribution.DensityProgram
