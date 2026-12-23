import QSym.DistributionRatio

/-!
A factor of a weight that does not mention the axis leaves the integral.
Where it is zero the integral is zero, if the rest of the weight exists
everywhere, and otherwise it is that factor times the integral of the rest,
which is missing with it.
-/

open MeasureTheory
namespace QSym.Distribution.StepSource

/-- A weight that is `c` times another at every point, where `c` does not
mention the axis. -/
def Factored (c : Option ℝ) (w f : ℝ → Option ℝ) : Prop := ∀ x, w x = Value.mul c (f x)

theorem Factored.front (c : Option ℝ) (f : ℝ → Option ℝ) : Factored c (fun x => Value.mul c (f x)) f :=
  fun _ => rfl

theorem Factored.behind (c : Option ℝ) (f : ℝ → Option ℝ) : Factored c (fun x => Value.mul (f x) c) f :=
  fun x => by
  show Value.mul (f x) c = Value.mul c (f x)
  generalize f x = u
  cases c <;> cases u <;> simp [Value.mul, mul_comm]

theorem Factored.left {c : Option ℝ} {w f : ℝ → Option ℝ} (d : ℝ → Option ℝ) (h : Factored c w f) :
    Factored c (fun x => Value.mul (d x) (w x)) (fun x => Value.mul (d x) (f x)) := fun x => by
  show Value.mul (d x) (w x) = Value.mul c (Value.mul (d x) (f x))
  rw [h x]
  generalize f x = u, d x = v
  cases c <;> cases v <;> cases u <;> simp [Value.mul, mul_left_comm]

theorem Factored.right {c : Option ℝ} {w f : ℝ → Option ℝ} (d : ℝ → Option ℝ) (h : Factored c w f) :
    Factored c (fun x => Value.mul (w x) (d x)) (fun x => Value.mul (f x) (d x)) := fun x => by
  show Value.mul (w x) (d x) = Value.mul c (Value.mul (f x) (d x))
  rw [h x]
  generalize f x = u, d x = v
  cases c <;> cases v <;> cases u <;> simp [Value.mul, mul_assoc]

theorem Factored.add {c : Option ℝ} {w₁ w₂ f₁ f₂ : ℝ → Option ℝ} (h₁ : Factored c w₁ f₁) (h₂ : Factored c w₂ f₂) :
    Factored c (fun x => Value.add (w₁ x) (w₂ x)) (fun x => Value.add (f₁ x) (f₂ x)) := fun x => by
  show Value.add (w₁ x) (w₂ x) = Value.mul c (Value.add (f₁ x) (f₂ x))
  rw [h₁ x, h₂ x]
  generalize f₁ x = u, f₂ x = v
  cases c <;> cases u <;> cases v <;> simp [Value.mul, Value.add, mul_add]

/-- Out of a mask a factor comes that exists: where the mask is zero the
product with the factor is zero as well. -/
theorem Factored.mask {c : Option ℝ} (hc : Value.Defined c) {w f : ℝ → Option ℝ} (g : ℝ → Option Bool)
    (h : Factored c w f) :
    Factored c (fun x => Value.mask (g x) (w x)) (fun x => Value.mask (g x) (f x)) := fun x => by
  obtain ⟨γ, rfl⟩ := hc
  show Value.mask (g x) (w x) = Value.mul (some γ) (Value.mask (g x) (f x))
  rw [h x]
  generalize f x = u, g x = b
  rcases b with _ | _ | _ <;> cases u <;> simp [Value.mul, Value.mask]

/-- A factor that does not mention the axis leaves an integral. Where it is
zero the integral is zero, as the rest of the weight exists everywhere, and
the rest need not be integrable: the factor stands under the test that it is
not zero. -/
theorem Factored.integral {c : Option ℝ} {w f : ℝ → Option ℝ}
    (hd : ∀ x, Value.Defined (Value.mul c (f x))) (h : Value.Defined c → Factored c w f) :
    partialIntegral volume w =
      Value.mask (Value.nonzero c) (Value.mul c (partialIntegral volume f)) := by
  have both : ∀ x, Value.Defined c ∧ Value.Defined (f x) := fun x => by
    obtain ⟨v, hv⟩ := hd x
    cases c with
    | none => cases hv
    | some γ => cases hf : f x with
      | none => rw [hf] at hv; cases hv
      | some t => exact ⟨⟨γ, rfl⟩, ⟨t, rfl⟩⟩
  have hw := h (both 0).1
  obtain ⟨γ, rfl⟩ := (both 0).1
  rw [show w = fun x => Value.mul (some γ) (f x) from funext hw]
  by_cases hγ : γ = 0
  · subst hγ
    rw [partialIntegral_zero (fun x => by
      obtain ⟨t, ht⟩ := (both x).2
      show Value.mul (some 0) (f x) = some 0
      rw [ht]; simp [Value.mul])]
    simp [Value.nonzero, Value.mask]
  · rw [partialIntegral_const_mul hγ]
    simp [Value.nonzero, Value.mask, hγ]

/-- A factor that is not zero leaves an integral with nothing asked of the
rest of the weight: the two integrals are missing together. -/
theorem Factored.integral_nonzero {c : Option ℝ} {w f : ℝ → Option ℝ} (hc : Value.nonzero c = some true)
    (h : Value.Defined c → Factored c w f) :
    partialIntegral volume w = Value.mul c (partialIntegral volume f) := by
  cases c with
  | none => cases hc
  | some γ =>
    have hγ : γ ≠ 0 := by simpa [Value.nonzero] using hc
    rw [show w = fun x => Value.mul (some γ) (f x) from funext (h ⟨γ, rfl⟩), partialIntegral_const_mul hγ]

/-- That a condition fails or another holds is the other where it holds. -/
theorem holds_given {g e : Option Bool} (hg : g = some true) (h : Value.or (Value.not g) e = some true) :
    e = some true := by
  subst hg
  exact h

/-- What exists under a mask exists where the mask does. -/
theorem defined_given {g : Option Bool} {v : Option ℝ} (hg : g = some true) (h : Value.Defined (Value.mask g v)) :
    Value.Defined v := by
  subst hg
  simpa [Value.mask] using h

end QSym.Distribution.StepSource

namespace QSym.Distribution.DensityProgram

private theorem mass_line (v : ℝ → Option ℝ) :
    massValue (DensityProgram.weight v .lebesgue).presentation = partialIntegral volume v := by
  rw [mass_bridge, DensityProgram.mass, Model.densityMassValue_eq]
  have he : (DensityProgram.weight v .lebesgue).density = v := by
    funext x
    simp only [DensityProgram.density, Value.mul_one_left]
  rw [he]
  rfl

theorem mass_factor_masked {c : Option ℝ} {w f : ℝ → Option ℝ}
    (hd : ∀ x, Value.Defined (Value.mul c (f x))) (h : Value.Defined c → StepSource.Factored c w f) :
    massValue (DensityProgram.weight w .lebesgue).presentation =
      Value.mask (Value.nonzero c) (Value.mul c (massValue (DensityProgram.weight f .lebesgue).presentation)) := by
  rw [mass_line, mass_line]
  exact StepSource.Factored.integral hd h

theorem mass_factor_nonzero {c : Option ℝ} {w f : ℝ → Option ℝ}
    (hc : Value.nonzero c = some true) (h : Value.Defined c → StepSource.Factored c w f) :
    massValue (DensityProgram.weight w .lebesgue).presentation =
      Value.mul c (massValue (DensityProgram.weight f .lebesgue).presentation) := by
  rw [mass_line, mass_line]
  exact StepSource.Factored.integral_nonzero hc h

end QSym.Distribution.DensityProgram
