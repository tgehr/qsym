import QSym.UniformPartition

/-! A finite linear combination of integrable densities can be presented
as a single density when tested against bounded measurable functions.
The same statements apply to densities that agree almost everywhere,
so a partition need not preserve the convention at individual endpoints. -/
noncomputable section
namespace QSym.Distribution.IntervalSweep
open MeasureTheory

structure Presents (d : Option (D ℝ)) (p : ℝ → ℝ) (m : ℝ) : Prop where
  integrable : Integrable p
  bounded : BoundedEq d (Convolution.law p)
  mass : massValue d = some m

variable {d d' : Option (D ℝ)} {p q y : ℝ → ℝ} {m n : ℝ}

/-- A test stays integrable even if a later addition cancels a summand. -/
private theorem test {f : ℝ → ℝ} (hp : Integrable p) (hf : Measurable f)
    (hb : ∃ C, ∀ x, ‖f x‖ ≤ C) : Integrable (fun x => p x * f x) :=
  (hp.bdd_mul hf.aestronglyMeasurable hb).congr
    (Filter.Eventually.of_forall fun x => mul_comm (f x) (p x))

private theorem pairing {f : ℝ → ℝ} (hp : Integrable p) (hf : Measurable f)
    (hb : ∃ C, ∀ x, ‖f x‖ ≤ C) :
    ((Convolution.law p).bind fun a => integrate a (fun x => some (f x))) =
      some (∫ x, p x * f x) :=
  Convolution.partial_of_integrable (test hp hf hb)

theorem zero : Presents (some .zero) (fun _ => 0) 0 := by
  have hi : Integrable (fun _ : ℝ => (0 : ℝ)) := integrable_zero _ _ _
  refine ⟨hi, ?_, rfl⟩
  intro f hf hb
  rw [pairing hi hf hb]
  simp [integrate]

theorem box (a b : ℝ) (hab : a < b) :
    Presents (Convolution.law (Uniform.pdf a b)) (Uniform.pdf a b) 1 :=
  ⟨Uniform.integrable a b, fun _ _ _ => rfl, Uniform.mass_one hab⟩

theorem weight (a b : ℝ) (hab : a < b) {f : ℝ → Option ℝ}
    (hp : ∀ x, f x = some (Uniform.pdf a b x)) :
    Presents (weightValue (some f) lebesgueValue) (Uniform.pdf a b) 1 := by
  rw [Convolution.weight_law hp]
  exact box a b hab

theorem of_eq (h : BoundedEq d d') (hp : Presents d' p m) : Presents d p m :=
  ⟨hp.integrable, fun f hf hb => (h f hf hb).trans (hp.bounded f hf hb), h.mass.trans hp.mass⟩

theorem alter (hp : Presents d p m) (h : ∀ᵐ x ∂volume, p x = q x) : Presents d q m := by
  have hq := hp.integrable.congr h
  refine ⟨hq, ?_, hp.mass⟩
  intro f hf hb
  rw [hp.bounded f hf hb, pairing hp.integrable hf hb, pairing hq hf hb]
  exact congrArg some (integral_congr_ae (h.mono fun x hx => congrArg (· * f x) hx))

theorem scale (w : ℝ) (h : Presents d p m) :
    Presents (scaleValue (some w) d) (fun x => w * p x) (w * m) := by
  have hi := h.integrable.const_mul w
  refine ⟨hi, ?_, ?_⟩
  · intro f hf hb
    rw [integrate_scaleValue, h.bounded f hf hb, pairing h.integrable hf hb, pairing hi hf hb]
    simp [Value.mul, mul_assoc, integral_const_mul]
  · rw [mass_scaleValue, h.mass]
    rfl

theorem add (h : Presents d p m) (k : Presents d' q n) :
    Presents (addValue d d') (fun x => p x + q x) (m + n) := by
  have hi : Integrable (fun x => p x + q x) := h.integrable.add k.integrable
  refine ⟨hi, ?_, ?_⟩
  · intro f hf hb
    rw [integrate_addValue, h.bounded f hf hb, k.bounded f hf hb,
        pairing h.integrable hf hb, pairing k.integrable hf hb, pairing hi hf hb]
    simp only [add_mul]
    rw [integral_add (test h.integrable hf hb) (test k.integrable hf hb)]
    rfl
  · rw [mass_addValue, h.mass, k.mass]
    rfl

theorem report (h : Presents d p m) (e : ∀ x, p x = y x) :
    BoundedEq d (Convolution.law y) := by
  rw [← funext e]
  exact h.bounded

theorem marked {z : Option (D (D ℝ))} (h : Presents d p m) (e : ∀ x, p x = y x)
    (hz : MarkedBoundedEq z (withFailure d 0)) :
    MarkedBoundedEq z (withFailure (Convolution.law y) 0) := by
  intro f hf hb
  rw [hz f hf hb, Marks.with_failure_zero, Marks.with_failure_zero]
  exact report h e (fun x => f (.dirac x)) hf hb

theorem normalized (h : Presents d p m) (hm : 0 < m) (e : ∀ x, m⁻¹ * p x = y x) :
    BoundedNormalized d (Convolution.law y) :=
  ⟨m, hm, h.mass, report (scale m⁻¹ h) e⟩

theorem marked_normalized {z : Option (D (D ℝ))} (h : Presents d p m) (hm : 0 < m)
    (e : ∀ x, m⁻¹ * p x = y x) (hz : MarkedBoundedEq z (withFailure d 0)) :
    MarkedBoundedNormalized z (withFailure (Convolution.law y) 0) := by
  refine ⟨m, hm, hz.mass.trans (Marks.mass.trans h.mass), ?_⟩
  intro f hf hb
  rw [integrate_scaleValue, hz f hf hb, Marks.with_failure_zero, Marks.with_failure_zero,
    ← integrate_scaleValue]
  exact report (scale m⁻¹ h) e (fun x => f (.dirac x)) hf hb

theorem source_mass (h : Presents d p m) (unit : m = 1) : massValue d = some 1 :=
  h.mass.trans (congrArg some unit)

theorem mass (h : Presents d p m) (e : ∀ x, p x = y x) (unit : m = 1) :
    massValue (Convolution.law y) = some 1 :=
  (report h e).mass.symm.trans (source_mass h unit)

#qsym_check_axioms add
#qsym_check_axioms scale
#qsym_check_axioms alter
#qsym_check_axioms marked
#qsym_check_axioms mass
#qsym_check_axioms normalized
#qsym_check_axioms marked_normalized

end QSym.Distribution.IntervalSweep
