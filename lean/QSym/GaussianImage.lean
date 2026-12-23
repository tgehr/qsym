import QSym.GaussianPosterior
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Interpret chains of Gaussian draws as measurable images of independent
centred noises. The representation works for arbitrary measurable output
maps, including outputs that forget latent coordinates. -/
noncomputable section
namespace QSym.Distribution.Gaussian.Posterior
open MeasureTheory Projected

variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β]

def Represented (q : Option (D α)) : Prop :=
  ∃ μ : Measure α, IsFiniteMeasure μ ∧ ∀ f : α → ℝ, Measurable f →
    (∃ C, ∀ x, ‖f x‖ ≤ C) → pair q f = some (∫ x, f x ∂μ)

/-- An image with a parameter for previous draws. The noise space and
its law are independent of the parameter. -/
def ParamImage (q : β → Option (D α)) : Prop :=
  ∃ (σ : Type) (_ : MeasurableSpace σ) (μ : Measure σ) (g : β × σ → α),
    IsProbabilityMeasure μ ∧ Measurable g ∧
      ∀ (b : β) (f : α → ℝ), Measurable f → (∃ C, ∀ x, ‖f x‖ ≤ C) →
        pair (q b) f = some (∫ w, f (g (b,w)) ∂μ)

theorem represented {q : Option (D α)} (h : ParamImage (fun _ : Unit => q)) :
    Represented q := by
  obtain ⟨σ, _, μ, g, hμ, hg, he⟩ := h
  have hm : Measurable (fun w => g ((),w)) := hg.comp (measurable_const.prodMk measurable_id)
  refine ⟨μ.map (fun w => g ((),w)), inferInstance, fun f hf hb => ?_⟩
  rw [integral_map hm.aemeasurable hf.aestronglyMeasurable]
  exact he () f hf hb

theorem imagePoint {p : β → α} (hp : Measurable p) :
    ParamImage (fun b => point (p b)) := by
  refine ⟨Unit, inferInstance, Measure.dirac (), fun z => p z.1,
    inferInstance, hp.comp measurable_fst, ?_⟩
  intro b f _ _
  rw [integral_dirac]
  rfl

private def noise (v : ℝ) := volume.withDensity (fun z => ENNReal.ofReal (pdf 0 v z))

private theorem noise_probability {v : ℝ} (hv : 0 < v) : IsProbabilityMeasure (noise v) := by
  have h : 0 ≤ᵐ[volume] pdf 0 v :=
    Filter.Eventually.of_forall fun z => show 0 ≤ pdf 0 v z by unfold pdf; positivity
  constructor
  rw [noise, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable 0 hv) h, integral 0 hv, ENNReal.ofReal_one]

private theorem noise_pair {v : ℝ} (hv : 0 < v) {u : ℝ → ℝ} (hu : Measurable u)
    (hb : ∃ C, ∀ x, ‖u x‖ ≤ C) :
    Affine.expect 0 v (fun x => some (u x)) = some (∫ z, u z ∂noise v) := by
  have hi : Integrable (fun z => pdf 0 v z * u z) :=
    ((integrable 0 hv).bdd_mul hu.aestronglyMeasurable hb).congr
      (Filter.Eventually.of_forall fun z => mul_comm _ _)
  have hp (z : ℝ) : 0 ≤ pdf 0 v z := by unfold pdf; positivity
  have hm : Measurable (fun z => ENNReal.ofReal (pdf 0 v z)) := by unfold pdf; fun_prop
  change partialIntegral volume (fun z => some (pdf 0 v z * u z)) = _
  rw [Convolution.partial_of_integrable hi, noise,
    integral_withDensity_eq_integral_toReal_smul hm
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) u]
  simp only [ENNReal.toReal_ofReal (hp _), smul_eq_mul]

theorem imageDraw {m : β → ℝ} {v : ℝ} {k : β → ℝ → Option (D α)}
    (hm : Measurable m) (hv : 0 < v) (hk : ParamImage (fun z : β × ℝ => k z.1 z.2)) :
    ParamImage (fun b => draw (m b) v (k b)) := by
  obtain ⟨σ, _, μ, g, hμ, hg, he⟩ := hk
  letI := noise_probability hv
  let out (z : β × ℝ × σ) := g ((z.1, z.2.1 + m z.1), z.2.2)
  have ho : Measurable out := by unfold out; fun_prop
  refine ⟨ℝ × σ, inferInstance, (noise v).prod μ, out, inferInstance, ho, ?_⟩
  intro b f hf hb
  obtain ⟨C,hC⟩ := hb
  let F (z : ℝ × σ) := f (out (b,z))
  have hF : Measurable F := hf.comp (ho.comp (measurable_const.prodMk measurable_id))
  have hi : Integrable F ((noise v).prod μ) :=
    (integrable_const C).mono' hF.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => hC _)
  let U (z : ℝ) := ∫ w, F (z,w) ∂μ
  have hU : Measurable U :=
    (StronglyMeasurable.integral_prod_right
      (f := fun z w => F (z,w)) hF.stronglyMeasurable).measurable
  have bound : ∃ C, ∀ z, ‖U z‖ ≤ C := by
    refine ⟨C, fun z => ?_⟩
    have h := norm_integral_le_of_norm_le_const (μ := μ) (f := fun w => F (z,w))
      (Filter.Eventually.of_forall fun w => hC _)
    simpa [U] using h
  have ha := Affine.change_axis 0 (m b) hv one_ne_zero (fun x => pair (k b x) f)
  simp only [one_mul, one_pow, zero_add] at ha
  change pair (draw (m b) v (k b)) f = _
  rw [draw, pairing]
  change Affine.expect (m b) v (fun x => pair (k b x) f) = some (∫ z, F z ∂(noise v).prod μ)
  rw [← ha, integral_prod _ hi]
  have step (z : ℝ) : pair (k b (z + m b)) f = some (U z) := he (b,z+m b) f hf ⟨C,hC⟩
  simp_rw [step]
  exact noise_pair hv hU bound

#qsym_check_axioms represented
#qsym_check_axioms imagePoint
#qsym_check_axioms imageDraw
end QSym.Distribution.Gaussian.Posterior
