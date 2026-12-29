import QSym.BoxPolar
import QSym.BoxMoment
import QSym.UniformLaw
import QSym.RawObservation
import QSym.DistributionBindObservation

/-! Observations of the distance between independent uniform points.
The strict integrals are evaluated in source order. Local bounds on compact
sets ensure every inner test exists, even at points outside the support
of the outer draw. Only then is the total integral changed to polar form. -/
noncomputable section
namespace QSym.Distribution.BoxRadius
open MeasureTheory Set Real

def four (l h u v i j k m : ℝ) (r : ((ℝ × ℝ) × ℝ) × ℝ → ℝ) : Option (D ℝ) :=
  bindValue (Convolution.law (Uniform.pdf l h)) (some fun x =>
    bindValue (Convolution.law (Uniform.pdf u v)) (some fun y =>
      bindValue (Convolution.law (Uniform.pdf i j)) (some fun z =>
        bindValue (Convolution.law (Uniform.pdf k m)) (some fun w =>
          some (.dirac (r (((x,y),z),w)))))))

def model (l h u v : ℝ) : Option (D ℝ) :=
  bindValue (Convolution.law (Uniform.pdf l h)) (some fun x =>
    bindValue (Convolution.law (Uniform.pdf l h)) (some fun y =>
      bindValue (Convolution.law (Uniform.pdf u v)) (some fun z =>
        bindValue (Convolution.law (Uniform.pdf u v)) (some fun w =>
          some (.dirac (√((x-y)^2+(z-w)^2)))))))

def density (a b : ℝ) :=
  (Ioo 0 (√(a^2+b^2))).indicator (fun r => 4/(a^2*b^2) * (r * angle a b r))

private def average (l h : ℝ) (f : ℝ → ℝ) := (h-l)⁻¹ * ∫ x in Icc l h, f x

structure Controlled {α : Type} [TopologicalSpace α] [MeasurableSpace α]
    (g : α → ℝ) : Prop where
  meas : Measurable g
  bound : ∀ s, IsCompact s → ∃ C, ∀ x ∈ s, ‖g x‖ ≤ C

theorem Controlled.on_interval {g : ℝ → ℝ} (hg : Controlled g) (l h : ℝ) :
    IntegrableOn g (Icc l h) := by
  obtain ⟨C,hC⟩ := hg.bound _ (isCompact_Icc (a := l) (b := h))
  exact Measure.integrableOn_of_bounded measure_Icc_lt_top.ne hg.meas.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Icc).mono hC)

theorem Controlled.section_at {α : Type} [TopologicalSpace α] [MeasurableSpace α]
    {g : α × ℝ → ℝ} (hg : Controlled g) (p : α) :
    Controlled (fun x => g (p,x)) := by
  refine ⟨hg.meas.comp (measurable_const.prodMk measurable_id), fun s hs => ?_⟩
  obtain ⟨C,hC⟩ := hg.bound _ (isCompact_singleton (x := p) |>.prod hs)
  exact ⟨C,fun x hx => hC (p,x) ⟨rfl,hx⟩⟩

theorem Controlled.comp_continuous {α β : Type} [TopologicalSpace α] [TopologicalSpace β]
    [MeasurableSpace α] [MeasurableSpace β] [OpensMeasurableSpace α] [BorelSpace β]
    {f : β → ℝ} (hf : Controlled f) {g : α → β} (hg : Continuous g) :
    Controlled (fun x => f (g x)) := by
  refine ⟨hf.meas.comp hg.measurable, fun s hs => ?_⟩
  obtain ⟨C,hC⟩ := hf.bound _ (hs.image hg)
  exact ⟨C,fun x hx => hC _ ⟨x,hx,rfl⟩⟩

theorem Controlled.integral_right {α : Type} [TopologicalSpace α] [MeasurableSpace α]
    {g : α × ℝ → ℝ} (hg : Controlled g) (l h : ℝ) :
    Controlled (fun p => ∫ x in Icc l h, g (p,x)) := by
  have mi := hg.meas.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Icc l h))
  refine ⟨mi.measurable, fun s hs => ?_⟩
  obtain ⟨C,hC⟩ := hg.bound _ (hs.prod (isCompact_Icc (a := l) (b := h)))
  exact ⟨C * volume.real (Icc l h),fun p hp =>
    norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top (fun x hx => hC (p,x) ⟨hp,hx⟩)⟩

private theorem Controlled.avg {α : Type} [TopologicalSpace α] [MeasurableSpace α]
    {g : α × ℝ → ℝ} (hg : Controlled g) (l h : ℝ) :
    Controlled (fun p => average l h (fun x => g (p,x))) := by
  have hi := hg.integral_right l h
  refine ⟨hi.meas.const_mul _, fun s hs => ?_⟩
  obtain ⟨C,hC⟩ := hi.bound _ hs
  refine ⟨‖(h-l)⁻¹‖ * C,fun p hp => ?_⟩
  rw [average, norm_mul]
  exact mul_le_mul_of_nonneg_left (hC p hp) (norm_nonneg _)

private theorem step {l h : ℝ} {k : ℝ → Option (D ℝ)} {f g : ℝ → ℝ} (hg : Controlled g)
    (rows : ∀ x, RawIntegral (k x) f (g x)) :
    RawIntegral (bindValue (Convolution.law (Uniform.pdf l h)) (some k)) f (average l h g) := by
  let p : D ℝ := .density (fun x => some (Uniform.pdf l h x)) some
  unfold RawIntegral at rows ⊢
  refine (integrate_bind p k (fun x => some (f x))).trans ?_
  simp_rw [rows]
  change partialIntegral volume (fun x => some (Uniform.pdf l h x * g x)) = _
  have hi : Integrable (fun x => Uniform.pdf l h x * g x) := by
    simp only [Uniform.pdf, ← indicator_mul_left]
    exact (integrable_indicator_iff measurableSet_Icc).mpr
      (Integrable.const_mul (hg.on_interval l h) _)
  rw [Convolution.partial_of_integrable hi]
  simp only [Uniform.pdf, ← indicator_mul_left, integral_indicator measurableSet_Icc,
    integral_const_mul, average]

/-- The common observation after ordering the four interval integrals. -/
def Samples (d : Option (D ℝ)) (l h u v : ℝ) : Prop :=
  ∀ f : ℝ → ℝ, Controlled f →
    RawIntegral d f (1/((h-l)^2*(v-u)^2) *
      (∫ x in Icc l h, ∫ y in Icc l h, ∫ z in Icc u v, ∫ w in Icc u v,
        f (√((x-y)^2+(z-w)^2))))

/-- Integrate arbitrary continuous readouts in the actual order of the four
draws. Compact bounds are preserved at each step, without imposing a global
bound on the terminal score. -/
theorem sampleFour (l h u v i j k m : ℝ) (r : ((ℝ × ℝ) × ℝ) × ℝ → ℝ)
    (cr : Continuous r) (f : ℝ → ℝ) (hf : Controlled f) :
    RawIntegral (four l h u v i j k m r) f (1/((h-l)*(v-u)*(j-i)*(m-k)) *
      (∫ x in Icc l h, ∫ y in Icc u v, ∫ z in Icc i j, ∫ w in Icc k m,
        f (r (((x,y),z),w)))) := by
  have h4 := hf.comp_continuous cr
  have h3 := h4.avg k m
  have h2 := h3.avg i j
  have h1 := h2.avg u v
  let g (x : ℝ) := average u v fun y => average i j fun z =>
    average k m fun w => f (r (((x,y),z),w))
  have eq : RawIntegral (four l h u v i j k m r) f (average l h g) := by
    refine step h1 fun x => step (h2.section_at x) fun y =>
      step (h3.section_at (x,y)) fun z => step (h4.section_at ((x,y),z)) fun w => ?_
    rfl
  unfold RawIntegral at eq ⊢
  refine eq.trans (congrArg some ?_)
  simp only [g, average, integral_const_mul, one_div, mul_inv, mul_assoc]

theorem sample (l h u v : ℝ) : Samples (model l h u v) l h u v := by
  intro f hf
  let r : ((ℝ × ℝ) × ℝ) × ℝ → ℝ :=
    fun p => √((p.1.1.1-p.1.1.2)^2+(p.1.2-p.2)^2)
  have cr : Continuous r := by unfold r; fun_prop
  simpa only [model, four, r, sq, mul_assoc] using sampleFour l h l h u v u v r cr f hf

theorem density_integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (density a b) := by
  have hc : Continuous (fun r => 4/(a^2*b^2) * (r * angle a b r)) :=
    continuous_const.mul (continuous_id.mul (continuous_angle ha hb))
  exact (integrable_indicator_iff measurableSet_Ioo).mpr
    (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self)

variable {l h u v : ℝ} {d : Option (D ℝ)}

theorem Samples.law (s : Samples d l h u v) (ha : l < h) (hb : u < v) :
    BoundedEq d (Convolution.law (density (h-l) (v-u))) := by
  rintro f hm ⟨C,hC⟩
  have hf : Controlled f := ⟨hm,fun _ _ => ⟨C,fun x _ => hC x⟩⟩
  have hi : Integrable (fun x => density (h-l) (v-u) x * f x) :=
    ((density_integrable (sub_pos.mpr ha) (sub_pos.mpr hb)).bdd_mul
      hm.aestronglyMeasurable ⟨C,hC⟩).congr
        (Filter.Eventually.of_forall fun _ => mul_comm _ _)
  have eq := s f hf
  unfold RawIntegral at eq
  refine eq.trans ?_
  change _ = partialIntegral volume (fun x => some (density (h-l) (v-u) x * f x))
  rw [Convolution.partial_of_integrable hi, radius ha hb f hm hC]
  apply congrArg some
  simp only [density, ← indicator_mul_left, integral_indicator measurableSet_Ioo,
    mul_assoc, integral_const_mul]
  ring

theorem Samples.mass (s : Samples d l h u v) (ha : l < h) (hb : u < v) :
    massValue d = some 1 := by
  have hg : Controlled (fun _ : ℝ => (1:ℝ)) :=
    ⟨measurable_const,fun _ _ => ⟨‖(1:ℝ)‖,fun _ _ => le_rfl⟩⟩
  have eq := s _ hg
  unfold RawIntegral at eq
  refine eq.trans (congrArg some ?_)
  simp only [setIntegral_const, Real.volume_real_Icc_of_le ha.le,
    Real.volume_real_Icc_of_le hb.le, smul_eq_mul, mul_one]
  have ha' := sub_pos.mpr ha
  have hb' := sub_pos.mpr hb
  field_simp
  ring

private theorem difference_sq {a b x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    (x-y)^2 ≤ (b-a)^2 := by
  obtain ⟨hx,hx'⟩ := hx
  obtain ⟨hy,hy'⟩ := hy
  rw [sq_le_sq, abs_of_nonneg (sub_nonneg.mpr (hx.trans hx'))]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem Samples.first (s : Samples d l h u v) (ha : l < h) (hb : u < v) :
    RawIntegral d (fun x => x) (mean (h-l) (v-u)) := by
  have hg : Controlled (fun x : ℝ => x) :=
    ⟨measurable_id,fun _ hs => hs.exists_bound_of_continuousOn continuous_id.continuousOn⟩
  have eq := s _ hg
  unfold RawIntegral at eq ⊢
  refine eq.trans (congrArg some ?_)
  let D := √((h-l)^2+(v-u)^2)
  let clip (x : ℝ) := min D |x|
  have hm : Measurable clip := by unfold clip; fun_prop
  have hC (x : ℝ) : ‖clip x‖ ≤ D := by
    have hx : 0 ≤ clip x := le_min (sqrt_nonneg _) (abs_nonneg _)
    rw [Real.norm_of_nonneg hx]
    exact min_le_left _ _
  have same :
      (∫ x in Icc l h, ∫ y in Icc l h, ∫ z in Icc u v, ∫ w in Icc u v,
        √((x-y)^2+(z-w)^2)) =
      ∫ x in Icc l h, ∫ y in Icc l h, ∫ z in Icc u v, ∫ w in Icc u v,
        clip (√((x-y)^2+(z-w)^2)) := by
    refine setIntegral_congr_fun measurableSet_Icc fun x hx =>
      setIntegral_congr_fun measurableSet_Icc fun y hy =>
      setIntegral_congr_fun measurableSet_Icc fun z hz =>
      setIntegral_congr_fun measurableSet_Icc fun w hw => ?_
    unfold clip
    rw [abs_of_nonneg (sqrt_nonneg _), min_eq_right
      (sqrt_le_sqrt (add_le_add (difference_sq hx hy) (difference_sq hz hw)))]
  rw [same, radius ha hb clip hm hC, ← mul_assoc,
    show 1/((h-l)^2*(v-u)^2) * 4 = 4/((h-l)^2*(v-u)^2) by ring,
    ← moment (sub_pos.mpr ha) (sub_pos.mpr hb)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  unfold clip
  rw [abs_of_pos hx.1, min_eq_right hx.2.le]
  ring

theorem law (ha : l < h) (hb : u < v) :
    BoundedEq (model l h u v) (Convolution.law (density (h-l) (v-u))) :=
  (sample l h u v).law ha hb

theorem mass (ha : l < h) (hb : u < v) : massValue (model l h u v) = some 1 :=
  (sample l h u v).mass ha hb

theorem first (ha : l < h) (hb : u < v) :
    RawIntegral (model l h u v) (fun x => x) (mean (h-l) (v-u)) :=
  (sample l h u v).first ha hb

#qsym_check_axioms law
#qsym_check_axioms mass
#qsym_check_axioms first
end QSym.Distribution.BoxRadius
