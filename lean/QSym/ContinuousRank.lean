import QSym.GaussianPartition
import QSym.DistributionErrorGaussian

/-! Probability integral transform. Test against *all* bounded measurable
functions, checking both totality of the kernel and the original mass.
No inverse formula or numerical comparison of the two densities is needed. -/
noncomputable section
namespace QSym.Distribution.ContinuousRank
open MeasureTheory Set Filter Topology

variable {F p : ℝ → ℝ}

private theorem image (hd : ∀ x, HasDerivAt F (p x) x) (h : StrictMono F)
    (hl : Tendsto F atBot (𝓝 0)) (hr : Tendsto F atTop (𝓝 1)) :
    F '' univ = Ioo 0 1 := by
  ext y
  constructor
  · rintro ⟨x, _, rfl⟩
    exact ⟨(h.monotone.le_of_tendsto hl (x-1)).trans_lt (h (by linarith)),
      (h (show x < x+1 by linarith)).trans_le (h.monotone.ge_of_tendsto hr _)⟩
  · rintro ⟨hy, hy'⟩
    obtain ⟨a, ha⟩ := (hl.eventually (gt_mem_nhds hy)).exists
    obtain ⟨b, hb⟩ := (hr.eventually (lt_mem_nhds hy')).exists
    have hc : Continuous F := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
    exact image_mono (subset_univ _) (intermediate_value_Ioo
      (h.lt_iff_lt.mp (lt_trans ha hb)).le hc.continuousOn ⟨ha, hb⟩)

/-- Both the cumulative probability and its complement have the same law. -/
def rank (upper : Bool) (x : ℝ) := if upper then 1-x else x

private theorem pairing (upper : Bool) (f : ℝ → ℝ) :
    (∫ x in (0 : ℝ)..1, f (rank upper x)) = ∫ x in (0 : ℝ)..1, f x := by
  cases upper
  · rfl
  · change (∫ x in (0 : ℝ)..1, f (1-x)) = _
    rw [intervalIntegral.integral_comp_sub_left f]
    norm_num

/-- An injective primitive may cover a half-open unit interval. The
endpoints differ by a null set, but the source kernel must still be total
even where its density vanishes. -/
theorem transportOn (upper : Bool) (s : Set ℝ) (F p : ℝ → ℝ) (hs : MeasurableSet s)
    (hd : ∀ x ∈ s, HasDerivAt F (p x) x) (inj : InjOn F s)
    (range : F '' s =ᵐ[volume] Icc 0 1) {q : ℝ → Option ℝ} {k : ℝ → Option (D ℝ)}
    (hq : ∀ x, q x = some (s.indicator (fun t => |p t|) x))
    (hk : ∀ x, k x = some (.dirac (rank upper (s.indicator F x)))) :
    BoundedNormalized (GraphFibre.realBindValue (weightValue (some q) lebesgueValue) (some k))
      (Convolution.law (Uniform.pdf 0 1)) := by
  have hd' := fun x hx => (hd x hx).hasDerivWithinAt (s := s)
  rw [Convolution.weight_law hq]
  have eq : BoundedEq (GraphFibre.realBindValue
      (Convolution.law (s.indicator (fun t => |p t|))) (some k))
      (Convolution.law (Uniform.pdf 0 1)) := by
    intro f hf hb
    have probe := Uniform.Partition.bounded hf hb 0 1
    have hr : Continuous (rank upper) := by
      cases upper
      · exact continuous_id
      · exact continuous_const.sub continuous_id
    obtain ⟨C,hC⟩ := hb
    let g := fun x => f (rank upper x)
    have probe' : IntervalIntegrable g volume 0 1 := Uniform.Partition.bounded
      (hf.comp hr.measurable) ⟨C, fun x => hC _⟩ 0 1
    have int := integrableOn_image_iff_integrableOn_abs_deriv_smul hs hd' inj g
    have pair := integral_image_eq_integral_abs_deriv_smul hs hd' inj g
    simp only [smul_eq_mul] at int pair
    have hi : IntegrableOn g (Icc 0 1) := by
      simpa [intervalIntegrable_iff',uIcc_of_le zero_le_one] using probe'
    have hi' := (integrable_indicator_iff hs).mpr (int.mp (hi.congr_set_ae range))
    have h (x : ℝ) : s.indicator (fun t => |p t|) x * g (s.indicator F x) =
        s.indicator (fun t => |p t| * g (F t)) x := by
      by_cases hx : x ∈ s <;> simp [hx]
    rw [Convolution.applyLaw]
    simp_rw [hk]
    change partialIntegral volume (fun x => some (s.indicator (fun t => |p t|) x * g (s.indicator F x))) =
      partialIntegral volume (fun y => some (Uniform.pdf 0 1 y * f y))
    simp_rw [h]
    rw [Convolution.partial_of_integrable hi', integral_indicator hs, ← pair,
      Measure.restrict_congr_set range,
      Convolution.partial_of_integrable (Uniform.Partition.pdf_int zero_le_one probe),
      Uniform.pairing zero_le_one, ← pairing upper f, intervalIntegral.integral_of_le zero_le_one,
      integral_Icc_eq_integral_Ioc, sub_zero, inv_one, one_mul]
  refine ⟨1, one_pos, eq.mass.trans (Uniform.mass_one zero_lt_one), ?_⟩
  intro f hf hb
  rw [integrate_scaleValue, inv_one, Value.mul_one_left]
  exact eq f hf hb

theorem transport (upper : Bool) (F p : ℝ → ℝ) (hd : ∀ x, HasDerivAt F (p x) x) (hp : ∀ x, 0 < p x)
    (hl : Tendsto F atBot (𝓝 0)) (hr : Tendsto F atTop (𝓝 1))
    {q : ℝ → Option ℝ} {k : ℝ → Option (D ℝ)}
    (hq : ∀ x, q x = some (p x)) (hk : ∀ x, k x = some (.dirac (rank upper (F x)))) :
    BoundedNormalized (GraphFibre.realBindValue (weightValue (some q) lebesgueValue) (some k))
      (Convolution.law (Uniform.pdf 0 1)) := by
  have mono : StrictMono F := strictMono_of_deriv_pos fun x => by rw [(hd x).deriv]; exact hp x
  apply transportOn upper univ F p MeasurableSet.univ (fun x _ => hd x) mono.injective.injOn
  · rw [image hd mono hl hr]
    exact Ioo_ae_eq_Icc
  · simpa only [indicator_univ,abs_of_pos (hp _)] using hq
  · simpa using hk

theorem exponential (upper : Bool) (a : ℝ) (ha : 0 < a)
    {q : ℝ → Option ℝ} {k : ℝ → Option (D ℝ)}
    (hq : ∀ x, q x = some (if 0 ≤ x then a * Real.exp (-a*x) else 0))
    (hk : ∀ x, k x = some (.dirac (rank upper (if 0 ≤ x then 1 - Real.exp (-a*x) else 0)))) :
    BoundedNormalized (GraphFibre.realBindValue (weightValue (some q) lebesgueValue) (some k))
      (Convolution.law (Uniform.pdf 0 1)) := by
  apply transportOn upper (Ici 0) (fun x => 1 - Real.exp (-a*x))
    (fun x => a * Real.exp (-a*x)) measurableSet_Ici
  · intro x _
    convert (((hasDerivAt_id' x).const_mul (-a)).exp.const_sub 1) using 1
    ring
  · intro x _ y _ h
    simp only [sub_right_inj, Real.exp_eq_exp, mul_right_inj' (neg_ne_zero.mpr ha.ne')] at h
    exact h
  · have r : (fun x => 1 - Real.exp (-a*x)) '' Ici 0 = Ico 0 1 := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) hx)), sub_lt_self _ (Real.exp_pos _)⟩
      · rintro ⟨hy,hy'⟩
        have h := sub_pos.mpr hy'
        refine ⟨-Real.log (1-y) / a, div_nonneg (neg_nonneg.mpr
          (Real.log_nonpos h.le (sub_le_self _ hy))) ha.le, ?_⟩
        have : -a * (-Real.log (1-y) / a) = Real.log (1-y) := by field_simp
        dsimp only
        rw [this, Real.exp_log h]
        ring
    rw [r]
    exact Ico_ae_eq_Icc
  · intro x
    rw [hq, indicator, abs_of_pos (by positivity : 0 < a * Real.exp (-a*x))]
    rfl
  · simpa [indicator] using hk

theorem gaussian (upper : Bool) (m v : ℝ) (hv : 0 < v)
    {q : ℝ → Option ℝ} {k : ℝ → Option (D ℝ)}
    (hq : ∀ x, q x = some (Gaussian.pdf m v x))
    (hk : ∀ x, k x = some (.dirac (1/2 * Functions.erfcR.value (if upper then (x-m)/√(2*v) else -((x-m)/√(2*v)))))) :
    BoundedNormalized (GraphFibre.realBindValue (weightValue (some q) lebesgueValue) (some k))
      (Convolution.law (Uniform.pdf 0 1)) := by
  apply transport upper (Gaussian.Partition.cdf m v) (Gaussian.pdf m v) _ _ _ _ hq
  · intro x
    rw [hk]
    cases upper <;> simp only [Functions.erfcR, Bool.false_eq_true, if_false, if_true, rank,
      StepSource.erf_neg, Gaussian.Partition.cdf, Gaussian.primitive]
    all_goals congr 2
    all_goals ring
  · intro x
    exact (Gaussian.hasDerivAt_primitive m hv x).const_add _
  · intro x; unfold Gaussian.pdf; positivity
  · have h := ((StepSource.erf_tendsto_atBot.comp
      ((tendsto_atBot_add_const_right atBot (-m) tendsto_id).atBot_mul_const
        (show 0 < (√(2*v))⁻¹ by positivity))).const_mul (1/2 : ℝ)).const_add (1/2)
    change Tendsto (fun x => 1/2 + 1/2 * Functions.erfR.value ((x-m)/√(2*v))) _ _
    norm_num [Function.comp_def,sub_eq_add_neg,div_eq_mul_inv] at h ⊢
    exact h
  · have h := ((StepSource.erf_tendsto_atTop.comp
      ((tendsto_atTop_add_const_right atTop (-m) tendsto_id).atTop_mul_const
        (show 0 < (√(2*v))⁻¹ by positivity))).const_mul (1/2 : ℝ)).const_add (1/2)
    change Tendsto (fun x => 1/2 + 1/2 * Functions.erfR.value ((x-m)/√(2*v))) _ _
    norm_num [Function.comp_def,sub_eq_add_neg,div_eq_mul_inv] at h ⊢
    exact h

variable {s t : Option (D (D ℝ))}

theorem one (h : MarkedBoundedNormalized s t) :
    MarkedBoundedNormalized (scaleValue (some 1) s) t := by
  obtain ⟨z,hz,hm,h⟩ := h
  refine ⟨z,hz,?_,?_⟩
  · unfold massValue
    rw [integrate_scaleValue, Value.mul_one_left]
    exact hm
  intro f hf hb
  rw [integrate_scaleValue,integrate_scaleValue,Value.mul_one_left,← integrate_scaleValue]
  exact h f hf hb

theorem zero {d : D ℝ} (h : MarkedBoundedNormalized s t) :
    MarkedBoundedNormalized (addValue s (scaleValue (some 0) (some (.dirac d)))) t := by
  obtain ⟨z,hz,hm,h⟩ := h
  have hz' (f : D ℝ → ℝ) : ((scaleValue (some 0) (some (.dirac d))).bind fun p =>
      integrate p fun x => some (f x)) = some 0 := by
    change some (0 * f d) = _
    rw [zero_mul]
  refine ⟨z,hz,?_,?_⟩
  · unfold massValue
    rw [integrate_addValue, hz', Value.add_zero_right]
    exact hm
  intro f hf hb
  rw [integrate_scaleValue,integrate_addValue,hz',Value.add_zero_right,← integrate_scaleValue]
  exact h f hf hb

macro "qsym_rank_eval" : tactic => `(tactic| (
  qsym_gauss_eval
  try simp only [Rat.cast_one, Rat.cast_zero, Int.cast_zero, Int.cast_one, zeroValue, Option.map_some]
  repeat' first | apply zero | apply one
  try
    apply Uniform.Partition.checked_real
    · intro x
      unfold Uniform.Partition.Success
      norm_num [Uniform.Partition.mask_value, Bool.cond_eq_ite, Binding.conditionalValue,
        Functions.castQR, Functions.castZQ, Functions.castNZ, Function1.apply, Value.lt,
        Value.le, Value.not, Value.nonzero, Value.mul, Functions.sqrtR, Functions.expR,
        Functions.erfcR]
      all_goals try split_ifs
      all_goals exact ⟨_,rfl⟩
))

/-- A normalized sample may leave neutral scales and a zero-weight
fault atom outside the bind. After removing them, use the ordinary
interval partition proof on the projected kernel. -/
macro "qsym_marked_partition " a:term:max b:term:max z:term:max _d:term:max : tactic => `(tactic| (
  qsym_rank_eval
  try simp only [Value.mul]
  refine Uniform.Partition.report $a $b $z (by norm_num) (by norm_num) ?_ ?_ ?_
    (by qsym_partition_moment)
  · qsym_uniform_weight $a $b
  · qsym_partition_domain
  intro f hf hs
))

macro "qsym_rank_gaussian_side " upper:term:max m:term:max v:term:max : tactic => `(tactic| (
  qsym_rank_eval
  apply gaussian $upper $m $v (by norm_num)
  · intro x
    qsym_gauss_weight
  · intro x
    norm_num [Uniform.Partition.project, Functions.castQR, Functions.castZQ, Functions.castNZ,
      Functions.sqrtR, Function1.apply, Value.mul, Value.inv, Functions.erfcR]
    all_goals congr 1
    all_goals field_simp
    all_goals ring_nf
    all_goals norm_num
))

def laplaceCDF (a x : ℝ) :=
  if x ≤ 0 then Real.exp (a*x) / 2 else 1 - Real.exp (-a*x) / 2

private theorem laplace_deriv (a x : ℝ) :
    HasDerivAt (laplaceCDF a) (a/2 * Real.exp (-a*|x|)) x := by
  have left (y : ℝ) (hy : y ≤ 0) :
      HasDerivWithinAt (laplaceCDF a) (a/2 * Real.exp (-a*|y|)) (Iic 0) y := by
    have h := (((hasDerivAt_id' y).const_mul a).exp.div_const 2).hasDerivWithinAt (s := Iic 0)
    rw [abs_of_nonpos hy, neg_mul_neg]
    convert h.congr (f₁ := laplaceCDF a) (fun t ht => if_pos ht) (if_pos hy) using 1
    ring
  have right_eq (y : ℝ) (hy : 0 ≤ y) : laplaceCDF a y = 1 - Real.exp (-a*y) / 2 := by
    rcases eq_or_lt_of_le hy with h|h
    · subst y; norm_num [laplaceCDF]
    exact if_neg (not_le.mpr h)
  have right (y : ℝ) (hy : 0 ≤ y) :
      HasDerivWithinAt (laplaceCDF a) (a/2 * Real.exp (-a*|y|)) (Ici 0) y := by
    have h := ((((hasDerivAt_id' y).const_mul (-a)).exp.div_const 2).const_sub 1).hasDerivWithinAt (s := Ici 0)
    rw [abs_of_nonneg hy]
    convert h.congr (f₁ := laplaceCDF a) (fun t ht => right_eq t ht) (right_eq y hy) using 1
    ring
  rcases lt_trichotomy x 0 with hx|hx|hx
  · exact (left x hx.le).hasDerivAt (Iic_mem_nhds hx)
  · subst x
    have h := (left 0 le_rfl).union (right 0 le_rfl)
    simpa [Iic_union_Ici] using h
  · exact (right x hx.le).hasDerivAt (Ici_mem_nhds hx)

theorem laplace (upper : Bool) (m a : ℝ) (ha : 0 < a)
    {q : ℝ → Option ℝ} {k : ℝ → Option (D ℝ)}
    (hq : ∀ x, q x = some (a/2 * Real.exp (-a*|x-m|)))
    (hk : ∀ x, k x = some (.dirac (rank upper (laplaceCDF a (x-m))))) :
    BoundedNormalized (GraphFibre.realBindValue (weightValue (some q) lebesgueValue) (some k))
      (Convolution.law (Uniform.pdf 0 1)) := by
  apply transport upper _ _ _ (fun _ => by positivity) _ _ hq hk
  · intro x
    exact (show HasDerivAt (fun y => laplaceCDF a (y-m)) (a/2 * Real.exp (-a*|x-m|)) x by
      simpa using (laplace_deriv a (x-m)).comp x ((hasDerivAt_id' x).sub_const m))
  · have h := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot ha)).div_const 2
    rw [zero_div] at h
    have hl : Tendsto (laplaceCDF a) atBot (𝓝 0) :=
      h.congr' ((eventually_le_atBot 0).mono fun _ hx => (if_pos hx).symm)
    exact hl.comp (tendsto_atBot_add_const_right atBot (-m) tendsto_id)
  · have h := ((Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
      (neg_lt_zero.mpr ha))).div_const 2).const_sub 1
    rw [zero_div, sub_zero] at h
    have hr : Tendsto (laplaceCDF a) atTop (𝓝 1) :=
      h.congr' ((eventually_gt_atTop 0).mono fun _ hx => (if_neg (not_le.mpr hx)).symm)
    exact hr.comp (tendsto_atTop_add_const_right atTop (-m) tendsto_id)

macro "qsym_rank_laplace_side " upper:term:max m:term:max a:term:max : tactic => `(tactic| (
  qsym_rank_eval
  apply laplace $upper $m $a (by norm_num)
  · intro x
    norm_num [Functions.castQR, Functions.castZQ, Functions.castNZ, Functions.expR,
      Function1.apply, Value.abs, Value.mul]
    all_goals ring
  · intro x
    rcases lt_trichotomy x $m with h|h|h
    all_goals norm_num [Uniform.Partition.project, Uniform.Partition.mask_value, rank, laplaceCDF,
      Bool.cond_eq_ite, Functions.castQR, Functions.castZQ, Functions.castNZ,
      Functions.expR, Function1.apply, Value.mul, Value.lt, Value.le, h]
    all_goals split_ifs <;> first | linarith | ring_nf
))

macro "qsym_rank_exponential_side " upper:term:max a:term:max : tactic => `(tactic| (
  qsym_rank_eval
  apply exponential $upper $a (by norm_num)
  all_goals intro x
  all_goals by_cases h : 0 ≤ x
  all_goals norm_num [Uniform.Partition.project, Uniform.Partition.mask_value, rank, h,
    Bool.cond_eq_ite, Functions.castQR, Functions.castZQ, Functions.castNZ,
    Functions.expR, Function1.apply, Value.mul, Value.le, Value.lt]
  all_goals ring_nf
  all_goals split_ifs <;> norm_num <;> linarith
))

macro "qsym_rank_gaussian " m:term:max v:term:max : tactic =>
  `(tactic| qsym_rank_gaussian_side false $m $v)

macro "qsym_rank_laplace " m:term:max a:term:max : tactic =>
  `(tactic| qsym_rank_laplace_side false $m $a)

macro "qsym_rank_exponential " a:term:max : tactic =>
  `(tactic| qsym_rank_exponential_side false $a)

end QSym.Distribution.ContinuousRank
