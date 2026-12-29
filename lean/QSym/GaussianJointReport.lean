import QSym.GaussianJoint

/-! Interpret the checked joint density against bounded measurable tests.
We retain all source-order pointwise obligations, including the point row,
before evaluating the second prior almost everywhere. -/
noncomputable section
namespace QSym.Distribution.Gaussian.JointTriple
open MeasureTheory Set ConditionalVariance Ratio

variable {C : ℝ}

private theorem tested {g : ℝ → ℝ} (h : Good g C) (m : ℝ) {v : ℝ} (hv : 0 < v) :
    Integrable (fun y => pdf m v y * g y) :=
  Radius.test (integrable m hv) measurable_id h.meas ⟨_,h.bound⟩

private theorem bounded {g : ℝ → ℝ} (h : Good g C) (m : ℝ) {v : ℝ} (hv : 0 < v) :
    ‖∫ z, pdf m v z * g z‖ ≤ C := by
  refine (norm_integral_le_integral_norm _).trans ?_
  apply le_trans (integral_mono (tested h m hv).norm ((integrable m hv).mul_const C) ?_)
  · rw [integral_mul_const, integral m hv, one_mul]
  · intro x
    have hx : 0 ≤ pdf m v x := by unfold pdf; positivity
    simp only [norm_mul, Real.norm_of_nonneg hx]
    exact mul_le_mul_of_nonneg_left (h.bound _) hx

private theorem testedAvg {g : ℝ × ℝ → ℝ} (h : Good g C) (m : ℝ) {v : ℝ} (hv : 0 < v) :
    Good (fun x : ℝ => ∫ y, pdf m v y * g (x,y)) C := by
  have hm : Measurable (fun p : ℝ × ℝ => pdf m v p.2 * g p) :=
    Measurable.mul (by unfold pdf; fun_prop) h.meas
  exact ⟨(hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable,
    fun x => bounded (h.section_at x) m hv⟩

private def value (x y μ w : ℝ) (g : V → ℝ) :=
  if 0 < w then ∫ z, pdf μ w z * g ![x,y,z] else 0

private theorem rowTest {g : V → ℝ} (hg : Good g C) (x y : ℝ) :
    Good (fun z => g ![x,y,z]) C := by
  refine hg.comp ?_
  apply measurable_pi_lambda
  intro i
  fin_cases i <;> simp
  exact measurable_id

private theorem goodValue {g : V → ℝ} (hg : Good g C) (a b c s t : ℝ) :
    Good (fun p : ℝ × ℝ => value p.1 p.2 (a*p.1+b*p.2+c) (s*p.2+t) g) C := by
  have h : Measurable (fun p : (ℝ × ℝ) × ℝ =>
      pdf (a*p.1.1+b*p.1.2+c) (s*p.1.2+t) p.2 * g ![p.1.1,p.1.2,p.2]) := by
    refine Measurable.mul (by unfold pdf; fun_prop) (hg.meas.comp ?_)
    apply measurable_pi_lambda
    intro i
    fin_cases i <;> simp <;> fun_prop
  unfold value
  constructor
  · apply Measurable.ite
    · exact measurableSet_lt measurable_const (by fun_prop)
    · exact (h.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
    · exact measurable_const
  · intro p
    split
    · exact bounded (rowTest hg _ _) _ (by assumption)
    · rw [norm_zero]
      exact (norm_nonneg _).trans (hg.bound 0)

private theorem regular_test {g : V → ℝ} (hg : Good g C) (x y μ w : ℝ) :
    integrate (regular x y μ w) (some ∘ g) = some (value x y μ w g) := by
  by_cases h : 0 < w
  · rw [regular, if_pos h, value, if_pos h]
    exact Convolution.partial_of_integrable (tested (rowTest hg x y) μ h)
  rw [regular, if_neg h, value, if_neg h]
  rfl

private def sourceValue (x y μ w : ℝ) (g : V → ℝ) (r : ℝ) :=
  if 0 < w then value x y μ w g else if w = 0 then g ![x,y,μ] else r

private theorem source_test {f : D V → Option ℝ} {g : V → ℝ} {r : ℝ} (hg : Good g C)
    (hz : f .zero = some r) (hd : ∀ z, f (.dirac z) = some (g z)) (x y μ w : ℝ) :
    integrate (row x y μ w) f = some (sourceValue x y μ w g r) := by
  unfold row sourceValue
  split_ifs with h
  · change Affine.expect μ w (fun z => f (.dirac ![x,y,z])) = _
    simp_rw [hd, value, if_pos h]
    exact Convolution.partial_of_integrable (tested (rowTest hg x y) μ h)
  · exact hd _
  · exact hz

private theorem errorTest (n v s t r : ℝ) (hv : 0 < v) (hs : s ≠ 0) :
    Integrable (fun y => pdf n v y * (if s*y+t < 0 then r else 0)) ∧
    (∫ y, pdf n v y * (if s*y+t < 0 then r else 0)) = error n v s t * r := by
  have hm : MeasurableSet {y : ℝ | s*y+t < 0} := measurableSet_lt (by fun_prop) measurable_const
  have he : (fun y => pdf n v y * (if s*y+t < 0 then r else 0)) =
      ({y : ℝ | s*y+t < 0}).indicator (fun y => pdf n v y * r) := by
    funext y
    by_cases h : s*y+t < 0 <;> simp [Set.indicator,h]
  rw [he, integral_indicator hm, integral_mul_const, error_integral n v s t hv hs]
  exact ⟨((integrable n hv).mul_const r).indicator hm,rfl⟩

private def average (m u n v a b c s t : ℝ) (g : V → ℝ) :=
  ∫ x, pdf m u x * ∫ y, pdf n v y * value x y (a*x+b*y+c) (s*y+t) g

private theorem law_test {g : V → ℝ} (hg : Good g C)
    (m u n v a b c s t : ℝ) (hu : 0 < u) (hv : 0 < v) :
    obs (law m u n v a b c s t) (some ∘ g) = some (average m u n v a b c s t g) := by
  have h := goodValue hg a b c s t
  change Affine.expect m u (fun x => Affine.expect n v (fun y =>
    integrate (regular x y (a*x+b*y+c) (s*y+t)) (some ∘ g))) = _
  simp_rw [regular_test hg]
  have inner (x : ℝ) : Affine.expect n v (fun y => some (value x y (a*x+b*y+c) (s*y+t) g)) =
      some (∫ y, pdf n v y * value x y (a*x+b*y+c) (s*y+t) g) :=
    Convolution.partial_of_integrable (tested (h.section_at x) n hv)
  simp_rw [inner]
  exact Convolution.partial_of_integrable (tested (testedAvg h n hv) m hu)

private theorem middle {g : V → ℝ} (hg : Good g C) (n v a b c s t r x : ℝ)
    (hv : 0 < v) (hs : s ≠ 0) :
    Affine.expect n v (fun y => some (sourceValue x y (a*x+b*y+c) (s*y+t) g r)) =
    some ((∫ y, pdf n v y * value x y (a*x+b*y+c) (s*y+t) g) + error n v s t * r) := by
  have hv' := tested ((goodValue hg a b c s t).section_at x) n hv
  obtain ⟨hi, he⟩ := errorTest n v s t r hv hs
  have e : (fun y => pdf n v y * sourceValue x y (a*x+b*y+c) (s*y+t) g r) =ᵐ[volume]
      fun y => pdf n v y * value x y (a*x+b*y+c) (s*y+t) g +
        pdf n v y * (if s*y+t < 0 then r else 0) := by
    filter_upwards [affine_ae s t hs] with y hy
    rcases lt_or_gt_of_ne hy with h|h
    · simp [sourceValue,value,h,hy,not_lt.mpr h.le]
    · simp [sourceValue,value,h,not_lt.mpr h.le]
  change partialIntegral volume (fun y => some (pdf n v y *
    sourceValue x y (a*x+b*y+c) (s*y+t) g r)) = _
  rw [Convolution.partial_of_integrable ((hv'.add hi).congr e.symm),
    integral_congr_ae e, integral_add hv' hi, he]

private theorem model_test {f : D V → Option ℝ} {g : V → ℝ} {r : ℝ}
    (hg : Good g C) (hz : f .zero = some r) (hd : ∀ z, f (.dirac z) = some (g z))
    (m u n v a b c s t : ℝ) (hu : 0 < u) (hv : 0 < v) (hs : s ≠ 0) :
    obs (model m u n v a b c s t) f =
      some (average m u n v a b c s t g + error n v s t * r) := by
  change Affine.expect m u (fun x => Affine.expect n v (fun y =>
    integrate (row x y (a*x+b*y+c) (s*y+t)) f)) = _
  simp_rw [source_test hg hz hd, fun x => middle hg n v a b c s t r x hv hs]
  let A := fun x : ℝ => ∫ y, pdf n v y * value x y (a*x+b*y+c) (s*y+t) g
  have ha : Integrable (fun x => pdf m u x * A x) :=
    tested (testedAvg (goodValue hg a b c s t) n hv) m hu
  have hb := (integrable m hu).mul_const (error n v s t * r)
  change partialIntegral volume (fun x => some (pdf m u x * (A x + error n v s t * r))) = _
  simp_rw [mul_add]
  have hi : Integrable (fun x => pdf m u x * A x + pdf m u x * (error n v s t * r)) := ha.add hb
  rw [Convolution.partial_of_integrable hi, integral_add ha hb, integral_mul_const,
    integral m hu, one_mul]
  rfl

theorem reported (m u n v a b c s t : ℝ) (hu : 0 < u) (hv : 0 < v) (hs : s ≠ 0) :
    MarkedImageEq (model m u n v a b c s t)
      (withFailure (law m u n v a b c s t) (error n v s t)) := by
  intro f hf hb
  obtain ⟨C,hC⟩ := hb
  have h : Good (fun z => f (.dirac z)) C := ⟨hf,hC⟩
  refine (model_test (f:=fun z => some (f z)) h rfl (fun _ => rfl) m u n v a b c s t hu hv hs).trans ?_
  unfold withFailure
  rw [integrate_addValue]
  have test : ((bindValue (law m u n v a b c s t) (some fun z => some (.dirac (.dirac z)))).bind
      fun d => integrate d fun z => some (f z)) = some (average m u n v a b c s t (fun z => f (.dirac z))) :=
    (ConditionalVariance.bind _ _ _).trans (law_test h m u n v a b c s t hu hv)
  rw [test]
  rfl

#qsym_check_axioms reported

theorem error_bounds (n v s t : ℝ) (hv : 0 < v) : 0 ≤ error n v s t ∧ error n v s t ≤ 1 := by
  have pos (y : ℝ) : 0 ≤ pdf n v y := by unfold pdf; positivity
  have h : 0 ≤ Partition.cdf n v (-t/s) := by
    rw [← Partition.lower n hv]
    exact integral_nonneg pos
  have k : 0 ≤ 1 - Partition.cdf n v (-t/s) := by
    rw [← Partition.upper n hv]
    exact integral_nonneg pos
  unfold error
  split_ifs <;> constructor <;> linarith

theorem successMass (m u n v a b c s t : ℝ) (hu : 0 < u) (hv : 0 < v) (hs : s ≠ 0) :
    massValue (bindValue (model m u n v a b c s t) (some some)) = some (1 - error n v s t) := by
  have h : Good (fun _ : V => (1:ℝ)) 1 := ⟨measurable_const, fun _ => by simp⟩
  have ht := model_test (f:=fun _ => some 1) (r:=1) h rfl (fun _ => rfl) m u n v a b c s t hu hv hs
  have all := Option.some.inj ((mass m u n v a b c s t hu hv).symm.trans ht)
  have hp := model_test (f:=fun z => integrate z (fun _ => some 1)) (r:=0) h rfl
    (fun _ => rfl) m u n v a b c s t hu hv hs
  change obs (bindValue _ _) _ = _
  rw [ConditionalVariance.bind]
  refine hp.trans (congrArg some ?_)
  linarith

theorem failure (m u n v a b c s t : ℝ) (hu : 0 < u) (hv : 0 < v) (hs : s ≠ 0) :
    FailureShare (model m u n v a b c s t) (bindValue (model m u n v a b c s t) (some some))
      (error n v s t) := by
  obtain ⟨h,k⟩ := error_bounds n v s t hv
  exact ⟨1,_,mass m u n v a b c s t hu hv,successMass m u n v a b c s t hu hv hs,
    sub_nonneg.mpr k,sub_le_self _ h,by simp⟩

theorem failureMass (m u n v a b c s t : ℝ) (hu : 0 < u) (hv : 0 < v) (hs : s ≠ 0) :
    FailureMass (model m u n v a b c s t) (bindValue (model m u n v a b c s t) (some some))
      (error n v s t) := by
  obtain ⟨h,k⟩ := error_bounds n v s t hv
  exact ⟨1,_,mass m u n v a b c s t hu hv,successMass m u n v a b c s t hu hv hs,
    sub_nonneg.mpr k,sub_le_self _ h,by simp⟩

#qsym_check_axioms failure
#qsym_check_axioms failureMass
end QSym.Distribution.Gaussian.JointTriple
