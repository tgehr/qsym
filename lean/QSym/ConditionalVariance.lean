import QSym.GaussianAffine
import QSym.JointFactors

/-! Integrate an independent Gaussian innovation into a checked draw.
The variance and mean may depend measurably on the earlier coordinate.
Afterwards a nonsingular affine map moves the joint density. -/
noncomputable section
namespace QSym.Distribution.ConditionalVariance
open MeasureTheory Gaussian Gaussian.Affine
abbrev V := Fin 2 → ℝ
abbrev X := ℝ × ℝ

def obs {α : Type} (p : Option (D α)) (f : α → Option ℝ) :=
  p.bind (fun d => integrate d f)

theorem bind {α β : Type} (p : Option (D α)) (k : α → Option (D β)) (f : β → Option ℝ) :
    obs (bindValue p (some k)) f = obs p (fun x => obs (k x) f) := by
  cases p
  · rfl
  exact integrate_bind _ _ _

def Marked (d : Option (D (D V))) (p : V → ℝ) (error : ℝ) : Prop :=
  massValue d = some 1 ∧ massValue (bindValue d (some some)) = some (1-error) ∧
    ∀ f : V → ℝ, Measurable f → (∃ C, ∀ x, ‖f x‖ ≤ C) →
      obs d (fun a => integrate a (some ∘ f)) = some (∫ x, p x * f x)

def draw (u v : ℝ) : Option (D (D ℝ)) :=
  if 0 ≤ v then bindValue
    (if v = 0 then some (.dirac u) else Convolution.law (pdf u v))
    (some fun y => some (.dirac (.dirac y))) else some (.dirac .zero)

def step (m w v : ℝ) (T : ℝ → V) (p : Option (D (D V))) : Prop :=
  ∀ f : V → ℝ, Measurable f → (∃ C, ∀ x, ‖f x‖ ≤ C) →
    obs p (fun a => integrate a (some ∘ f)) =
      if 0 ≤ v then expect m (w+v) (some ∘ f ∘ T) else some 0

theorem row (m w v : ℝ) (T : ℝ → V) (hw : 0 < w) (hT : Measurable T)
    {q : ℝ → Option ℝ} {k : ℝ → Option (D (D ℝ))} {l : D ℝ → Option (D (D V))}
    (hq : ∀ y, q y = some (pdf m w y)) (hk : ∀ u, k u = draw u v)
    (hz : l .zero = some (.dirac .zero))
    (hl : ∀ y, l (.dirac y) = some (.dirac (.dirac (T y)))) :
    step m w v T (bindValue (bindValue (weightValue (some q) lebesgueValue) (some k)) (some l)) := by
  intro f hf hb
  rw [bind, bind, Convolution.weight_law hq]
  simp_rw [hk]
  by_cases hv : 0 ≤ v
  · have h := fold m 1 0 hw hv (f ∘ T) (hf.comp hT) (by
      obtain ⟨C,hC⟩ := hb
      exact ⟨C,fun _ => hC _⟩)
    simp only [one_mul, add_zero, one_pow] at h
    rw [predict, if_neg (add_pos_of_pos_of_nonneg hw hv).ne'] at h
    rw [if_pos hv, ← h]
    change expect m w _ = _
    apply congrArg (expect m w)
    funext u
    simp only [Option.some_bind]
    rw [draw, if_pos hv, bind, predict]
    by_cases he : v = 0
    · rw [if_pos he, if_pos he]
      exact congrArg (fun d => obs d (fun a => integrate a (some ∘ f))) (hl u)
    rw [if_neg he,if_neg he]
    change obs _ (fun y => obs (l (.dirac y)) _) = _
    simp_rw [hl]
    rfl
  · simp only [draw, if_neg hv]
    change expect m w (fun _ => obs (l .zero) _) = _
    rw [hz]
    change partialIntegral volume (fun x => some (pdf m w x * 0)) = _
    simp [partialIntegral,Value.Defined]

def joint (p m v : ℝ → ℝ) (w : ℝ) (z : V) :=
  if 0 < v (z 0) then p (z 0) * pdf (m (z 0)) (w+v (z 0)) (z 1) else 0

private theorem jointMeas {p m v : ℝ → ℝ} (w : ℝ) (hp : Measurable p) (hm : Measurable m)
    (hv : Measurable v) : Measurable (joint p m v w) := by
  unfold joint pdf
  exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop) measurable_const

private theorem density {p m v : ℝ → ℝ} {w : ℝ} (hw : 0 < w) (hp : Integrable p)
    (h : Measurable (joint p m v w)) :
    Integrable (fun z : X => joint p m v w ![z.1,z.2]) := by
  let r := fun z : X => joint p m v w ![z.1,z.2]
  have hr : Measurable r := h.comp (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.measurable
  rw [Measure.volume_eq_prod, integrable_prod_iff hr.aestronglyMeasurable]
  have rowi : ∀ x, Integrable (fun y => r (x,y)) := by
    intro x
    change Integrable (fun y => if 0 < v x then p x * pdf (m x) (w + v x) y else 0)
    by_cases hx : 0 < v x
    · simp_rw [if_pos hx]
      exact (integrable _ (add_pos hw hx)).const_mul _
    simp [hx,integrable_zero]
  refine ⟨Filter.Eventually.of_forall rowi, ?_⟩
  apply hp.norm.mono' hr.norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  change ‖∫ y, ‖if 0 < v x then p x * pdf (m x) (w + v x) y else 0‖‖ ≤ ‖p x‖
  by_cases hx : 0 < v x
  · have hn : ∀ y, ‖pdf (m x) (w + v x) y‖ = pdf (m x) (w + v x) y := by
      intro y
      rw [Real.norm_of_nonneg]
      unfold pdf
      positivity
    simp_rw [if_pos hx, norm_mul, hn]
    rw [integral_const_mul, integral _ (add_pos hw hx)]
    simp
  simp [hx]

/-- A full-rank output matrix can be certified independently of how the
    input density was obtained. -/
theorem change (M : Matrix (Fin 2) (Fin 2) ℝ) (t : V) (r : V → V) (c : ℝ)
    (det : M.det ≠ 0) (weight : |M.det⁻¹| = c) (mr : Measurable r)
    (back : ∀ x, r (M.mulVec x + t) = x) {p : V → ℝ} (hp : Measurable p)
    {f : V → ℝ} (hf : Measurable f) :
    (∫ z : X, p ![z.1,z.2] * f (M.mulVec ![z.1,z.2] + t)) =
      ∫ x, c * p (r x) * f x := by
  let g := fun x : V => M.mulVec x + t
  have mg : Measurable g :=
    ((Matrix.toLin' M).continuous_of_finiteDimensional.measurable).add measurable_const
  have hmap : Measure.map g volume = ENNReal.ofReal c • volume := by
    have h : g = (fun x => x + t) ∘ Matrix.toLin' M := rfl
    rw [h, ← Measure.map_map (show Measurable (fun x : V => x + t) from measurable_id.add measurable_const)
      (Matrix.toLin' M).continuous_of_finiteDimensional.measurable,
      Real.map_matrix_volume_pi_eq_smul_volume_pi det, Measure.map_smul,
      map_add_right_eq_self, weight]
  have eq := integral_map (μ := volume) mg.aemeasurable
    (((hp.comp mr).mul hf).aestronglyMeasurable)
  rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal
      (show 0 ≤ c from weight ▸ abs_nonneg _), smul_eq_mul] at eq
  simp only [g,Function.comp_apply,back] at eq
  simp_rw [mul_assoc c]
  rw [integral_const_mul, eq, ← ((volume_preserving_finTwoArrow ℝ).symm _).integral_comp']
  rfl

theorem affine_ae (a b : ℝ) (ha : a ≠ 0) :
    ∀ᵐ x : ℝ, a*x+b ≠ 0 := by
  rw [ae_iff]
  apply measure_mono_null _ (measure_singleton (-b / a))
  intro x hx
  change ¬ ¬ a*x+b = 0 at hx
  rw [Set.mem_singleton_iff, eq_div_iff ha]
  linarith [not_not.mp hx]

theorem law (M : Matrix (Fin 2) (Fin 2) ℝ) (t : V) (r : V → V) (c : ℝ)
    (μ u w : ℝ) (m v : ℝ → ℝ) {q : ℝ → Option ℝ} {k : ℝ → Option (D (D V))}
    (det : M.det ≠ 0) (weight : |M.det⁻¹| = c) (mr : Measurable r)
    (back : ∀ x, r (M.mulVec x + t) = x)
    (hu : 0 < u) (hw : 0 < w) (hm : Measurable m) (hv : Measurable v)
    (hn : ∀ᵐ x, v x ≠ 0)
    (hq : ∀ x, q x = some (pdf μ u x))
    (hk : ∀ x, step (m x) w (v x) (fun y => M.mulVec ![x,y] + t) (k x)) :
    ∀ f : V → ℝ, Measurable f → (∃ C, ∀ x, ‖f x‖ ≤ C) →
      obs (bindValue (weightValue (some q) lebesgueValue) (some k))
        (fun a => integrate a (some ∘ f)) =
        some (∫ z, c * joint (pdf μ u) m v w (r z) * f z) := by
  intro f hf hb
  let p := joint (pdf μ u) m v w
  let g := fun z : X => M.mulVec ![z.1,z.2] + t
  have mg : Measurable g :=
    (((Matrix.toLin' M).continuous_of_finiteDimensional.measurable).comp
      (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.measurable).add measurable_const
  have hp : Measurable p := jointMeas w (by unfold pdf; fun_prop) hm hv
  obtain ⟨C,hC⟩ := hb
  have hi : Integrable (fun z : X => p ![z.1,z.2] * f (g z)) :=
    ((density hw (integrable μ hu) hp).bdd_mul (hf.comp mg).aestronglyMeasurable
      ⟨C,fun z => hC (g z)⟩).congr (Filter.Eventually.of_forall fun x => mul_comm _ _)
  rw [bind, Convolution.weight_law hq, ← change M t r c det weight mr back hp hf,
    Measure.volume_eq_prod, integral_prod _ hi]
  let L := fun x : ℝ => if 0 ≤ v x then ∫ y, pdf (m x) (w + v x) y * f (g (x,y)) else 0
  have he (x : ℝ) : obs (k x) (fun a => integrate a (some ∘ f)) = some (L x) := by
    rw [hk x f hf ⟨C,hC⟩]
    dsimp only [L]
    split_ifs with hx
    · have mgx : Measurable (fun y => g (x,y)) := mg.comp (measurable_const.prodMk measurable_id)
      apply Convolution.partial_of_integrable
      exact ((integrable (m x) (add_pos_of_pos_of_nonneg hw hx)).bdd_mul
        (hf.comp mgx).aestronglyMeasurable ⟨C,fun y => hC _⟩).congr
        (Filter.Eventually.of_forall fun _ => mul_comm _ _)
    rfl
  have eq : (fun x => ∫ y, p ![x,y] * f (g (x,y))) =ᵐ[volume] (fun x => pdf μ u x * L x) := by
    filter_upwards [hn] with x hx
    rcases lt_or_gt_of_ne hx with hn|hn
    · simp [p,joint,L,not_le.mpr hn,not_lt.mpr hn.le]
    simp only [p, joint,L, Matrix.cons_val_zero, Matrix.cons_val_one,
      if_pos hn, if_pos hn.le, mul_assoc, integral_const_mul]
  simp_rw [he]
  rw [integral_congr_ae eq]
  exact Convolution.partial_of_integrable (hi.integral_prod_left.congr eq)

theorem choose (u v : ℝ) (a b : Option Bool) (r : ℝ → Option ℝ)
    (ha : a = some (decide (0 ≤ v))) (hb : b = some (decide (v = 0)))
    (hp : 0 < v → ∀ z, r z = some (pdf u v z)) :
    Binding.conditionalValue a
      (bindValue (Binding.conditionalValue b (some (.dirac u)) (weightValue (some r) lebesgueValue))
        (some fun y => some (.dirac (.dirac y)))) (some (.dirac .zero)) = draw u v := by
  subst a b
  by_cases h : 0 ≤ v
  · by_cases e : v = 0
    · simp [draw, Binding.conditionalValue, h, e]
    rw [Convolution.weight_law (hp (lt_of_le_of_ne h (Ne.symm e)))]
    simp [draw, Binding.conditionalValue, h, e]
  simp [draw, Binding.conditionalValue, h]

theorem success (y : ℝ) {z : V} {k : ℝ → Option (D (D V))}
    (h : k y = some (.dirac (.dirac z))) :
    Binding.conditionalValue (Value.not (Value.nonzero (massValue (some (.dirac y)))))
      (some (.dirac .zero)) (bindValue (some (.dirac y)) (some k)) = some (.dirac (.dirac z)) := by
  rw [show massValue (some (.dirac y)) = some 1 by rfl]
  simp only [Value.nonzero, Value.not, Binding.conditionalValue, Option.map_some, Option.some_bind,
    one_ne_zero, if_true, if_false]
  simpa [Value.nonzero, Value.not, Binding.conditionalValue, bindValue, Distribution.bind] using h

theorem image {a b : V} (h : a = b) :
    some (Presentation.dirac (Presentation.dirac a)) = some (Presentation.dirac (Presentation.dirac b)) := by rw [h]
open QSym.Readable in
macro "qsym_conditional_variance " M:term:max t:term:max r:term:max c:term:max
    μ:term:max u:term:max w:term:max m:term:max a:term:max b:term:max : tactic => `(tactic| (
  qsym_factor_eval
  apply law $M $t $r $c $μ $u $w $m (fun x => $a*x + $b)
  · norm_num [Matrix.det_fin_two]
  · norm_num [Matrix.det_fin_two, abs_of_neg]
  · apply measurable_pi_lambda; intro i; fin_cases i <;> simp <;> fun_prop
  · intro x; funext i; fin_cases i <;>
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring!
  · norm_num
  · norm_num
  · fun_prop
  · fun_prop
  · exact affine_ae $a $b (by norm_num)
  · intro x; qsym_gauss_weight
  intro x
  apply row _ _ _ _ (by norm_num)
  · apply measurable_pi_lambda; intro i; fin_cases i <;>
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> fun_prop
  · intro y; qsym_gauss_weight
  · intro y
    apply choose
    · norm_num [Value.le]
    · norm_num [Value.nonzero,Value.not]
    intro hv z
    have h3 : 0 < 2*Real.pi*($a*x + $b) := by positivity
    have h4 := (Real.sqrt_pos.mpr h3).ne'
    have h5 := h3.le
    have h6 := hv.ne'
    norm_num at h4 h5 h6
    norm_num [pdf, Functions.sqrtR, Functions.pi, Functions.expR, Value.inv, h4, h5, h6]
    all_goals try ring!
  · norm_num [Value.nonzero,Value.not,Binding.conditionalValue,massValue,integrate,zeroValue]
  intro y
  apply success
  apply image
  funext i
  fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> first | rfl | (ring! <;> rfl)
))

#qsym_check_axioms law
end QSym.Distribution.ConditionalVariance
