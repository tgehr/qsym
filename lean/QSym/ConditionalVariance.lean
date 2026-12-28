import QSym.KnownValue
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
/-- Affine conditions are invariant under moving terms across a comparison.
The direction is proved before dropping the zero-variance branch. -/
theorem varianceGuard (s : ℝ) (hs : 0 < s) {p q : Option ℝ} {a b v : ℝ} (ha : p = some a) (hb : q = some b)
    (hv : s * (b - a) = v) : Value.le p q = some (decide (0 ≤ v)) := by
  subst p q v
  simp [Value.le, mul_nonneg_iff_of_pos_left hs, sub_nonneg]

theorem varianceZero (s : ℝ) (hs : s ≠ 0) {p : Option ℝ} {a v : ℝ}
    (h : p = some a) (he : s*a = v) :
    Value.not (Value.nonzero p) = some (decide (v = 0)) := by
  subst p v
  by_cases hv : a = 0 <;> simp [Value.nonzero, Value.not, hv, hs]

theorem precision {p : Option ℝ} {v : ℝ} (hv : 0 < v) (h : p = some (2*v)) :
    Value.inv p = some (2*v)⁻¹ :=
  Known.inv h (ne_of_gt (by positivity))

theorem scale {p : Option ℝ} {v : ℝ} (hv : 0 < v) (h : p = some (2 * Real.pi * v)) :
    Value.inv (Functions.sqrtR.apply p) = some (√(2 * Real.pi * v))⁻¹ := by
  have hp : 0 < 2 * Real.pi * v := by positivity
  exact Known.inv (Known.apply Functions.sqrtR h hp.le) (Real.sqrt_pos.mpr hp).ne'

theorem bell {p : Option ℝ} {v u z : ℝ} (h : p = some (-(2*v)⁻¹ * (z-u)^2)) :
    Functions.expR.apply p = some (Real.exp (-(2*v)⁻¹ * (z-u)^2)) :=
  Known.apply Functions.expR h True.intro

theorem flipped {p q : Option ℝ} {v u z : ℝ}
    (he : p = some (Real.exp (-(2*v)⁻¹ * (z-u)^2)))
    (hs : q = some (√(2 * Real.pi * v))⁻¹) :
    Value.mul p q = some (pdf u v z) := by
  rw [pdf, mul_comm]
  exact Known.mul he hs

theorem failed {k : ℝ → Option (D (D V))} :
    Binding.conditionalValue (Value.not (Value.nonzero (massValue (some (.zero : D ℝ)))))
      (some (.dirac .zero)) (bindValue (some .zero) (some k)) = some (.dirac .zero) := by
  simp [Value.nonzero, Value.not, Binding.conditionalValue, massValue, integrate]

/-- Retain the two coordinates in any invertible affine chart. The inverse
map and Jacobian are supplied with their elementary algebraic identities. -/
theorem chart (a b c d e f A B C D' E F s μ u w g h i j : ℝ)
    {q : ℝ → Option ℝ} {k : ℝ → Option (D (D V))}
    (hs : 0 < s) (hdet : ((a*e-b*d)*s)^2 = 1)
    (hx : ∀ x y : ℝ, C + A*(a*x+b*y+c) + B*(d*x+e*y+f) = x)
    (hy : ∀ x y : ℝ, F + D'*(a*x+b*y+c) + E*(d*x+e*y+f) = y)
    (hu : 0 < u) (hw : 0 < w) (hi : i ≠ 0)
    (hq : ∀ x, q x = some (pdf μ u x))
    (hk : ∀ x, step (g+h*x) w (i*x+j) (fun y => ![a*x+b*y+c,d*x+e*y+f]) (k x)) :
    ∀ φ : V → ℝ, Measurable φ → (∃ L, ∀ x, ‖φ x‖ ≤ L) →
      obs (bindValue (weightValue (some q) lebesgueValue) (some k))
        (fun r => integrate r (some ∘ φ)) =
        some (∫ z, s * joint (pdf μ u) (fun x => g+h*x) (fun x => i*x+j) w
          ![C+A*z 0+B*z 1, F+D'*z 0+E*z 1] * φ z) := by
  have det : a*e-b*d ≠ 0 := fun he => by simp [he] at hdet
  have inv : |(a*e-b*d)⁻¹| = s := by
    rw [abs_inv, ← one_div, div_eq_iff (abs_ne_zero.mpr det)]
    have hsq : (|(a*e-b*d)| * s)^2 = 1 := by rw [mul_pow, sq_abs, ← mul_pow, hdet]
    rw [mul_comm s]
    nlinarith [show 0 < |(a*e-b*d)| * s from mul_pos (abs_pos.mpr det) hs]
  apply law !![a,b;d,e] ![c,f] (fun z => ![C+A*z 0+B*z 1,F+D'*z 0+E*z 1])
      s μ u w (fun x => g+h*x) (fun x => i*x+j)
  · simpa [Matrix.det_fin_two] using det
  · simpa [Matrix.det_fin_two] using inv
  · apply measurable_pi_lambda; intro n; fin_cases n <;> simp <;> fun_prop
  · intro x
    funext n
    fin_cases n
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] using hx (x 0) (x 1)
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] using hy (x 0) (x 1)
  · exact hu
  · exact hw
  · fun_prop
  · fun_prop
  · exact affine_ae i j hi
  · exact hq
  · intro x
    convert hk x using 1
    funext y n
    fin_cases n <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

theorem affineRow (a b c d e f m w v : ℝ) (hw : 0 < w)
    {q : ℝ → Option ℝ} {k : ℝ → Option (D (D ℝ))} {l : D ℝ → Option (D (D V))}
    (hq : ∀ y, q y = some (pdf m w y)) (hk : ∀ u, k u = draw u v)
    (hz : l .zero = some (.dirac .zero))
    (hl : ∀ y, l (.dirac y) = some (.dirac (.dirac ![b+a*y+c,e+d*y+f]))) :
    step m w v (fun y => ![b+a*y+c,e+d*y+f])
      (bindValue (bindValue (weightValue (some q) lebesgueValue) (some k)) (some l)) := by
  refine row m w v _ hw ?_ hq hk hz hl
  apply measurable_pi_lambda; intro n; fin_cases n <;> simp <;> fun_prop

#qsym_check_axioms law
#qsym_check_axioms chart
#qsym_check_axioms affineRow

theorem marked {d : Option (D (D V))} {p : V → ℝ} {error r : ℝ}
    (hm : massValue d = some 1)
    (hs : massValue (bindValue d (some some)) = some r) (hr : 1 - error = r)
    (h : ∀ f : V → ℝ, Measurable f → (∃ C, ∀ x, ‖f x‖ ≤ C) →
      obs d (fun a => integrate a (some ∘ f)) = some (∫ x, p x * f x)) :
    Marked d p error := ⟨hm, hs.trans (congrArg some hr.symm), h⟩

#qsym_check_axioms marked
end QSym.Distribution.ConditionalVariance
