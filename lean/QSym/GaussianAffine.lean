import QSym.BoundedImage
import QSym.MarkedSpline
import QSym.GaussianConvolution
import QSym.IntegrationAxisChange

/-!
Compute a Gaussian return by induction on the original order of its
independent draws. At every step the remaining center is an affine function
of the live variables. A zero coefficient still evaluates that draw and
keeps its test strict. A deterministic suffix has zero variance.
-/
noncomputable section
namespace QSym.Distribution.Gaussian.Affine
open MeasureTheory

def expect (m v : ℝ) (t : ℝ → Option ℝ) :=
  partialIntegral volume (fun x => Value.mul (some (pdf m v x)) (t x))

def predict (m v : ℝ) (t : ℝ → Option ℝ) :=
  if v = 0 then t m else expect m v t

theorem scaled_pdf (m b : ℝ) {v a : ℝ} (hv : 0 < v) (ha : a ≠ 0) (x : ℝ) :
    pdf m v x = |a| * pdf (a*m+b) (a^2*v) (a*x+b) := by
  unfold pdf
  rw [← mul_assoc |a|, show 2 * Real.pi * (a^2*v) = a^2 * (2 * Real.pi * v) by ring,
    Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]
  congr 1
  · rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr ha), one_mul]
  · congr 1
    field_simp
    ring

theorem change_axis (m b : ℝ) {v a : ℝ} (hv : 0 < v) (ha : a ≠ 0)
    (t : ℝ → Option ℝ) :
    expect m v (fun x => t (a*x+b)) = expect (a*m+b) (a^2*v) t := by
  unfold expect
  rw [← StepSource.partialIntegral_scaled ha (-b/a)
      (fun y => Value.mul (some (pdf (a*m+b) (a^2*v) y)) (t y))]
  apply congrArg (partialIntegral volume)
  funext x
  rw [scaled_pdf m b hv ha, show a * (x - -b / a) = a*x+b by field_simp; ring]
  cases ht : t (a*x+b) <;> simp [ht, Value.mul, mul_assoc]

private theorem constant (m : ℝ) {v : ℝ} (hv : 0 < v) (t : Option ℝ) :
    expect m v (fun _ => t) = t := by
  cases t with
  | none =>
    simp [expect, partialIntegral, Value.Defined, Value.mul]
  | some c =>
    change partialIntegral volume (fun x => some (pdf m v x * c)) = some c
    rw [Convolution.partial_of_integrable ((integrable m hv).mul_const c),
      integral_mul_const, integral m hv, one_mul]

theorem fold (m a b : ℝ) {v w : ℝ} (hv : 0 < v) (hw : 0 ≤ w)
    (f : ℝ → ℝ) (hf : Measurable f) (hb : ∃ C, ∀ x, ‖f x‖ ≤ C) :
    expect m v (fun x => predict (a*x+b) w (some ∘ f)) =
      predict (a*m+b) (a^2*v+w) (some ∘ f) := by
  by_cases ha : a = 0
  · subst a; simp only [zero_mul, zero_add, zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact constant m hv _
  have hp : 0 < a^2*v := by positivity
  rw [predict, if_neg (add_pos_of_pos_of_nonneg hp hw).ne']
  rcases hw.eq_or_lt with hw|hw
  · subst w
    simp only [predict, if_true, add_zero]
    exact change_axis m b hv ha _
  have h := Gaussian.sum (a*m) b hp hw f hf hb
  unfold Convolution.sumLaw at h
  simp_rw [Convolution.applyLaw] at h
  change expect (a*m) (a^2*v) (fun x => expect b w (fun y => some (f (x+y)))) =
    expect (a*m+b) (a^2*v+w) (some ∘ f) at h
  have scaled := change_axis m 0 hv ha (fun x => expect b w (fun y => some (f (x+y))))
  simp only [add_zero] at scaled
  rw [← h, ← scaled]
  apply congrArg (expect m v)
  funext x
  simp only [predict, if_neg hw.ne', add_zero]
  have step := change_axis b (a*x) hw (one_ne_zero : (1 : ℝ) ≠ 0) (some ∘ f)
  simpa [add_comm] using step.symm

variable {α : Type}

/-- The output coordinate can be embedded as a scalar, inside a row, or
inside the success injection used by checked probabilistic programs. -/
def Represents (d : Option (D α)) (embed : ℝ → α) (m v : ℝ) :=
  ∀ f : α → ℝ, Measurable (f ∘ embed) → (∃ C, ∀ x, ‖f (embed x)‖ ≤ C) →
    (d.bind fun a => integrate a (fun x => some (f x))) = predict m v (some ∘ (f ∘ embed))

theorem point {d : Option (D α)} {embed : ℝ → α} {m : ℝ} (h : d = some (.dirac (embed m))) :
    Represents d embed m 0 := by
  subst d
  intro f _ _
  rw [predict, if_pos rfl]
  rfl

/-- A conditional draw can itself be the final answer. Its location can
depend on previous draws, just as in the bind rule below. -/
theorem normal {p : ℝ → Option ℝ} {m v : ℝ} (hv : 0 < v)
    (hp : ∀ x, p x = some (pdf m v x)) :
    Represents (weightValue (some p) lebesgueValue) id m v := by
  intro f _ _
  rw [Convolution.weight_law hp, predict, if_neg hv.ne']
  rfl

#qsym_check_axioms normal

/-- A Gaussian transition preserves bounded measurable tests. This is
needed to substitute a whole computation for a draw, since its output is
known only by its bounded observations. -/
private theorem continuation (a b : ℝ) {w : ℝ} (hw : 0 ≤ w)
    (f : ℝ → ℝ) (hf : Measurable f) (hb : ∃ C, ∀ x, ‖f x‖ ≤ C) :
    ∃ g : ℝ → ℝ, Measurable g ∧ (∃ C, ∀ x, ‖g x‖ ≤ C) ∧
      ∀ t, predict (a*t+b) w (some ∘ f) = some (g t) := by
  obtain ⟨C,hC⟩ := hb
  rcases hw.eq_or_lt with hw|hw
  · subst w
    exact ⟨fun t => f (a*t+b), hf.comp (by fun_prop), ⟨C,fun _ => hC _⟩,
      fun _ => by rw [predict, if_pos rfl]; rfl⟩
  let h (t x : ℝ) := pdf 0 w x * f (x + (a*t+b))
  have hi (t : ℝ) : Integrable (h t) :=
    ((integrable 0 hw).bdd_mul (hf.comp (measurable_id.add measurable_const)).aestronglyMeasurable
      ⟨C, fun x => hC (x + (a*t+b))⟩).congr (Filter.Eventually.of_forall fun x => mul_comm _ _)
  have hh : Measurable (Function.uncurry h) := by
    unfold Function.uncurry h pdf
    fun_prop
  refine ⟨fun t => ∫ x, h t x, hh.stronglyMeasurable.integral_prod_right.measurable,
    ⟨∫ x, ‖pdf 0 w x‖ * C, fun t => ?_⟩, fun t => ?_⟩
  · refine (norm_integral_le_integral_norm (h t)).trans (integral_mono (hi t).norm
      ((integrable 0 hw).norm.mul_const C) (fun x => ?_))
    simp only [h, norm_mul]
    exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  · rw [predict, if_neg hw.ne']
    have e := change_axis 0 (a*t+b) hw (one_ne_zero : (1 : ℝ) ≠ 0) (some ∘ f)
    simp only [one_mul,one_pow,zero_add] at e
    rw [← e]
    exact Convolution.partial_of_integrable (hi t)

theorem compose {embed : ℝ → α} {m' v' : ℝ} {d : Option (D ℝ)} {k : ℝ → Option (D α)}
    (m v a b w : ℝ) (hv : 0 ≤ v) (hw : 0 ≤ w) (hm : a*m+b = m') (hs : a^2*v+w = v')
    (hd : Represents d id m v)
    (hk : ∀ x, Represents (k x) embed (a*x+b) w) :
    Represents (bindValue d (some k)) embed m' v' := by
  subst m' v'
  intro f hf hb
  obtain ⟨g,hg,bg,eg⟩ := continuation a b hw (f ∘ embed) hf hb
  have e := hd g hg bg
  have obs : ((bindValue d (some k)).bind fun μ => integrate μ (fun x => some (f x))) =
      d.bind fun μ => integrate μ (fun x => some (g x)) := by
    cases d with
    | none => rfl
    | some μ =>
      change (bind μ k).bind _ = _
      rw [integrate_bind]
      simp_rw [fun x => hk x f hf hb, eg]
      rfl
  rw [obs,e]
  rcases hv.eq_or_lt with hv|hv
  · subst v
    simpa only [predict, if_pos rfl, Function.comp_apply, id_eq, mul_zero, zero_add] using (eg m).symm
  · rw [predict, if_neg hv.ne', ← fold m a b hv hw (f ∘ embed) hf hb]
    simp_rw [eg]
    rfl

theorem realCompose {m' v' : ℝ} {d : Option (D ℝ)} {k : ℝ → Option (D ℝ)}
    (m v a b w : ℝ) (hv : 0 ≤ v) (hw : 0 ≤ w) (hm : a*m+b = m') (hs : a^2*v+w = v')
    (hd : Represents d id m v)
    (hk : ∀ x, Represents (k x) id (a*x+b) w) :
    Represents (GraphFibre.realBindValue d (some k)) id m' v' := by
  intro f hf hb
  rw [GraphFibre.realBind_total]
  exact compose m v a b w hv hw hm hs hd hk f hf hb

#qsym_check_axioms compose
#qsym_check_axioms realCompose

theorem step {embed : ℝ → α} {m' v' : ℝ} {p : ℝ → Option ℝ} {k : ℝ → Option (D α)}
    (m v a b w : ℝ) (hv : 0 < v) (hw : 0 ≤ w) (hm : a*m+b = m') (hs : a^2*v+w = v')
    (hp : ∀ x, p x = some (pdf m v x))
    (hk : ∀ x, Represents (k x) embed (a*x+b) w) :
    Represents (bindValue (weightValue (some p) lebesgueValue) (some k)) embed m' v' :=
  compose m v a b w hv.le hw hm hs (normal hv hp) hk

theorem realStep {m' v' : ℝ} {p : ℝ → Option ℝ} {k : ℝ → Option (D ℝ)}
    (m v a b w : ℝ) (hv : 0 < v) (hw : 0 ≤ w) (hm : a*m+b = m') (hs : a^2*v+w = v')
    (hp : ∀ x, p x = some (pdf m v x))
    (hk : ∀ x, Represents (k x) id (a*x+b) w) :
    Represents (GraphFibre.realBindValue (weightValue (some p) lebesgueValue) (some k)) id m' v' :=
  realCompose m v a b w hv.le hw hm hs (normal hv hp) hk

theorem scalar {d : Option (D ℝ)} {m v : ℝ} (hv : 0 < v) (h : Represents d id m v) :
    BoundedEq d (Convolution.law (pdf m v)) := by
  intro f hf hb
  have e := h f hf hb
  rw [predict, if_neg hv.ne'] at e
  exact e

theorem marked {d : Option (D (D ℝ))} {m v : ℝ} (hv : 0 < v)
    (h : Represents d Presentation.dirac m v) :
    MarkedBoundedEq d (withFailure (Convolution.law (pdf m v)) 0) := by
  intro f hf hb
  have e := h f hf hb
  rw [Marks.with_failure_zero]
  rw [predict, if_neg hv.ne'] at e
  exact e

theorem singleton {d : Option (D (Fin 1 → ℝ))} {m v : ℝ} (hv : 0 < v)
    (h : Represents d ImageEq.singleton m v) :
    ImageEq d (ImageEq.image ImageEq.singleton (Convolution.law (pdf m v))) := by
  intro f hf hb
  have me : Measurable (ImageEq.singleton (α := ℝ)) := by
    apply measurable_pi_lambda
    intro i
    fin_cases i
    exact measurable_id
  have e := h f (hf.comp me) (by obtain ⟨C,hC⟩ := hb; exact ⟨C, fun x => hC _⟩)
  rw [predict, if_neg hv.ne'] at e
  exact e


/-- Move a terminal map through Gaussian conditioning. Keep the original
likelihood and its evidence even for maps that discard the draw. -/
theorem posterior_map (m v n w : ℝ) (φ : ℝ → ℝ) (hv : 0 < v) (hw : 0 < w)
    {out : Option (D ℝ)} {p : ℝ → Option ℝ} {k : ℝ → Option (D ℝ)}
    (image : ∀ f : ℝ → ℝ, expect ((w*m + v*n)/(v+w)) (v*w/(v+w)) (fun x => some (f (φ x))) =
      out.bind fun d => integrate d (fun x => some (f x)))
    (hp : ∀ x, p x = some (pdf m v x))
    (hk : ∀ x, k x = scaleValue (some (pdf n w x)) (some (.dirac (φ x)))) :
    Normalized (GraphFibre.realBindValue (weightValue (some p) lebesgueValue) (some k)) out := by
  rw [Convolution.weight_law hp, funext hk]
  let input (g : ℝ → ℝ) := GraphFibre.realBindValue (Convolution.law (pdf m v))
    (some fun x => scaleValue (some (pdf n w x)) (some (.dirac (g x))))
  have step (f : ℝ → ℝ) :
      ((input φ).bind fun d => integrate d (fun x => some (f x))) =
      ((input id).bind fun d => integrate d (fun x => some (f (φ x)))) := by
    unfold input
    rw [Convolution.applyLaw, Convolution.applyLaw]
    rfl
  obtain ⟨z, hz, hm, he⟩ := normalize_product (show 0 < pdf m (v+w) n by unfold pdf; positivity)
    (mass_one _ (by positivity)) (product m n hv hw)
  refine ⟨z, hz, (step (fun _ => 1)).trans hm, ?_⟩
  intro f
  have scale (g t : ℝ → ℝ) :
      ((scaleValue (some z⁻¹) (input g)).bind fun d => integrate d (fun x => some (t x))) =
      Value.mul (some z⁻¹) ((input g).bind fun d => integrate d (fun x => some (t x))) := by
    cases input g <;> rfl
  exact (scale φ f).trans ((congrArg (Value.mul (some z⁻¹)) (step f)).trans
    ((scale id (fun x => f (φ x))).symm.trans ((he (fun x => f (φ x))).trans (image f))))

#qsym_check_axioms posterior_map

macro "qsym_gauss_project " m:term:max v:term:max n:term:max w:term:max
    a:term:max b:term:max u:term:max s:term:max : tactic => `(tactic| (
  qsym_gauss_eval
  first
  | have hs : 0 < ($s : ℝ)
    · norm_num
      done
    refine Normalized.mean (b := Convolution.law (pdf $u $s)) ?_ _ _ (first_moment _ hs)
  | refine Normalized.mean (b := some (.dirac ($u : ℝ))) ?_ _ _ rfl
  | skip
  apply posterior_map $m $v $n $w (fun x => $a*x+$b) (by norm_num) (by norm_num)
  · intro f
    first
    | simp only [zero_mul,zero_add]
      exact constant _ (by norm_num) _
    | rw [change_axis _ _ (by norm_num) (by norm_num) (fun x => some (f x))]
      norm_num
      rfl
  · intro x
    qsym_gauss_weight
  · intro x
    apply congrArg₂ scaleValue
    · qsym_gauss_weight
    · norm_num [Functions.castQR, Functions.castNZ, Functions.castZQ, Functions.sqrtR,
        Functions.pi, Function1.apply, Value.inv, Value.mul, Real.pi_pos.le, Real.pi_pos.ne']
      all_goals first
      | ring1
      | apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
        simp (disch := positivity) only [mul_pow, inv_pow, div_pow, Real.sq_sqrt]
        field_simp [Real.pi_pos.ne'] <;> ring
      | apply neg_inj.mp
        push_neg
        apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
        simp (disch := positivity) only [neg_sq, mul_pow, inv_pow, div_pow, Real.sq_sqrt]
        field_simp [Real.pi_pos.ne'] <;> ring
))
end QSym.Distribution.Gaussian.Affine
