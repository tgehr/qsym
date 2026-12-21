import QSym.GaussianOrder
import QSym.UniformLaw

/-! A selector depends only on its two marginal densities and their
cumulative probabilities. Each input may itself be the result of an
independent computation. Only bounded measurable observations of these
computations can be substituted, so check this property of the inner
probe before using a marginal law. -/
noncomputable section
namespace QSym.Distribution.Selector
open MeasureTheory Set Gaussian.Order

structure Profile where
  pdf : ℝ → ℝ
  cdf : ℝ → ℝ

structure Valid (p : Profile) : Prop where
  measurable : Measurable p.pdf
  integrable : Integrable p.pdf
  mass : (∫ x, p.pdf x) = 1
  lower : ∀ t, (∫ x in Iic t, p.pdf x) = p.cdf t

theorem Valid.upper {p : Profile} (h : Valid p) (t : ℝ) :
    (∫ y in Ioi t, p.pdf y) = 1 - p.cdf t := by
  have e := integral_add_compl (s := Iic t) measurableSet_Iic h.integrable
  rw [compl_Iic, h.mass, h.lower] at e
  linarith

def box (l u : ℝ) : Profile :=
  ⟨Uniform.pdf l u, fun t => max (min t u - l) 0 * (u-l)⁻¹⟩

theorem boxValid (l u : ℝ) (h : l < u) : Valid (box l u) := by
  refine ⟨Uniform.measurable _ _, Uniform.integrable _ _, ?_, ?_⟩
  · change (∫ x, Uniform.pdf l u x) = 1
    rw [Uniform.pdf, integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc_of_le h.le, smul_eq_mul,
      mul_inv_cancel₀ (sub_ne_zero.mpr h.ne')]
  intro t
  dsimp only [box]
  rw [← integral_indicator measurableSet_Iic, Uniform.pdf, indicator_indicator,
    show Iic t ∩ Icc l u = Icc l (min t u) by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc, le_min_iff]; tauto,
    integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc, smul_eq_mul]

def bell (m v : ℝ) : Profile := ⟨Gaussian.pdf m v, Gaussian.Partition.cdf m v⟩

theorem bellValid (m v : ℝ) (h : 0 < v) : Valid (bell m v) := by
  refine ⟨?_, Gaussian.integrable m h, Gaussian.integral m h, Gaussian.Partition.lower m h⟩
  change Measurable (fun x => Gaussian.pdf m v x)
  simp only [Gaussian.pdf]
  fun_prop

def fraction (top : Bool) (p : Profile) (x : ℝ) :=
  if top then p.cdf x else 1 - p.cdf x

def density (top : Bool) (p q : Profile) (x : ℝ) :=
  p.pdf x * fraction top q x + q.pdf x * fraction top p x

def Presents (top : Bool) (p q : Profile) (d : Option (D ℝ)) :=
  ∀ f : ℝ → ℝ, Measurable f → (∃ C, ∀ x, ‖f x‖ ≤ C) →
    (d.bind fun a => Distribution.integrate a (fun y => some (f y))) =
      draws p.pdf q.pdf (rank top) f

theorem observe (top : Bool) (p q : Profile) (hp : Valid p) (hq : Valid q)
    {d : Option (D ℝ)} (test : Presents top p q d) :
    BoundedNormalized d (Convolution.law (density top p q)) := by
  refine ⟨1, one_pos, ?_, ?_⟩
  · unfold massValue
    rw [test (fun _ => 1) measurable_const ⟨1,fun _ => le_of_eq norm_one⟩]
    unfold draws
    simp only [mul_one, Convolution.partial_of_integrable hq.integrable, hq.mass, Value.mul_one_right]
    rw [Convolution.partial_of_integrable hp.integrable, hp.mass]
  intro f hf hb
  rw [integrate_scaleValue, inv_one, Value.mul_one_left, test f hf hb]
  change _ = partialIntegral volume (fun x => some (density top p q x * f x))
  unfold density
  cases top
  · refine integrate hp.integrable hq.integrable
      {z | z.1 < z.2} (measurableSet_lt measurable_fst measurable_snd)
      (fun x y h => min_eq_left (le_of_lt h))
      (fun x y h => min_eq_right (le_of_not_gt h)) ?_ ?_ f hf hb
    · exact hq.upper
    · intro y
      simp only [mem_setOf_eq, not_lt]
      change (∫ x in Ici y, p.pdf x) = 1 - p.cdf y
      rw [integral_Ici_eq_integral_Ioi, hp.upper y]
  · refine integrate hp.integrable hq.integrable
      {z | z.2 < z.1} (measurableSet_lt measurable_snd measurable_fst)
      (fun x y h => max_eq_left (le_of_lt h))
      (fun x y h => max_eq_right (le_of_not_gt h)) ?_ ?_ f hf hb
    · intro x
      change (∫ y in Iio x, q.pdf y) = q.cdf x
      rw [← integral_Iic_eq_integral_Iio, hq.lower x]
    · intro y
      simp only [mem_setOf_eq, not_lt]
      exact hp.lower y

private theorem bindTest {α β : Type} (d : Option (D α)) (k : α → Option (D β)) (f : β → Option ℝ) :
    (bindValue d (some k)).bind (fun b => Distribution.integrate b f) =
      d.bind (fun a => Distribution.integrate a (fun x =>
        (k x).bind (fun b => Distribution.integrate b f))) := by
  cases d with
  | none => rfl
  | some d => exact integrate_bind d k f

variable {d : Option (D ℝ)} {e : ℝ → Option (D ℝ)} {p q : Profile}

private theorem product (top : Bool) (hq : Valid q)
    (hd : BoundedEq d (Convolution.law p.pdf)) (he : ∀ x, BoundedEq (e x) (Convolution.law q.pdf))
    (f : ℝ → ℝ) (hf : Measurable f) (hb : ∃ C, ∀ x, ‖f x‖ ≤ C) :
    (d.bind fun a => Distribution.integrate a fun x =>
      (e x).bind fun b => Distribution.integrate b fun y => some (f (rank top x y))) =
    draws p.pdf q.pdf (rank top) f := by
  let g (x y : ℝ) := q.pdf y * f (rank top x y)
  obtain ⟨C,hC⟩ := hb
  have hr : Measurable (Function.uncurry (rank top)) := by
    change Measurable (fun z : ℝ × ℝ => rank top z.1 z.2)
    cases top <;> simp only [rank,Bool.false_eq_true,if_false,if_true] <;> fun_prop
  have hf' (x : ℝ) : Measurable (fun y => f (rank top x y)) :=
    hf.comp (hr.comp (measurable_const.prodMk measurable_id))
  have hi (x : ℝ) : Integrable (g x) :=
    (hq.integrable.bdd_mul (hf' x).aestronglyMeasurable
      ⟨C, fun _ => hC _⟩).congr (Filter.Eventually.of_forall fun _ => mul_comm _ _)
  have gm : Measurable (Function.uncurry g) := (hq.measurable.comp measurable_snd).mul (hf.comp hr)
  have gb : ∃ B, ∀ x, ‖∫ y, g x y‖ ≤ B := by
    refine ⟨∫ y, ‖q.pdf y‖ * C, fun x => ?_⟩
    refine (norm_integral_le_integral_norm (g x)).trans (integral_mono (hi x).norm
      (hq.integrable.norm.mul_const C) (fun y => ?_))
    simp only [g,norm_mul]
    exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  have inner (x : ℝ) :
      ((e x).bind fun b => Distribution.integrate b fun y => some (f (rank top x y))) =
        partialIntegral volume (fun y => some (g x y)) :=
    he x _ (hf' x) ⟨C,fun _ => hC _⟩
  unfold draws
  have eval (x : ℝ) : partialIntegral volume (fun y => some (q.pdf y * f (rank top x y))) = some (∫ y, g x y) :=
    Convolution.partial_of_integrable (hi x)
  simp_rw [eval,inner, Convolution.partial_of_integrable (hi _)]
  exact hd _ gm.stronglyMeasurable.integral_prod_right.measurable gb

theorem direct (top : Bool) (p q : Profile) (hq : Valid q) {k : ℝ → ℝ → Option (D ℝ)}
    (hd : BoundedEq d (Convolution.law p.pdf)) (he : ∀ x, BoundedEq (e x) (Convolution.law q.pdf))
    (hk : ∀ x y, k x y = some (.dirac (rank top x y))) :
    Presents top p q (GraphFibre.realBindValue d (some fun x =>
      GraphFibre.realBindValue (e x) (some (k x)))) := by
  intro f hf hb
  rw [GraphFibre.realBind_total, bindTest]
  simp_rw [GraphFibre.realBind_total, bindTest, hk]
  exact product top hq hd he f hf hb

theorem packed {α : Type} (top : Bool) (p q : Profile) (hq : Valid q)
    {pair : ℝ → ℝ → Option (D α)} {k : α → Option (D ℝ)}
    (hd : BoundedEq d (Convolution.law p.pdf)) (he : ∀ x, BoundedEq (e x) (Convolution.law q.pdf))
    (hk : ∀ x y, bindValue (pair x y) (some k) = some (.dirac (rank top x y))) :
    Presents top p q (GraphFibre.realBindValue (bindValue d (some fun x =>
      bindValue (e x) (some (pair x)))) (some k)) := by
  intro f hf hb
  rw [GraphFibre.realBind_total]
  simp_rw [bindTest]
  simp_rw [fun x y => (bindTest (pair x y) k (fun z => some (f z))).symm, hk]
  exact product top hq hd he f hf hb

theorem weighted (u : ℝ → ℝ) {w : ℝ → Option ℝ} (h : ∀ x, w x = some (u x)) :
    BoundedEq (weightValue (some w) lebesgueValue) (Convolution.law u) := by
  rw [Convolution.weight_law h]
  intro _ _ _
  rfl

macro "qsym_selector_point" : tactic => `(tactic| (
  intro x y
  norm_num [rank, max_def, min_def, Bool.cond_eq_ite, Binding.conditionalValue, Value.lt, Value.le, Value.not,
    Readable.vector, Readable.nilV, Readable.consV, Tensor.getValue, Tensor.nilValue, Tensor.consValue, Tensor.pairValue,
    Binding.Expr.eval, Binding.Env.cons, bindValue, bind, diracValue]
  all_goals try simp only [second, Fin.cases_zero]
  all_goals try split_ifs
  all_goals first | rfl | (simp <;> intros <;> linarith) | (intros; linarith)
))

end QSym.Distribution.Selector
