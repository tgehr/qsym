import QSym.GaussianPartition
import QSym.DistributionBindObservation

/-! A terminal selector on independent real densities. Split the joint
integral according to which input is returned. The second region is
transposed by Fubini only after checking absolute integrability. -/
noncomputable section
namespace QSym.Distribution.Selector
open MeasureTheory Set

def draws (p q : ℝ → ℝ) (k : ℝ → ℝ → ℝ) (f : ℝ → ℝ) :=
  partialIntegral volume (fun x => Value.mul (some (p x))
    (partialIntegral volume (fun y => some (q y * f (k x y)))))

theorem integrateScore {p q l r : ℝ → ℝ} {k : ℝ → ℝ → ℝ}
    (hp : Integrable p) (hq : Integrable q)
    (s : Set (ℝ × ℝ)) (hs : MeasurableSet s)
    (hk : ∀ x y, (x,y) ∈ s → k x y = x)
    (ht : ∀ x y, (x,y) ∉ s → k x y = y)
    (hl : ∀ x, (∫ y in {y | (x,y) ∈ s}, q y) = l x)
    (hr : ∀ y, (∫ x in {x | (x,y) ∉ s}, p x) = r y)
    (f : ℝ → ℝ)
    (pf : Integrable (fun x => p x*f x))
    (qf : Integrable (fun y => q y*f y)) :
    draws p q k f = partialIntegral volume (fun x => some ((p x*l x + q x*r x) * f x)) := by
  let g (x y : ℝ) := s.indicator (fun z => (p z.1*f z.1)*q z.2) (x,y)
  let h (x y : ℝ) := sᶜ.indicator (fun z => p z.1*(q z.2*f z.2)) (x,y)
  have gi : Integrable (Function.uncurry g) (volume.prod volume) := (pf.mul_prod hq).indicator hs
  have hi : Integrable (Function.uncurry h) (volume.prod volume) := (hp.mul_prod qf).indicator hs.compl
  have gl (x : ℝ) : (∫ y, g x y) = p x*l x*f x := by
    have m : MeasurableSet {y | (x,y) ∈ s} := hs.preimage (measurable_const.prodMk measurable_id)
    rw [← hl, ← integral_indicator m]
    rw [mul_right_comm, mul_assoc, ← integral_const_mul, ← integral_const_mul]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun y => ?_
    by_cases t : (x,y) ∈ s <;> simp [g,t,mul_assoc]
  have hr' (y : ℝ) : (∫ x, h x y) = q y*r y*f y := by
    have m : MeasurableSet {x | (x,y) ∉ s} := hs.compl.preimage (measurable_id.prodMk measurable_const)
    rw [← hr, ← integral_indicator m]
    rw [mul_comm (q y), mul_assoc, ← integral_mul_const]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun x => ?_
    by_cases t : (x,y) ∈ s <;> simp [h,t]
  have row (x : ℝ) : Integrable (fun y => q y*f (k x y)) := by
    have eq : (fun y => q y*f (k x y)) =
        {y | (x,y) ∈ s}.indicator (fun y => q y*f x) +
        {y | (x,y) ∉ s}.indicator (fun y => q y*f y) := by
      funext y
      by_cases t : (x,y) ∈ s
      · simp [t,hk x y t]
      · simp [t,ht x y t]
    rw [eq]
    have m : MeasurableSet {y | (x,y) ∈ s} := hs.preimage ((measurable_const (a := x)).prodMk measurable_id)
    exact ((hq.mul_const _).indicator m).add (qf.indicator m.compl)
  have pairing (x : ℝ) :
      Value.mul (some (p x)) (partialIntegral volume (fun y => some (q y * f (k x y)))) =
      some ((∫ y, g x y) + ∫ y, h x y) := by
    have m : MeasurableSet {y | (x,y) ∈ s} := hs.preimage ((measurable_const (a := x)).prodMk measurable_id)
    have gx : Integrable (g x) := ((hq.const_mul (p x*f x)).indicator m).congr (Filter.Eventually.of_forall fun y => by by_cases t : (x,y) ∈ s <;> simp [g,t])
    have hx : Integrable (h x) := ((qf.const_mul (p x)).indicator m.compl).congr (Filter.Eventually.of_forall fun y => by by_cases t : (x,y) ∈ s <;> simp [h,t])
    rw [Convolution.partial_of_integrable (row x), ← integral_add gx hx]
    change some (p x * ∫ y, q y * f (k x y)) = _
    rw [← integral_const_mul]
    apply congrArg some
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun y => ?_
    by_cases t : (x,y) ∈ s
    · simp [g,h,t,hk x y t]
      ring
    · simp [g,h,t,ht x y t]
  unfold draws
  simp_rw [pairing]
  have left : Integrable (fun x => p x*l x*f x) :=
    gi.integral_prod_left.congr (Filter.Eventually.of_forall gl)
  have right : Integrable (fun x => q x*r x*f x) :=
    hi.integral_prod_right.congr (Filter.Eventually.of_forall hr')
  simp_rw [add_mul]
  have G : Integrable (fun x => ∫ y, g x y) := gi.integral_prod_left
  have H : Integrable (fun x => ∫ y, h x y) := hi.integral_prod_left
  rw [Convolution.partial_of_integrable (u := fun x => (∫ y, g x y) + ∫ y, h x y) (G.add H),
    Convolution.partial_of_integrable (u := fun x => p x*l x*f x + q x*r x*f x) (left.add right),
    integral_add G H, integral_add left right, integral_integral_swap (f := h) hi]
  simp_rw [gl,hr']

theorem integrate {p q l r : ℝ → ℝ} {k : ℝ → ℝ → ℝ}
    (hp : Integrable p) (hq : Integrable q)
    (s : Set (ℝ × ℝ)) (hs : MeasurableSet s)
    (hk : ∀ x y, (x,y) ∈ s → k x y = x)
    (ht : ∀ x y, (x,y) ∉ s → k x y = y)
    (hl : ∀ x, (∫ y in {y | (x,y) ∈ s}, q y) = l x)
    (hr : ∀ y, (∫ x in {x | (x,y) ∉ s}, p x) = r y)
    (f : ℝ → ℝ) (hf : Measurable f) (hb : ∃ C, ∀ x, ‖f x‖ ≤ C) :
    draws p q k f = partialIntegral volume (fun x => some ((p x*l x + q x*r x) * f x)) := by
  have pf : Integrable (fun x => p x*f x) :=
    (hp.bdd_mul hf.aestronglyMeasurable hb).congr (Filter.Eventually.of_forall fun x => mul_comm _ _)
  have qf : Integrable (fun y => q y*f y) :=
    (hq.bdd_mul hf.aestronglyMeasurable hb).congr (Filter.Eventually.of_forall fun y => mul_comm _ _)
  exact integrateScore hp hq s hs hk ht hl hr f pf qf

end QSym.Distribution.Selector

namespace QSym.Distribution.Gaussian.Order
open MeasureTheory Set Partition

def rank (upper : Bool) (x y : ℝ) := if upper then max x y else min x y

def chance (upper : Bool) (m v x : ℝ) :=
  if upper then cdf m v x else 1 - cdf m v x

def density (upper : Bool) (m v n w x : ℝ) :=
  pdf m v x * chance upper n w x + pdf n w x * chance upper m v x

def Draws (top : Bool) (m v n w : ℝ) (d : Option (D ℝ)) :=
  ∀ f : ℝ → ℝ, (d.bind fun a => integrate a (fun y => some (f y))) =
    Selector.draws (pdf m v) (pdf n w) (rank top) f

theorem observe (top : Bool) (m v n w : ℝ) (hv : 0 < v) (hw : 0 < w)
    {d : Option (D ℝ)}
    (test : Draws top m v n w d) :
    BoundedNormalized d (Convolution.law (density top m v n w)) := by
  unfold Draws at test
  refine ⟨1, one_pos, ?_, ?_⟩
  · unfold massValue
    rw [test]
    unfold Selector.draws
    simp only [mul_one, Convolution.partial_of_integrable (integrable n hw), integral n hw,
      Value.mul_one_right]
    rw [Convolution.partial_of_integrable (integrable m hv), integral m hv]
  intro f hf hb
  rw [integrate_scaleValue, inv_one, Value.mul_one_left, test]
  change _ = partialIntegral volume (fun x => some (density top m v n w x * f x))
  unfold density
  cases top
  · refine Selector.integrate (integrable m hv) (integrable n hw)
      {z | z.1 < z.2} (measurableSet_lt measurable_fst measurable_snd)
      (fun x y h => min_eq_left (le_of_lt h))
      (fun x y h => min_eq_right (le_of_not_gt h)) ?_ ?_ f hf hb
    · exact fun x => Partition.upper n hw x
    · intro y
      simp only [mem_setOf_eq, not_lt]
      change (∫ x in Ici y, pdf m v x) = 1 - cdf m v y
      rw [integral_Ici_eq_integral_Ioi, Partition.upper m hv y]
  · refine Selector.integrate (integrable m hv) (integrable n hw)
      {z | z.2 < z.1} (measurableSet_lt measurable_snd measurable_fst)
      (fun x y h => max_eq_left (le_of_lt h))
      (fun x y h => max_eq_right (le_of_not_gt h)) ?_ ?_ f hf hb
    · intro x
      change (∫ y in Iio x, pdf n w y) = cdf n w x
      rw [← integral_Iic_eq_integral_Iio, lower n hw x]
    · intro y
      simp only [mem_setOf_eq, not_lt]
      exact lower m hv y

theorem independent (top : Bool) (m v n w : ℝ)
    {p : ℝ → Option ℝ} {q : ℝ → ℝ → Option ℝ} {k : ℝ → ℝ → Option (D ℝ)}
    (hp : ∀ x, p x = some (pdf m v x)) (hq : ∀ x y, q x y = some (pdf n w y))
    (hk : ∀ x y, k x y = some (.dirac (rank top x y))) :
    Draws top m v n w (GraphFibre.realBindValue (weightValue (some p) lebesgueValue) (some fun x =>
      GraphFibre.realBindValue (weightValue (some (q x)) lebesgueValue) (some (k x))))
    := by
  intro f
  rw [Convolution.weight_law hp, Convolution.applyLaw]
  simp_rw [fun x => Convolution.weight_law (hq x), Convolution.applyLaw, hk]
  rfl

private theorem test_bind {α β : Type} (d : Option (D α)) (k : α → Option (D β)) (f : β → Option ℝ) :
    (bindValue d (some k)).bind (fun b => integrate b f) =
      d.bind (fun a => integrate a (fun x => (k x).bind (fun b => integrate b f))) := by
  cases d with
  | none => rfl
  | some d => exact integrate_bind d k f

/-- An intermediate tuple, vector or other deterministic value does not
require changing the source order to recognize the same selector. -/
theorem packed {α : Type} (top : Bool) (m v n w : ℝ)
    {p : ℝ → Option ℝ} {q : ℝ → ℝ → Option ℝ} {pair : ℝ → ℝ → Option (D α)}
    {k : α → Option (D ℝ)}
    (hp : ∀ x, p x = some (pdf m v x)) (hq : ∀ x y, q x y = some (pdf n w y))
    (hk : ∀ x y, bindValue (pair x y) (some k) = some (.dirac (rank top x y))) :
    Draws top m v n w (GraphFibre.realBindValue
      (bindValue (weightValue (some p) lebesgueValue) (some fun x =>
        bindValue (weightValue (some (q x)) lebesgueValue) (some (pair x)))) (some k))
    := by
  intro f
  rw [Convolution.weight_law hp, GraphFibre.realBind_total]
  simp_rw [fun x => Convolution.weight_law (hq x)]
  simp_rw [test_bind]
  simp_rw [fun x y => (test_bind (pair x y) k (fun z => some (f z))).symm, hk]
  rfl

theorem second {α : Type} (x : α) (xs : Fin 1 → α) :
    Fin.cases (motive := fun _ : Fin 2 => α) x xs 1 = xs 0 := rfl

/-- The winner's improvement over the first draw, as a function of the
difference of the two values. -/
def gain (top : Bool) (x : ℝ) := if top then max x 0 else min x 0

def positiveMean (m v : ℝ) := m*(1-cdf m v 0) + v*pdf m v 0

def gainMean (top : Bool) (m v : ℝ) :=
  if top then positiveMean m v else m - positiveMean m v

private theorem shifted (m : ℝ) {v : ℝ} (hv : 0 < v) (t : ℝ) :
    Integrable (fun x => pdf m v x * (x-t)) := by
  have hi := ((integrable_mul_exp_neg_mul_sq (show 0 < (2*v)⁻¹ by positivity)).const_mul
    (√(2 * Real.pi * v))⁻¹).comp_sub_right m
  exact (hi.add ((integrable m hv).mul_const (m-t))).congr
    (Filter.Eventually.of_forall fun x => by simp [pdf]; ring)

private theorem first (m : ℝ) {v : ℝ} (hv : 0 < v) :
    (∫ x, pdf m v x * x) = m := by
  have e := shift_mean m hv 0
  simp only [add_zero] at e
  have hi : Integrable (fun x => pdf m v x * x) := by simpa using shifted m hv 0
  rw [Convolution.partial_of_integrable hi] at e
  exact Option.some.inj e

private theorem gainIntegrable (top : Bool) (m : ℝ) {v : ℝ} (hv : 0 < v) (t : ℝ) :
    Integrable (fun x => pdf m v x * gain top (x-t)) := by
  have ht : MeasurableSet {x : ℝ | t < x} := measurableSet_Ioi
  have hs := shifted m hv t
  cases top
  · exact (hs.indicator ht.compl).congr (Filter.Eventually.of_forall fun x => by
      by_cases h : t < x
      · simp [h,gain,min_eq_right (sub_nonneg.mpr h.le)]
      · simp [h,gain,min_eq_left (sub_nonpos.mpr (le_of_not_gt h))])
  · exact (hs.indicator ht).congr (Filter.Eventually.of_forall fun x => by
      by_cases h : t < x
      · simp [h,gain,max_eq_left (sub_nonneg.mpr h.le)]
      · simp [h,gain,max_eq_right (sub_nonpos.mpr (le_of_not_gt h))])

open Filter Topology
private theorem positive_mean (m : ℝ) {v : ℝ} (hv : 0 < v) :
    (∫ x, pdf m v x * max x 0) = positiveMean m v := by
  have derivative (x : ℝ) : HasDerivAt (fun x => -v*pdf m v x) (pdf m v x*(x-m)) x := by
    have h := ((((hasDerivAt_id' x).sub_const m).pow 2).const_mul (-(2*v)⁻¹)).exp
    convert (h.const_mul (√(2 * Real.pi * v))⁻¹).const_mul (-v) using 1
    unfold pdf
    field_simp
    ring
  have lim : Tendsto (fun x => -v*pdf m v x) atTop (𝓝 0) := by
    have tx : Tendsto (fun x : ℝ => x-m) atTop atTop := by
      refine tendsto_atTop.2 fun z => ?_
      filter_upwards [eventually_ge_atTop (z+m)] with x hx
      linarith
    have t : Tendsto (fun x : ℝ => -(2*v)⁻¹ * (x-m)^2) atTop atBot :=
      ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp
        tx).const_mul_atTop_of_neg (neg_lt_zero.2 (by positivity))
    simpa only [pdf,Function.comp_apply,mul_zero] using ((Real.tendsto_exp_atBot.comp t).const_mul (√(2 * Real.pi * v))⁻¹).const_mul (-v)
  have center := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0:ℝ))
    (fun x _ => derivative x) (shifted m hv m).integrableOn lim
  have row (x : ℝ) : pdf m v x * max x 0 =
      (Ioi (0:ℝ)).indicator (fun y => m * pdf m v y + pdf m v y * (y-m)) x := by
    by_cases h : 0 < x
    · simp [h,max_eq_left h.le]
      ring
    · simp [h,max_eq_right (le_of_not_gt h)]
  simp_rw [row]
  rw [integral_indicator measurableSet_Ioi, integral_add
    ((integrable m hv).const_mul m).integrableOn (shifted m hv m).integrableOn,
    integral_const_mul, Partition.upper m hv, center]
  unfold positiveMean
  ring

private theorem gain_mean (top : Bool) (m : ℝ) {v : ℝ} (hv : 0 < v) :
    (∫ x, pdf m v x * gain top x) = gainMean top m v := by
  cases top
  · have hi : Integrable (fun x => pdf m v x * x) := by simpa using shifted m hv 0
    have ht : Integrable (fun x => pdf m v x * max x 0) := by simpa [gain] using gainIntegrable true m hv 0
    have row (x : ℝ) : pdf m v x * gain false x = pdf m v x * x - pdf m v x * max x 0 := by
      simp only [gain, Bool.false_eq_true, if_false, min_def, max_def]
      split <;> ring
    simp_rw [row]
    rw [integral_sub hi ht, first m hv, positive_mean m hv]
    rfl
  · exact positive_mean m hv

/-- Integrate the unbounded identity score directly. Change variable in
the inner draw to the improvement over the first draw. Its marginal is a
Gaussian difference. The absolute first moment justifies Fubini. -/
theorem mean_draws (top : Bool) (m n : ℝ) {v w : ℝ} (hv : 0 < v) (hw : 0 < w) :
    Selector.draws (pdf m v) (pdf n w) (rank top) (fun x => x) =
      some (m + gainMean top (n-m) (v+w)) := by
  let g (x z : ℝ) := pdf m v x * pdf n w (x+z) * gain top z
  let c (z : ℝ) := (w*m + v*(n-z))/(v+w)
  let u := v*w/(v+w)
  have hu : 0 < u := by dsimp [u]; positivity
  have factor (x z : ℝ) : g x z = pdf (c z) u x * (pdf (n-m) (v+w) z * gain top z) := by
    have hs : pdf n w (x+z) = pdf (n-z) w x := by unfold pdf; rw [show x+z-n = x-(n-z) by ring]
    have he : pdf m (v+w) (n-z) = pdf (n-m) (v+w) z := by
      unfold pdf
      rw [show (n-z-m)^2 = (z-(n-m))^2 by ring]
    unfold g
    rw [hs, product m (n-z) hv hw, he]
    dsimp [c,u]
    ring
  have gi : Integrable (Function.uncurry g) (volume.prod volume) := by
    have mg : Measurable (Function.uncurry g) := by
      cases top <;> simp only [Function.uncurry,g,pdf,gain,Bool.false_eq_true,if_false,if_true] <;> fun_prop
    refine (integrable_prod_iff' mg.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · refine Filter.Eventually.of_forall fun z => ?_
      simp only [Function.uncurry,factor]
      exact (integrable (c z) hu).mul_const _
    · have hj : Integrable (fun z => pdf (n-m) (v+w) z * gain top z) := by
        simpa using gainIntegrable top (n-m) (add_pos hv hw) 0
      refine hj.norm.congr (Filter.Eventually.of_forall fun z => ?_)
      have pos (x : ℝ) : 0 ≤ pdf (c z) u x := by unfold pdf; positivity
      simp only [Function.uncurry,factor,norm_mul,Real.norm_of_nonneg (pos _),
        integral_mul_const, integral (c z) hu, one_mul]
  have row (x : ℝ) :
      Value.mul (some (pdf m v x)) (partialIntegral volume
        (fun y => some (pdf n w y * rank top x y))) =
      some (pdf m v x * x + ∫ z, g x z) := by
    have eq (y : ℝ) : pdf n w y * rank top x y =
        pdf n w y * x + pdf n w y * gain top (y-x) := by
      rw [← mul_add]
      congr 1
      cases top <;> simp only [rank,gain, Bool.false_eq_true,if_false,if_true,max_def,min_def]
        <;> split_ifs <;> linarith
    simp_rw [eq]
    have a := (integrable n hw).mul_const x
    have b := gainIntegrable top n hw x
    rw [Convolution.partial_of_integrable (u := fun y =>
      pdf n w y * x + pdf n w y * gain top (y-x)) (a.add b),
      integral_add a b, integral_mul_const, integral n hw, one_mul]
    change some (pdf m v x * (x + ∫ y, pdf n w y * gain top (y-x))) = _
    rw [mul_add, ← integral_add_left_eq_self (fun y => pdf n w y * gain top (y-x)) x,
      ← integral_const_mul]
    simp only [add_sub_cancel_left, g, mul_assoc]
  unfold Selector.draws
  simp_rw [row]
  have a : Integrable (fun x => pdf m v x*x) := by simpa using shifted m hv 0
  have b : Integrable (fun x => ∫ z, g x z) := gi.integral_prod_left
  rw [Convolution.partial_of_integrable (u := fun x => pdf m v x*x + ∫ z, g x z) (a.add b),
    integral_add a b, first m hv, integral_integral_swap (f := g) gi]
  simp only [factor, integral_mul_const, integral _ hu, one_mul, gain_mean top _ (add_pos hv hw)]

theorem centered_density {v : ℝ} (hv : 0 < v) :
    v * pdf 0 v 0 = √((v/2)/Real.pi) := by
  simp only [pdf, sub_zero, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero, Real.exp_zero, mul_one]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  field_simp
  ring

theorem observe_mean (top : Bool) (m v n w : ℝ) (hv : 0 < v) (hw : 0 < w)
    {d : Option (D ℝ)} {a : ℝ} (he : m + gainMean top (n-m) (v+w) = a)
    (test : Draws top m v n w d) :
    ConditionalMean d (fun x => x) a := by
  subst a
  refine ⟨1, one_pos, ?_, ?_⟩
  · unfold massValue
    rw [test (fun _ => 1)]
    unfold Selector.draws
    simp only [mul_one, Convolution.partial_of_integrable (integrable n hw), integral n hw,
      Value.mul_one_right]
    rw [Convolution.partial_of_integrable (integrable m hv), integral m hv]
  rw [test (fun x => x), mean_draws top m n hv hw, one_mul]

macro "qsym_gauss_order " top:term:max m:term:max v:term:max n:term:max w:term:max : tactic => `(tactic| (
  qsym_gauss_eval
  first
  | apply observe $top $m $v $n $w (by norm_num) (by norm_num)
  | apply observe_mean $top $m $v $n $w (by norm_num) (by norm_num)
    · first
      | rfl
      | simp only [gainMean, positiveMean, sub_self, centered_density (v := $v + $w) (by norm_num)]
        norm_num [sub_eq_add_neg]
  first
  | apply independent $top $m $v $n $w
  | apply packed $top $m $v $n $w
  · intro x
    qsym_gauss_weight
  · intro x y
    qsym_gauss_weight
  intro x y
  norm_num [rank, max_def, min_def, Bool.cond_eq_ite, Binding.conditionalValue, Value.lt, Value.le, Value.not,
    Readable.vector, Readable.nilV, Readable.consV, Tensor.getValue, Tensor.nilValue, Tensor.consValue, Tensor.pairValue,
    Binding.Expr.eval, Binding.Env.cons, bindValue, bind, diracValue]
  all_goals try simp only [second, Fin.cases_zero]
  all_goals try split_ifs
  all_goals first | rfl | (simp <;> intros <;> linarith) | (intros; linarith)
))


end QSym.Distribution.Gaussian.Order
