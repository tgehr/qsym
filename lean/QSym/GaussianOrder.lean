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

theorem integrate {p q l r : ℝ → ℝ} {k : ℝ → ℝ → ℝ}
    (hp : Integrable p) (hq : Integrable q)
    (s : Set (ℝ × ℝ)) (hs : MeasurableSet s)
    (hk : ∀ x y, (x,y) ∈ s → k x y = x)
    (ht : ∀ x y, (x,y) ∉ s → k x y = y)
    (hl : ∀ x, (∫ y in {y | (x,y) ∈ s}, q y) = l x)
    (hr : ∀ y, (∫ x in {x | (x,y) ∉ s}, p x) = r y)
    (f : ℝ → ℝ) (hf : Measurable f) (hb : ∃ C, ∀ x, ‖f x‖ ≤ C) :
    draws p q k f = partialIntegral volume (fun x => some ((p x*l x + q x*r x) * f x)) := by
  let g (x y : ℝ) := s.indicator (fun z => (p z.1*f z.1)*q z.2) (x,y)
  let h (x y : ℝ) := sᶜ.indicator (fun z => p z.1*(q z.2*f z.2)) (x,y)
  have pf : Integrable (fun x => p x*f x) :=
    (hp.bdd_mul hf.aestronglyMeasurable hb).congr (Filter.Eventually.of_forall fun x => mul_comm _ _)
  have qf : Integrable (fun y => q y*f y) :=
    (hq.bdd_mul hf.aestronglyMeasurable hb).congr (Filter.Eventually.of_forall fun y => mul_comm _ _)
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

end QSym.Distribution.Selector

namespace QSym.Distribution.Gaussian.Order
open MeasureTheory Set Partition

def rank (upper : Bool) (x y : ℝ) := if upper then max x y else min x y

def chance (upper : Bool) (m v x : ℝ) :=
  if upper then cdf m v x else 1 - cdf m v x

def density (upper : Bool) (m v n w x : ℝ) :=
  pdf m v x * chance upper n w x + pdf n w x * chance upper m v x

private theorem observe (top : Bool) (m v n w : ℝ) (hv : 0 < v) (hw : 0 < w)
    {d : Option (D ℝ)}
    (test : ∀ f : ℝ → ℝ, (d.bind fun a => integrate a (fun y => some (f y))) =
      Selector.draws (pdf m v) (pdf n w) (rank top) f) :
    BoundedNormalized d (Convolution.law (density top m v n w)) := by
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

theorem independent (top : Bool) (m v n w : ℝ) (hv : 0 < v) (hw : 0 < w)
    {p : ℝ → Option ℝ} {q : ℝ → ℝ → Option ℝ} {k : ℝ → ℝ → Option (D ℝ)}
    (hp : ∀ x, p x = some (pdf m v x)) (hq : ∀ x y, q x y = some (pdf n w y))
    (hk : ∀ x y, k x y = some (.dirac (rank top x y))) :
    BoundedNormalized (GraphFibre.realBindValue (weightValue (some p) lebesgueValue) (some fun x =>
      GraphFibre.realBindValue (weightValue (some (q x)) lebesgueValue) (some (k x))))
      (Convolution.law (density top m v n w)) := by
  apply observe top m v n w hv hw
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
theorem packed {α : Type} (top : Bool) (m v n w : ℝ) (hv : 0 < v) (hw : 0 < w)
    {p : ℝ → Option ℝ} {q : ℝ → ℝ → Option ℝ} {pair : ℝ → ℝ → Option (D α)}
    {k : α → Option (D ℝ)}
    (hp : ∀ x, p x = some (pdf m v x)) (hq : ∀ x y, q x y = some (pdf n w y))
    (hk : ∀ x y, bindValue (pair x y) (some k) = some (.dirac (rank top x y))) :
    BoundedNormalized (GraphFibre.realBindValue
      (bindValue (weightValue (some p) lebesgueValue) (some fun x =>
        bindValue (weightValue (some (q x)) lebesgueValue) (some (pair x)))) (some k))
      (Convolution.law (density top m v n w)) := by
  apply observe top m v n w hv hw
  intro f
  rw [Convolution.weight_law hp, GraphFibre.realBind_total]
  simp_rw [fun x => Convolution.weight_law (hq x)]
  simp_rw [test_bind]
  simp_rw [fun x y => (test_bind (pair x y) k (fun z => some (f z))).symm, hk]
  rfl

theorem second {α : Type} (x : α) (xs : Fin 1 → α) :
    Fin.cases (motive := fun _ : Fin 2 => α) x xs 1 = xs 0 := rfl

macro "qsym_gauss_order " top:term:max m:term:max v:term:max n:term:max w:term:max : tactic => `(tactic| (
  qsym_gauss_eval
  first
  | apply independent $top $m $v $n $w (by norm_num) (by norm_num)
  | apply packed $top $m $v $n $w (by norm_num) (by norm_num)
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
