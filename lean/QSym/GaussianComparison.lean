import QSym.Projected
import QSym.GaussianAffine

/-! Marginalize private Gaussian draws feeding a comparison. The retained
coordinates are arbitrary parameters of this proof. The entire continuation
after a successful test must give the same weighted point for every private
input. No independence between tests sharing a retained coordinate is assumed. -/
noncomputable section
namespace QSym.Distribution.Gaussian.Comparison
open Set MeasureTheory Projected Affine

variable {α : Type} {p : ℝ → Option ℝ} {k l : ℝ → Option (D α)}
  {d : Option (D α)} {x : α} {w m v : ℝ}

/-- The continuation has been integrated in evaluation order, including
every later comparison and its probability of acceptance. -/
def Point (d : Option (D α)) (x : α) (w : ℝ) :=
  ∀ f : α → ℝ, pair d f = some (w * f x)

theorem leaf {y : α} (h : y = x) : Point (some (.dirac y)) x 1 := by
  subst y
  intro f
  rw [one_mul]
  rfl

theorem finish (h : Point d x w) : TotalEq d (some (.scale w (.dirac x))) := h

theorem retain (hp : ∀ z, p z = some (pdf m v z))
    (h : ∀ z, TotalEq (k z) (l z)) :
    TotalEq (bindValue (weightValue (some p) lebesgueValue) (some k))
      (bindValue (Convolution.law (pdf m v)) (some l)) := by
  rw [Convolution.weight_law hp]
  intro f
  change pair _ _ = pair _ _
  rw [pairing, pairing]
  exact congrArg (avg _) (funext fun z => h z f)

def Test (s : Set ℝ) (d : Option (D α)) (x : α) (w m v : ℝ) :=
  ∀ f : α → ℝ, pair d f =
    predict m v (fun y => some (s.indicator (fun _ => w * f x) y))

theorem guard {s : Set ℝ} [DecidablePred (· ∈ s)] {c : Option Bool} {a b : Option (D α)}
    (hc : c = if m ∈ s then some true else some false) (ha : Point a x w)
    (hb : b = some .zero) : Test s (Binding.conditionalValue c a b) x w m 0 := by
  intro f
  subst b
  classical
  by_cases h : m ∈ s
  · rw [hc, if_pos h, predict, if_pos rfl, indicator_of_mem h]
    exact ha f
  · rw [hc, if_neg h, predict, if_pos rfl, indicator_of_not_mem h]
    rfl

theorem elseGuard {s : Set ℝ} [DecidablePred (· ∈ s)] {c : Option Bool} {a b : Option (D α)}
    (hc : c = if m ∈ s then some false else some true) (hb : Point b x w)
    (ha : a = some .zero) : Test s (Binding.conditionalValue c a b) x w m 0 := by
  intro f
  subst a
  by_cases h : m ∈ s
  · rw [hc, if_pos h, predict, if_pos rfl, indicator_of_mem h]
    exact hb f
  · rw [hc, if_neg h, predict, if_pos rfl, indicator_of_not_mem h]
    rfl

theorem scalarTest {s : Set ℝ} {y : ℝ} {d : Option (D ℝ)}
    {g : Option (ℝ → Option (D ℝ))} (h : Test s (bindValue d g) y w m v) :
    Test s (GraphFibre.realBindValue d g) y w m v :=
  fun f => (GraphFibre.realBind_total d g f).trans (h f)

theorem scalarEq {d r : Option (D ℝ)} {g : Option (ℝ → Option (D ℝ))}
    (h : TotalEq (bindValue d g) r) : TotalEq (GraphFibre.realBindValue d g) r :=
  fun f => (GraphFibre.realBind_total d g f).trans (h f)

theorem step {s : Set ℝ} (m v a b u : ℝ) (hs : MeasurableSet s)
    (hv : 0 < v) (hu : 0 ≤ u) {r t : ℝ} (hr : a*m+b = r) (ht : a^2*v+u = t)
    (hp : ∀ z, p z = some (pdf m v z)) (h : ∀ z, Test s (k z) x w (a*z+b) u) :
    Test s (bindValue (weightValue (some p) lebesgueValue) (some k)) x w r t := by
  subst r t
  rw [Convolution.weight_law hp]
  intro f
  rw [pairing]
  simp_rw [fun z => h z f]
  apply Affine.fold m a b hv hu (s.indicator (fun _ => w * f x)) (measurable_const.indicator hs)
  refine ⟨‖w * f x‖, fun z => ?_⟩
  by_cases hz : z ∈ s <;> simp [hz] <;> positivity

theorem collapse (s : Set ℝ) (hs : s = Iio 0 ∨ s = Iic 0) (hv : 0 < v)
    (h : Test s d x w m v) : Point d x (Partition.cdf m v 0 * w) := by
  intro f
  rw [h f, predict, if_neg hv.ne']
  have meas : MeasurableSet s := by
    rcases hs with rfl|rfl
    · exact measurableSet_Iio
    · exact measurableSet_Iic
  have eq : (∫ z in s, pdf m v z) = Partition.cdf m v 0 := by
    rcases hs with rfl|rfl
    · rw [← integral_Iic_eq_integral_Iio, Partition.lower m hv]
    · exact Partition.lower m hv 0
  change partialIntegral volume (fun z => some
    (pdf m v z * s.indicator (fun _ => w * f x) z)) = _
  simp_rw [← indicator_mul_right]
  rw [Convolution.partial_of_integrable (((integrable m hv).mul_const _).indicator meas),
    integral_indicator meas, integral_mul_const, eq, mul_assoc]

macro "qsym_comparison_retain " z:ident : tactic => `(tactic| (
  try apply scalarEq
  apply retain
  · intro x; qsym_gauss_weight
  intro $z:ident
))
macro "qsym_comparison_step " z:ident m:term:max v:term:max a:term:max b:term:max u:term:max :
    tactic => `(tactic| (
  try apply scalarTest
  apply step $m $v $a $b $u (by measurability) (by norm_num) (by norm_num) (by ring) (by ring)
  · intro x; qsym_gauss_weight
  intro $z:ident
))
macro "qsym_comparison_guard" : tactic => `(tactic| (
  first | refine guard ?_ ?_ rfl | refine elseGuard ?_ ?_ rfl
  · norm_num [Value.lt, Value.le, Value.not, Value.mul, Value.add, Functions.castQR,
      Functions.castNZ, Functions.castZQ, Function1.apply]
    all_goals split_ifs <;> norm_num <;> intros <;> linarith
))

macro "qsym_comparison" : tactic => `(tactic| (
  try simp only [Readable.vector, Readable.consV, Readable.nilV]
  qsym_gauss_eval
))

macro "qsym_comparison_leaf" : tactic => `(tactic| (
  apply leaf
  first
    | rfl
    | (norm_num [Tensor.consValue, Tensor.nilValue, Value.mul, Value.add] <;> ring)
    | (funext i; fin_cases i <;> norm_num [Tensor.consValue, Tensor.nilValue, Value.mul, Value.add,
        eval_product_cons] <;> ring)
))

#qsym_check_axioms collapse
#qsym_check_axioms retain
#qsym_check_axioms step
end QSym.Distribution.Gaussian.Comparison
