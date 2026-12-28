import QSym.KnownValue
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

theorem leaf (h : d = some (.dirac x)) : Point d x 1 := by
  subst d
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

/-- Compute both branches of the comparison. Keeping the orientation explicit
allows rejection in either arm and arbitrary intervening boolean negations. -/
def Decision (s : Set ℝ) (m : ℝ) (accept : Bool) (c : Option Bool) :=
  (m ∈ s → c = some accept) ∧ (m ∉ s → c = some (!accept))

theorem negative {s : Set ℝ} {a : Bool} {c : Option Bool} (h : Decision s m a c) :
    Decision s m (!a) (Value.not c) :=
  ⟨fun t => congrArg Value.not (h.1 t), fun t => congrArg Value.not (h.2 t)⟩

section
variable {u t : Option ℝ} {a b : ℝ}

theorem strict (hu : u = some a) (ht : t = some b) (hm : a-b = m) :
    Decision (Iio 0) m true (Value.lt u t) := by
  subst u t m
  simp [Decision, Value.lt, sub_lt_zero, sub_nonpos]

theorem closed (hu : u = some a) (ht : t = some b) (hm : a-b = m) :
    Decision (Iic 0) m true (Value.le u t) := by
  subst u t m
  simp [Decision, Value.le, sub_lt_zero, sub_nonpos]

theorem notStrict (hu : u = some a) (ht : t = some b) (hm : b-a = m) :
    Decision (Iic 0) m false (Value.lt u t) := by
  subst u t m
  simp [Decision, Value.lt, sub_lt_zero, sub_nonpos]

theorem notClosed (hu : u = some a) (ht : t = some b) (hm : b-a = m) :
    Decision (Iio 0) m false (Value.le u t) := by
  subst u t m
  simp [Decision, Value.le, sub_lt_zero, sub_nonpos]

end

theorem guard {s : Set ℝ} {c : Option Bool} {a b : Option (D α)}
    (hc : Decision s m true c) (ha : Point a x w)
    (hb : b = some .zero) : Test s (Binding.conditionalValue c a b) x w m 0 := by
  intro f
  subst b
  classical
  by_cases h : m ∈ s
  · rw [hc.1 h, predict, if_pos rfl, indicator_of_mem h]
    exact ha f
  · rw [hc.2 h, predict, if_pos rfl, indicator_of_not_mem h]
    rfl

theorem elseGuard {s : Set ℝ} {c : Option Bool} {a b : Option (D α)}
    (hc : Decision s m false c) (hb : Point b x w)
    (ha : a = some .zero) : Test s (Binding.conditionalValue c a b) x w m 0 := by
  intro f
  subst a
  by_cases h : m ∈ s
  · rw [hc.1 h, predict, if_pos rfl, indicator_of_mem h]
    exact hb f
  · rw [hc.2 h, predict, if_pos rfl, indicator_of_not_mem h]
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
  by_cases hz : z ∈ s <;> simp [hz]
  positivity

/-- With no noise left the boundary still matters. -/
def atom (s : Set ℝ) (m : ℝ) := s.indicator (fun _ => (1:ℝ)) m

theorem exactTest (s : Set ℝ) (h : Test s d x w m 0) :
    Point d x (atom s m * w) := by
  intro f
  rw [h f, predict, if_pos rfl]
  by_cases hs : m ∈ s <;> simp [atom, hs]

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

#qsym_check_axioms strict
#qsym_check_axioms closed
#qsym_check_axioms notStrict
#qsym_check_axioms notClosed
#qsym_check_axioms guard
#qsym_check_axioms elseGuard
#qsym_check_axioms exactTest
#qsym_check_axioms collapse
#qsym_check_axioms retain
#qsym_check_axioms step
end QSym.Distribution.Gaussian.Comparison
