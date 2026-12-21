import QSym.UniformPartition
import QSym.IntegrationAxisChange

/-! Affine images of two compactly supported densities. The changes of
variables respect partiality before invoking the bounded Fubini theorem.
The emitted spline is checked by integration over the overlap, independently
of the endpoint expansion used to construct the answer. -/
noncomputable section
namespace QSym.Distribution.PolySpline
open MeasureTheory Set Convolution

def window (a b : ℝ) (f : ℝ → ℝ) := (Icc a b).indicator f

theorem integrable (a b : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (window a b f) :=
  (integrable_indicator_iff measurableSet_Icc).mpr hf.integrableOn_Icc

theorem measurable (a b : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Measurable (window a b f) := hf.measurable.indicator measurableSet_Icc

theorem area {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    (∫ x, window a b f x) = ∫ x in a..b, f x := by
  unfold window
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le hab]

def pair (p q : ℝ → ℝ) (a b c : ℝ) :=
  GraphFibre.realBindValue (law p) (some fun x =>
    GraphFibre.realBindValue (law q) (some fun y => some (.dirac (a*x+c+b*y))))

variable {p q u v r : ℝ → ℝ} {a b c m : ℝ} {d : Option (D ℝ)}

theorem independent (p q : ℝ → ℝ) (a b c : ℝ)
    {w : ℝ → Option ℝ} {t : ℝ → ℝ → Option ℝ} {s : ℝ → ℝ → Option (D ℝ)}
    (hw : ∀ x, w x = some (p x)) (ht : ∀ x y, t x y = some (q y))
    (hs : ∀ x y, s x y = some (.dirac (a*x+c+b*y))) :
    GraphFibre.realBindValue (weightValue (some w) lebesgueValue) (some fun x =>
      GraphFibre.realBindValue (weightValue (some (t x)) lebesgueValue) (some (s x))) =
      pair p q a b c := by
  have e : ∀ x, s x = (fun y => some (.dirac (a*x+c+b*y))) := fun x => funext (hs x)
  simp_rw [weight_law hw, fun x => weight_law (ht x), e]
  rfl

theorem mass (hp : Integrable p) (hq : Integrable q) (hm : (∫ x, p x)*(∫ y, q y) = m) :
    massValue (pair p q a b c) = some m := by
  let inner (x : ℝ) := GraphFibre.realBindValue (law q)
    (some fun y => some (.dirac (a*x+c+b*y)))
  have row (x : ℝ) : massValue (inner x) = some (∫ y, q y) := by
    unfold inner massValue
    rw [GraphFibre.realBind_total]
    change partialIntegral volume (fun y => some (q y * 1)) = _
    simp_rw [mul_one]
    exact partial_of_integrable hq
  unfold pair massValue
  rw [GraphFibre.realBind_total]
  change partialIntegral volume (fun x => Value.mul (some (p x)) (massValue (inner x))) = _
  simp_rw [row]
  change partialIntegral volume (fun x => some (p x * ∫ y, q y)) = _
  rw [partial_of_integrable (hp.mul_const _), integral_mul_const, hm]

private theorem changeAxis (ha : a ≠ 0)
    (h : ∀ x, |a⁻¹| * p (a⁻¹ * (x-c)) = u x) (g : ℝ → Option ℝ) :
    partialIntegral volume (fun x => Value.mul (some (p x)) (g (a*x+c))) =
    partialIntegral volume (fun x => Value.mul (some (u x)) (g x)) := by
  rw [← StepSource.partialIntegral_scaled (inv_ne_zero ha) c]
  apply congrArg (partialIntegral volume)
  funext x
  rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul, sub_add_cancel, ← h]
  cases g x <;> simp [Value.mul, mul_assoc]

theorem transport (ha : a ≠ 0) (hb : b ≠ 0)
    (hu : ∀ x, |a⁻¹| * p (a⁻¹ * (x-c)) = u x)
    (hv : ∀ y, |b⁻¹| * q (b⁻¹ * (y-0)) = v y) :
    BoundedEq (pair p q a b c) (sumLaw u v) := by
  intro f _ _
  have row (x : ℝ) :
      ((GraphFibre.realBindValue (law q) (some fun y => some (.dirac (x+b*y)))).bind
        fun d => integrate d (fun z => some (f z))) =
      ((GraphFibre.realBindValue (law v) (some fun y => some (.dirac (x+y)))).bind
        fun d => integrate d (fun z => some (f z))) := by
    rw [applyLaw, applyLaw]
    have h := changeAxis hb hv (fun y => some (f (x+y)))
    simp only [add_zero] at h
    exact h
  unfold pair sumLaw
  rw [applyLaw, applyLaw]
  simp_rw [row]
  exact changeAxis ha hu (fun x =>
    (GraphFibre.realBindValue (law v) (some fun y => some (.dirac (x+y)))).bind
      fun d => integrate d (fun z => some (f z)))

theorem report (u v : ℝ → ℝ) (h : BoundedEq d (sumLaw u v))
    (iu : Integrable u) (iv : Integrable v) (mu : Measurable u) (mv : Measurable v)
    (e : ∀ z, (∫ x, u x * v (z-x)) = r z) : BoundedEq d (law r) :=
  fun f hf hb => (h f hf hb).trans (sum_eq_of_convolution iu iv mu mv e f hf hb)

theorem normalize (m : ℝ) (hm : 0 < m) (mass : massValue d = some m)
    (h : BoundedEq d (law (fun x => m * r x))) :
    BoundedNormalized d (law r) := by
  refine ⟨m,hm,mass,fun f hf hb => ?_⟩
  rw [integrate_scaleValue, h f hf hb]
  change Value.mul (some m⁻¹) (partialIntegral volume (fun x => some (m*r x*f x))) =
    partialIntegral volume (fun x => some (r x*f x))
  rw [← partialIntegral_scale_nonzero _ _ (inv_ne_zero hm.ne')]
  apply congrArg (partialIntegral volume)
  funext x
  change some (m⁻¹ * (m*r x*f x)) = _
  rw [mul_assoc m, inv_mul_cancel_left₀ hm.ne']


private theorem push {α β : Type} (d : Option (D α)) (k : α → Option (D β))
    (f : β → Option ℝ) :
    (bindValue d (some k)).bind (fun q => integrate q f) =
      d.bind (fun q => integrate q (fun x => (k x).bind (fun q => integrate q f))) := by
  cases d with
  | none => rfl
  | some d => exact integrate_bind d k f

/-- Factoring the density of a joint draw is safe for bounded tests.
Even when the outer weight is zero we need a defined inner integral. -/
theorem joint {α : Type} (p q : ℝ → ℝ) (a b c : ℝ)
    {w : ℝ → ℝ → Option ℝ} {s : ℝ → ℝ → Option (D α)} {k : α → Option (D ℝ)}
    (hq : Integrable q) (hw : ∀ x y, w x y = some (p x * q y))
    (hs : ∀ x y, bindValue (s x y) (some k) = some (.dirac (a*x+c+b*y))) :
    BoundedEq (GraphFibre.realBindValue (bindValue lebesgueValue (some fun x =>
      bindValue lebesgueValue (some fun y => scaleValue (w x y) (s x y)))) (some k))
      (pair p q a b c) := by
  intro f hf hb
  rw [GraphFibre.realBind_total, push, push]
  simp_rw [push, integrate_scaleValue, ← push, hs, hw]
  unfold pair
  rw [applyLaw]
  change partialIntegral volume (fun x => Value.mul (some 1)
    (partialIntegral volume (fun y => Value.mul (some 1)
      (some (p x * q y * f (a*x+c+b*y)))))) = _
  simp_rw [Value.mul_one_left]
  apply congrArg (partialIntegral volume)
  funext x
  rw [applyLaw]
  have hi : Integrable (fun y => q y * f (a*x+c+b*y)) := by
    obtain ⟨C,hC⟩ := hb
    refine (hq.bdd_mul (hf.comp (show Measurable (fun y => a*x+c+b*y) by
      fun_prop)).aestronglyMeasurable ⟨C, fun y => hC _⟩).congr ?_
    exact Filter.Eventually.of_forall fun y => mul_comm _ _
  simp_rw [mul_assoc]
  exact partialIntegral_scale_defined volume (p x) _ ⟨_, partial_of_integrable hi⟩

theorem addConv {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) :
    (∫ x, f x + g x) = (∫ x, f x) + ∫ x, g x :=
  integral_add hf hg

theorem addInterval {f g : ℝ → ℝ} {x y : ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ t in x..y, f t + g t) = (∫ t in x..y, f t) + ∫ t in x..y, g t :=
  intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

private theorem productWindow (a b c d z : ℝ) (f g : ℝ → ℝ) (x : ℝ) :
    window a b f x * window c d g (z-x) =
    window (max a (z-d)) (min b (z-c)) (fun t => f t * g (z-t)) x := by
    have hx : x ∈ Icc (max a (z-d)) (min b (z-c)) ↔ x ∈ Icc a b ∧ z-x ∈ Icc c d := by
      simp only [mem_Icc, max_le_iff, le_min_iff]
      constructor <;> rintro ⟨⟨_,_⟩,⟨_,_⟩⟩ <;>
        exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
    by_cases a' : x ∈ Icc a b <;> by_cases b' : z-x ∈ Icc c d <;>
      simp [window, indicator, hx, a', b']

theorem pieceInt {a b c d z : ℝ} {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Integrable (fun x => window a b f x * window c d g (z-x)) := by
  simp_rw [productWindow]
  apply integrable
  fun_prop

theorem overlap (a b c d z : ℝ) (f g : ℝ → ℝ) :
    (∫ x, window a b f x * window c d g (z-x)) =
      if max a (z-d) ≤ min b (z-c) then
        ∫ x in max a (z-d)..min b (z-c), f x * g (z-x)
      else 0 := by
  simp_rw [productWindow]
  split
  · exact area ‹_› _
  · simp [window, Icc_eq_empty_of_lt (lt_of_not_ge ‹_›)]


theorem source (p q : ℝ → ℝ) (a b c : ℝ) (h : BoundedEq d (pair p q a b c))
    (t : BoundedEq (pair p q a b c) (law r)) : BoundedEq d (law r) :=
  fun f hf hb => (h f hf hb).trans (t f hf hb)

theorem condition (p q : ℝ → ℝ) (a b c m : ℝ) (h : BoundedEq d (pair p q a b c))
    (hm : 0 < m) (mass : massValue (pair p q a b c) = some m)
    (t : BoundedEq (pair p q a b c) (law (fun x => m * r x))) :
    BoundedNormalized d (law r) :=
  normalize m hm (h.mass.trans mass) (source p q a b c h t)

theorem equal {d e : Option (D ℝ)} (h : d = e) : BoundedEq d e := h ▸ fun _ _ _ => rfl

private theorem absoluteFromZero (t : ℝ) (n : ℕ) :
    (∫ x in (0:ℝ)..t, |x| * x^n) =
      if 0 ≤ t then (∫ x in (0:ℝ)..t, x^(n+1)) else -(∫ x in (0:ℝ)..t, x^(n+1)) := by
  split
  · rename_i h
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le h] at hx
    dsimp only
    rw [abs_of_nonneg hx.1, pow_succ, mul_comm]
  · rename_i h
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_ge (le_of_not_ge h)] at hx
    dsimp only
    rw [abs_of_nonpos hx.2, pow_succ, neg_mul, mul_comm]

theorem absoluteArea (a b : ℝ) (n : ℕ) :
    (∫ x in a..b, |x| * x^n) =
      (if 0 ≤ b then (∫ x in (0:ℝ)..b, x^(n+1)) else -(∫ x in (0:ℝ)..b, x^(n+1))) -
      (if 0 ≤ a then (∫ x in (0:ℝ)..a, x^(n+1)) else -(∫ x in (0:ℝ)..a, x^(n+1))) := by
  have hc : Continuous (fun x : ℝ => |x| * x^n) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable a 0) (hc.intervalIntegrable 0 b), intervalIntegral.integral_symm,
    absoluteFromZero, absoluteFromZero]
  ring

end QSym.Distribution.PolySpline

namespace QSym
macro "qsym_polynomial_joint" : tactic => `(tactic| (
  intro x y
  norm_num [Distribution.bindValue, Distribution.bind, Tensor.getValue, Tensor.consValue,
    Tensor.nilValue, QSym.Readable.vector, Binding.Expr.eval, Binding.Env.cons,
    Value.add, Value.mul, Functions.castQR, Functions.castZQ, Functions.castNZ, Function1.apply]
    <;> (try rw [show (1 : Fin 2) = Fin.succ (0 : Fin 1) from rfl, Fin.cases_succ, Fin.cases_zero]) <;> ring
))

macro "qsym_polynomial_axis" : tactic => `(tactic| (
  intro x
  norm_num [Distribution.PolySpline.window, Set.indicator, abs_eq_max_neg, max_def]
  all_goals split_ifs <;> first
    | ring1
    | (try simp only [not_and_or] at *)
      (try casesm* _ ∨ _) <;> linarith
))

/-- Closed endpoints can belong to two adjacent cells. A zero-width
overlap contributes zero, whichever side supplies the endpoint. -/
theorem Distribution.PolySpline.collapsed {a b v : ℝ} (h : b ≤ a) (e : a = b → v = 0) :
    (if a ≤ b then v else 0) = 0 := by
  split
  · exact e (le_antisymm ‹_› h)
  · rfl

macro "qsym_polynomial_cell" : tactic => `(tactic| (
  repeat' first
    | rw [max_eq_left (by linarith)]
    | rw [max_eq_right (by linarith)]
    | rw [min_eq_left (by linarith)]
    | rw [min_eq_right (by linarith)]
  repeat' first
    | rw [if_pos]; swap; solve | linarith | constructor <;> linarith
    | rw [if_neg]; swap; solve | linarith | rintro ⟨_,_⟩; linarith
    | rw [Distribution.PolySpline.collapsed]; rotate_left; linarith; intro h; rw [h]; ring1
  norm_num <;> ring
))

end QSym
