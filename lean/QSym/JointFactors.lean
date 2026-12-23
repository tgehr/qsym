import QSym.JointAffine
import QSym.RefinementBase

/-! Independent real draws, observed at bounded measurable probes.
A zero scalar still requires the whole summand to exist. Separate tests of
the two factor masses supply integrability, including on null branches. -/
noncomputable section
namespace QSym.Distribution.JointFactors
open MeasureTheory

abbrev V := Fin 2 → ℝ
def Good (d : Option (D ℝ)) (p : ℝ → ℝ) : Prop :=
  d = Convolution.law p ∧ Integrable p ∧ (∫ x, p x) = 1

theorem good {w : ℝ → Option ℝ} (p : ℝ → ℝ)
    (h : massValue (weightValue (some w) lebesgueValue) = some 1)
    (hw : ∀ x, w x = some (p x)) : Good (weightValue (some w) lebesgueValue) p := by
  refine ⟨Convolution.weight_law hw, ?_⟩
  rw [Convolution.weight_law hw] at h
  change partialIntegral volume (fun x => some (p x * 1)) = some 1 at h
  simp only [mul_one, partialIntegral] at h
  split at h
  · rename_i ha
    exact ⟨by simpa using ha.2, by simpa using h⟩
  · contradiction

variable {α : Type} {d e : Option (D α)} {t : α → Option ℝ} {v : ℝ}

def Test (d : Option (D α)) (t : α → Option ℝ) (v : ℝ) : Prop :=
  (d.bind fun a => integrate a t) = some v

theorem left (h : Test d t v) (hz : Test e t 0) : Test (addValue d e) t v := by
  unfold Test at *
  rw [integrate_addValue, h, hz, Value.add, add_zero]

theorem right (hz : Test d t 0) (h : Test e t v) : Test (addValue d e) t v := by
  unfold Test at *
  rw [integrate_addValue, hz, h, Value.add, zero_add]

theorem erase (w : ℝ) (h : Test d t w) : Test (scaleValue (some 0) d) t 0 := by
  unfold Test at *
  rw [integrate_scaleValue, h, Value.mul, zero_mul]

theorem unit (h : Test d t v) : Test (scaleValue (some 1) d) t v := by
  unfold Test at *
  rw [integrate_scaleValue, h, Value.mul, one_mul]

theorem flatten {m : Option (D (D α))} (h : Test m (fun a => integrate a t) v) :
    Test (bindValue m (some some)) t v := by
  cases m with
  | none => exact h
  | some a => exact (integrate_bind a some t).trans h

variable {a b : Option (D ℝ)} {p q : ℝ → ℝ} {f : V → ℝ}

theorem draw (hp : Good a p) {k : ℝ → Option (D α)} {g : ℝ → ℝ}
    (hi : Integrable (fun x => p x * g x))
    (h : ∀ x, Test (k x) t (g x)) :
    Test (bindValue a (some k)) t (∫ x, p x * g x) := by
  rw [hp.1]
  unfold Test at *
  refine (integrate_bind (.density (fun x => some (p x)) some) k t).trans ?_
  change partialIntegral volume (fun x => Value.mul (some (p x))
    ((k x).bind fun m => integrate m t)) = _
  simp_rw [h]
  exact Convolution.partial_of_integrable hi

private theorem bounded {X : Type} [MeasurableSpace X] {μ : Measure X}
    {r : X → ℝ} (hr : Integrable r μ) {g : X → V} (hg : Measurable g)
    (hf : Measurable f) (hb : ∃ C, ∀ x, ‖f x‖ ≤ C) :
    Integrable (fun x => r x * f (g x)) μ := by
  obtain ⟨C,hC⟩ := hb
  exact (hr.bdd_mul (hf.comp hg).aestronglyMeasurable ⟨C, fun x => hC (g x)⟩).congr
    (Filter.Eventually.of_forall fun _ => mul_comm _ _)

theorem row (hq : Good b q) (hf : Measurable f) (hb : ∃ C, ∀ x, ‖f x‖ ≤ C)
    (g : ℝ → V) (mg : Measurable g) {k : ℝ → Option (D α)}
    (h : ∀ y, Test (k y) t (f (g y))) :
    Test (bindValue b (some k)) t (∫ y, q y * f (g y)) :=
  draw hq (bounded hq.2.1 mg hf hb) h

/-- The product theorem is independent of coordinate order and accepts any
measurable recording map. No reordering is performed until the terminal test. -/
theorem product (hp : Good a p) (hq : Good b q) (g : ℝ × ℝ → V) (mg : Measurable g)
    {m : Option (D V)} (r : V → ℝ)
    (changeVar : ∀ f : V → ℝ, (∫ z, r z * f z) =
      ∫ z : ℝ × ℝ, p z.1 * q z.2 * f (g z))
    (h : ∀ (f : V → ℝ), Measurable f → (∃ C, ∀ x, ‖f x‖ ≤ C) →
        Integrable (fun x => p x * ∫ y, q y * f (g (x,y))) →
        Test m (fun x => some (f x)) (∫ x, p x * ∫ y, q y * f (g (x,y)))) :
    JointDensity m r := by
  have result (f : V → ℝ) (hf : Measurable f) (hb : ∃ C, ∀ x, ‖f x‖ ≤ C) :
      Test m (fun x => some (f x)) (∫ z, r z * f z) := by
    have hi := bounded (hp.2.1.mul_prod hq.2.1) mg hf hb
    have eq : (fun x => p x * ∫ y, q y * f (g (x,y))) =
        fun x => ∫ y, p x * q y * f (g (x,y)) := by
      funext x
      simp only [mul_assoc, integral_const_mul]
    rw [changeVar, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      integral_prod _ hi, ← eq]
    exact h f hf hb (by rw [eq]; exact hi.integral_prod_left)
  refine ⟨?_,result⟩
  have one := result (fun _ => 1) measurable_const ⟨‖(1:ℝ)‖,fun _ => le_rfl⟩
  rw [changeVar] at one
  simp only [mul_one] at one
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      integral_prod _ (hp.2.1.mul_prod hq.2.1)] at one
  simp only [integral_const_mul, hq.2.2, mul_one, hp.2.2] at one
  exact one

theorem ordered (hp : Good a p) (hq : Good b q) {m : Option (D V)}
    (h : ∀ (f : V → ℝ), Measurable f → (∃ C, ∀ x, ‖f x‖ ≤ C) →
        Integrable (fun x => p x * ∫ y, q y * f ![x,y]) →
        Test m (fun x => some (f x)) (∫ x, p x * ∫ y, q y * f ![x,y])) :
    JointDensity m (fun z => p (z 0) * q (z 1)) := by
  refine product hp hq _ (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.measurable _ ?_ h
  intro f
  rw [← ((volume_preserving_finTwoArrow ℝ).symm _).integral_comp']
  rfl

theorem reversed (hp : Good a p) (hq : Good b q) {m : Option (D V)}
    (h : ∀ (f : V → ℝ), Measurable f → (∃ C, ∀ x, ‖f x‖ ≤ C) →
        Integrable (fun x => p x * ∫ y, q y * f ![y,x]) →
        Test m (fun x => some (f x)) (∫ x, p x * ∫ y, q y * f ![y,x])) :
    JointDensity m (fun z => q (z 0) * p (z 1)) := by
  refine product hp hq _ ((MeasurableEquiv.finTwoArrow (α := ℝ)).symm.measurable.comp measurable_swap) _ ?_ h
  intro f
  rw [← ((volume_preserving_finTwoArrow ℝ).symm _).integral_comp',
      show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      ← integral_prod_swap]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => congrArg (· * f ![z.2,z.1]) (mul_comm _ _)

end QSym.Distribution.JointFactors

namespace QSym.Distribution.JointFactors
open MeasureTheory

noncomputable def average (q f : ℝ → ℝ) : ℝ := ∫ y, q y * f y

def Marked (d : Option (D (D V))) (r : V → ℝ) (error : ℝ) : Prop :=
  error = 0 ∧ massValue d = some 1 ∧ JointDensity (bindValue d (some some)) r

theorem mask_decide {A : Type} [Zero A] (p : Prop) [Decidable p] (x : Option A) :
    Value.mask (some (decide p)) x = if p then x else some 0 := by
  by_cases a : p <;> simp [a,Value.mask]

open Lean.Parser.Tactic
macro "qsym_factor_eval" loc:(location)? : tactic => `(tactic| (
  simp only [Binding.Expr.evalDirect_eq, Convolution.eval_mul, Convolution.eval_add,
    Readable.vector, Readable.consV, Readable.nilV, Binding.Expr.eval, Binding.Env.cons,
    Binding.definedValue, Binding.guardValue, diracValue, Value.add, Value.mul, Option.map_some,
    Option.isSome, Expr.eval_productR, Expr.eval_sumR, Region.fold, Positive.repeat, Expr.eval,
    Option.some_bind, Int.cast_zero, Int.cast_one, Rat.cast_zero, Rat.cast_one, Tensor.consValue, Tensor.nilValue,
    Functions.castQR, Functions.castZQ, Functions.castNZ, Function1.apply, if_true] $[$loc]?
))

macro "qsym_factor_weight" : tactic => `(tactic| (
  clear * -
  intro x
  norm_num [← Bool.decide_and, Value.lt,Value.le,mask_decide,Value.and_decide,Value.inv,Value.mul,Value.add,
    Functions.sqrtR,Functions.expR,Functions.pi,Function1.apply,Real.pi_pos,Real.pi_pos.le,Real.pi_pos.ne']
  all_goals
    try simp only [← Bool.decide_and, mask_decide]
    try split_ifs
    all_goals
      try simp [*,Value.mask,Value.mul,Value.add,Value.and_decide,Real.pi_pos.ne']
      try split_ifs
      all_goals try first | rfl | linarith [Real.pi_pos]
))

macro "qsym_factor_point" : tactic => `(tactic| rfl)
macro "qsym_factor_map" : tactic => `(tactic| (apply measurable_pi_lambda; intro i; fin_cases i <;> simp <;> fun_prop))
end QSym.Distribution.JointFactors
