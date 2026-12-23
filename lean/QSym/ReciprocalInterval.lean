import QSym.UniformPartition
import QSym.DistributionPower
import QSym.DistributionAtomRows
import QSym.UniformLaw
import QSym.MarkedSpline

/-! Recover a density after tagging and projecting continuous draws.
The reciprocal integral is a separate terminal rule on real test scores.
The row identity applies even outside the support and at the endpoints. -/
noncomputable section
namespace QSym.Distribution.ReciprocalInterval
open MeasureTheory Set

theorem retained (f : ℝ → Option ℝ) (y : ℝ) (hf : ∀ x, ∃ z, f x = some z) :
    densityAtValue (GraphFibre.realBindValue
      (bindValue (weightValue (some f) lebesgueValue)
        (some fun x => some (.dirac (.dirac x)))) (some some)) (some y) = f y := by
  choose w hw using hf
  rw [Convolution.weight_law hw, hw]
  change densityAt (GraphFibre.realIntegralRows
    (fun x => .scale (w x) (.dirac x))) y = some (w y)
  rw [GraphFibre.realIntegralRows_of_atoms _ w (fun x => x)
      (by intro x; simp [GraphFibre.atomRow]), GraphFibre.coordinates_density]
  exact densityAt_density _ _

def kernel (l u : ℝ) := (Icc l u).indicator (fun x => x⁻¹)
def pdf (c l u x : ℝ) := kernel l u x * c

theorem mass {l u : ℝ} (hl : 0 < l) (hu : l < u) (c : ℝ) :
    massValue (Convolution.law (pdf c l u)) = some (Real.log (u/l)*c) := by
  obtain ⟨hi, he⟩ := StepSource.power_integral (r := -1) hl hu.le
  simp only [Real.rpow_neg_one, neg_add_cancel, ne_eq, not_true_eq_false, if_false] at hi he
  have hi' : Integrable (kernel l u) volume :=
    (integrableOn_Icc_iff_integrableOn_Ioo.mpr hi).integrable_indicator measurableSet_Icc
  change partialIntegral volume (fun x => some (pdf c l u x * 1)) = _
  simp only [mul_one, pdf]
  rw [partialIntegral_valid _ _ (fun _ => ⟨_,rfl⟩) (hi'.mul_const c)]
  simp only [Option.getD_some, integral_mul_const, kernel, integral_indicator measurableSet_Icc,
      integral_Icc_eq_integral_Ioo, he, Real.log_div (hl.trans hu).ne' hl.ne']


def action (q : ℝ → Option ℝ) (k : ℝ → Option (D (D ℝ))) (x : ℝ) (f : D ℝ → ℝ) :=
  integrate ((scaleValue (Value.mul (some 1) (q x)) (k x)).getD .invalid) (fun z => some (f z))

theorem collect {l u c : ℝ} {q : ℝ → Option ℝ} {k : ℝ → Option (D (D ℝ))}
    (h : ∀ (x : ℝ) (f : D ℝ → ℝ), action q k x f = some (pdf c l u x * f (.dirac x))) :
    TotalEq (bindValue (weightValue (some q) lebesgueValue) (some k))
      (withFailure (Convolution.law (pdf c l u)) 0) := by
  intro f
  rw [Marks.with_failure_zero]
  change partialIntegral volume (fun x => action q k x f) =
    partialIntegral volume (fun x => some (pdf c l u x * f (.dirac x)))
  exact congrArg (partialIntegral volume) (funext fun x => h x f)

/-- Any positive multiple of the reciprocal on a positive interval
has the same posterior. Retain the scale for the evidence computation. -/
theorem normalize (c : ℝ) {l u r : ℝ} {d : Option (D (D ℝ))}
    (hc : 0 < c) (hl : 0 < l) (hu : l < u) (hr : u/l = r)
    (h : TotalEq d (withFailure (Convolution.law (pdf c l u)) 0)) :
    Normalized d (withFailure (Convolution.law (pdf (Real.log r)⁻¹ l u)) 0) := by
  subst r
  have hp : 0 < Real.log (u / l) := Real.log_pos ((one_lt_div hl).2 hu)
  let z := Real.log (u/l)*c
  have hz : 0 < z := mul_pos hp hc
  refine ⟨z, hz, h.mass.trans (Marks.mass.trans (mass hl hu c)), ?_⟩
  intro f
  have scaled : ((scaleValue (some z⁻¹) d).bind fun t => integrate t (fun x => some (f x))) =
      Value.mul (some z⁻¹) (d.bind fun t => integrate t (fun x => some (f x))) := by
    cases d <;> rfl
  rw [scaled, h f, Marks.with_failure_zero, Marks.with_failure_zero]
  change Value.mul (some z⁻¹) (partialIntegral volume (fun x => some (pdf c l u x * f (.dirac x)))) =
    partialIntegral volume (fun x => some (pdf (Real.log (u/l))⁻¹ l u x * f (.dirac x)))
  rw [← partialIntegral_scale_nonzero volume _ (inv_pos.mpr hz).ne']
  congr 1
  funext x
  simp only [pdf, z, Value.mul, Option.some.injEq, mul_inv]
  field_simp
  ring

theorem leSome (a b : ℝ) : Value.le (some a) (some b) = some (if a ≤ b then true else false) := by simp [Value.le]
theorem ltSome (a b : ℝ) : Value.lt (some a) (some b) = some (if a < b then true else false) := by simp [Value.lt]
theorem notSome (a : Bool) : Value.not (some a) = some (!a) := rfl
theorem nzSome (a : ℝ) : Value.nonzero (some a) = some (if a = 0 then false else true) := by by_cases h : a = 0 <;> simp [Value.nonzero,h]
theorem invSome (a : ℝ) : Value.inv (some a) = if a = 0 then none else some a⁻¹ := by simp [Value.inv]
theorem chooseSome {α : Type} (p : Bool) (x y : Option α) :
    Binding.conditionalValue (some p) x y = if p then x else y := rfl
theorem mapSome {α β : Type} (f : α → β) (x : α) : Option.map f (some x) = some (f x) := rfl

theorem bindDensity {α : Type} (p : ℝ → Option ℝ) (k : ℝ → Option (D α)) :
    bindValue (weightValue (some p) lebesgueValue) (some k) =
      some (.integral (fun r => (scaleValue (Value.mul (some 1) (p r)) (k r)).getD .invalid)) := rfl

theorem retainedSome (g : ℝ → ℝ) (y : ℝ) :
    densityAtValue (GraphFibre.realBindValue
      (bindValue (weightValue (some fun x => some (g x)) lebesgueValue)
        (some fun x => some (.dirac (.dirac x)))) (some some)) (some y) = some (g y) :=
  retained _ _ (fun _ => ⟨_,rfl⟩)
theorem emptyDensity (x : ℝ) : densityAt .zero x = some 0 := by simp [densityAt, realFibre, RealDensityFibre.density]

macro "qsym_reciprocal_interval " c:term:max a:term:max b:term:max : tactic => `(tactic| (
  qsym_uniform_eval
  first
  | refine normalize $c (by norm_num) (by norm_num) (by norm_num) (by norm_num) (collect ?_)
  | refine collect ?_
  intro x f
  simp only [action, Functions.castQR, Functions.castZQ, Functions.castNZ, Function1.apply,
    Option.some_bind, Option.map_some, if_true, if_pos, Int.cast_ofNat, Rat.cast_intCast,
    Int.cast_natCast, Nat.cast_ofNat, Nat.cast_zero, Rat.cast_zero, Nat.cast_one, Rat.cast_one, Int.cast_neg, Rat.cast_neg, Int.cast_one, Int.cast_zero, Rat.cast_div,
    Rat.cast_ofNat, Value.mul, Value.add, add_neg_cancel, neg_one_mul, mul_neg]
  rcases lt_trichotomy x 0 with h | h | h
  focus
    have h₂ : ¬ $a * x ≤ $b * x := by linarith
    have h₃ : $a * x + -($b*x) ≠ 0 := by linarith
    have h₄ : $b*x + -($a * x) ≠ 0 := by linarith
    have h₅ : $b*x + -(x*$a) ≠ 0 := by linarith
    try simp only [one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add, neg_zero] at *
    simp only [mapSome, chooseSome, leSome, ltSome, nzSome, notSome, invSome, Uniform.Partition.both,
      Uniform.Partition.either, Uniform.Partition.mask_value, Option.some_bind, Value.mul, Value.add,
      Bool.true_and, Bool.false_and, Bool.true_or, Bool.false_or, Bool.not_true, Bool.not_false,
      Bool.true_eq_false, Bool.false_eq_true, if_true, if_false, zero_mul, mul_zero, add_zero, zero_add,
      h, h₂, h₃, h₄, h₅, not_le.mpr h]
  rotate_left
  focus
    subst x
    try simp only [one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add, neg_zero] at *
    simp only [mapSome, chooseSome, leSome, ltSome, nzSome, notSome, invSome, Uniform.Partition.both,
      Uniform.Partition.either, Uniform.Partition.mask_value, Option.some_bind, Value.mul, Value.add,
      Bool.true_and, Bool.false_and, Bool.true_or, Bool.false_or, Bool.not_true, Bool.not_false,
      Bool.true_eq_false, Bool.false_eq_true, if_true, if_false, zero_mul, mul_zero, add_zero, zero_add,
      neg_zero, lt_self_iff_false, le_refl, Value.masked_undefined, Value.inverse_zero, Value.mask]
  rotate_left
  focus
    have h₂ : $a * x ≤ $b * x := by linarith
    have h₃ : $a * x + -($b*x) ≠ 0 := by linarith
    have h₄ : $b*x + -($a * x) ≠ 0 := by linarith
    have h₅ : $b*x + -(x*$a) ≠ 0 := by linarith
    try simp only [one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add, neg_zero] at *
    simp only [mapSome, chooseSome, leSome, ltSome, nzSome, notSome, invSome, Uniform.Partition.both,
      Uniform.Partition.either, Uniform.Partition.mask_value, Option.some_bind, Value.mul, Value.add,
      Bool.true_and, Bool.false_and, Bool.true_or, Bool.false_or, Bool.not_true, Bool.not_false,
      Bool.true_eq_false, Bool.false_eq_true, if_true, if_false, zero_mul, mul_zero, add_zero, zero_add,
      h.le, h₂, h₃, h₄, h₅, not_lt.mpr h.le, retainedSome]
    try simp only [bindDensity]
  all_goals norm_num [zeroValue, addValue, scaleValue, integrate, Value.add, Value.mul, densityAtValue,
    GraphFibre.realBindValue, GraphFibre.realBind, bindValue, Distribution.bind, emptyDensity, pdf, kernel,
    Set.indicator]
  all_goals try split_ifs
  all_goals try simp_all only [Bool.true_and, Bool.false_and, Bool.false_eq_true, Bool.true_eq_false,
    if_true, if_false, Nat.cast_one, Nat.cast_zero, Int.cast_one, Int.cast_zero, Rat.cast_one, Rat.cast_zero,
    Int.cast_natCast, Rat.cast_intCast, mul_zero, zero_mul, one_mul, mul_one]
  all_goals try simp only [true_and, and_true, not_true_eq_false, not_and_or, not_le] at *
  all_goals try casesm* _ ∨ _
  all_goals first | rfl | contradiction | linarith | (ring_nf <;> field_simp <;> ring)
))

end QSym.Distribution.ReciprocalInterval
