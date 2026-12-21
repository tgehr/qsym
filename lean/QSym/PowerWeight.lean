import QSym.DistributionPower
import QSym.ImageDensity
import QSym.FlatObservation

/-! Change variables after reducing a program against an arbitrary test.
The coordinate and its likelihood may have different exponents. Prove
the residual row on the whole line before discarding null endpoints. -/
noncomputable section
namespace QSym.Distribution.PowerWeight
open MeasureTheory Set Filter Convolution ImageDensity

def input (r : ℝ) : ℝ → ℝ := (Icc 0 1).indicator (fun x => x ^ r)

def density (p k : ℝ) (y : ℝ) : ℝ :=
  if (0 < y ∨ y = 0 ∧ 0 < k) ∧ y ≤ 1 then p⁻¹ * y ^ k else 0

theorem evidence {r : ℝ} (hr : -1 < r) :
    massValue (law (input r)) = some ((r+1)⁻¹) := by
  obtain ⟨hi, hv⟩ := StepSource.power_integral_zero zero_le_one hr
  have hi' : Integrable (input r) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_Icc_iff_integrableOn_Ioo.mpr hi)
  change partialIntegral volume (fun x => some (input r x * 1)) = _
  simp_rw [mul_one]
  rw [partial_of_integrable hi', input, integral_indicator measurableSet_Icc,
    integral_Icc_eq_integral_Ioo, hv, Real.one_rpow, one_mul]

theorem image {p r k : ℝ} (hp : 0 < p) (he : p-1+p*k = r) :
    Transport (input r) (fun x => x ^ p) (density p k) := by
  have inside (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) : x^p ∈ Ioc (0:ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos hx.1 _, Real.rpow_le_one hx.1.le hx.2 hp.le⟩
  refine branch (s := Ioc 0 1) (u := Ioc 0 1) (d := fun x => p * x^(p-1))
    measurableSet_Ioc measurableSet_Ioc
    (fun x hx y hy h => (Real.strictMonoOn_rpow_Ici_of_exponent_pos hp).injOn hx.1.le hy.1.le h)
    (fun x hx => Real.hasDerivAt_rpow_const (.inl hx.1.ne')) ?_ ?_ ?_ ?_
  · exact Subset.antisymm (image_subset_iff.mpr inside) (fun y hy =>
      ⟨y ^ p⁻¹, ⟨Real.rpow_pos_of_pos hy.1 _, Real.rpow_le_one hy.1.le hy.2 (by positivity)⟩,
        Real.rpow_inv_rpow hy.1.le hp.ne'⟩)
  · filter_upwards [show ∀ᵐ x : ℝ, x ≠ 0 from by simp [ae_iff]] with x hx h
    exact indicator_of_not_mem (fun h' : x ∈ Icc (0:ℝ) 1 => h ⟨lt_of_le_of_ne h'.1 hx.symm, h'.2⟩) _
  · intro y hy
    unfold density
    split
    · next h =>
        obtain (hpos | ⟨h0,hk⟩) := h.1
        · exact False.elim (hy ⟨hpos,h.2⟩)
        · rw [h0, Real.zero_rpow hk.ne', mul_zero]
    · rfl
  · intro x hx
    have h := inside x hx
    rw [density, if_pos ⟨Or.inl h.1, h.2⟩, input,
      indicator_of_mem (show x ∈ Icc (0:ℝ) 1 from ⟨hx.1.le, hx.2⟩),
      abs_of_pos (mul_pos hp (Real.rpow_pos_of_pos hx.1 _)), ← Real.rpow_mul hx.1.le,
      ← he, Real.rpow_add hx.1 (p-1)]
    field_simp
    ring

variable {d : Option (D (D ℝ))} {w : (D ℝ → Option ℝ) → ℝ → Option ℝ}

def Row (w : (D ℝ → Option ℝ) → ℝ → Option ℝ) (p r : ℝ) : Prop :=
  ∀ (t : D ℝ → Option ℝ) (f : ℝ → ℝ) (z : ℝ),
    (∀ y, t (.dirac y) = some (f y)) → t .zero = some z →
    ∀ x, w t x = some (input r x * f (x ^ p))

private theorem weighted (p r k : ℝ) (hp : 0 < p) (he : p-1+p*k = r)
    (row : Row w p r) (t : D ℝ → Option ℝ) (f : ℝ → ℝ) (z : ℝ)
    (hf : ∀ y, t (.dirac y) = some (f y)) (hz : t .zero = some z) :
    massValue (weightValue (some (w t)) lebesgueValue) = pair (density p k) f := by
  rw [mass_weight_test]
  change partialIntegral volume (fun x => Value.mul (some 1) (w t x)) = _
  simp_rw [Value.mul_one_left, row t f z hf hz]
  exact image hp he f

theorem raw (p r k : ℝ)
    (h : observeWith d = some (fun g => massValue (weightValue (some (w g)) lebesgueValue)))
    (hp : 0 < p) (he : p-1+p*k = r) (row : Row w p r) :
    TotalEq d (withFailure (law (density p k)) 0) := by
  refine raw_of_linear h ?_
  intro t
  rw [Marks.with_failure_zero]
  exact weighted p r k hp he row (fun z => some (t z)) (fun x => t (.dirac x)) (t .zero)
    (fun _ => rfl) rfl

theorem success (p r k : ℝ)
    (h : observeWith d = some (fun g => massValue (weightValue (some (w g)) lebesgueValue)))
    (hp : 0 < p) (he : p-1+p*k = r) (row : Row w p r) :
    TotalEq (GraphFibre.realBindValue d (some some)) (law (density p k)) := by
  refine raw_flat_linear h ?_
  intro t
  exact weighted p r k hp he row (fun v => integrate v (fun y => some (t y))) t 0
    (fun _ => rfl) rfl

theorem conditional (p r k z : ℝ)
    (h : observeWith d = some (fun g => massValue (weightValue (some (w g)) lebesgueValue)))
    (hp : 0 < p) (hr : -1 < r) (he : p-1+p*k = r) (hz : z = (r+1)⁻¹)
    (row : Row w p r) :
    Normalized d (withFailure (scaleValue (some z⁻¹) (law (density p k))) 0) := by
  have ht := raw p r k h hp he row
  have hm := (image hp he).mass.symm.trans (evidence hr)
  refine ⟨z, by rw [hz]; exact inv_pos.mpr (by linarith),
    ht.mass.trans ((Marks.mass.trans hm).trans (congrArg some hz.symm)), ?_⟩
  intro t
  rw [integrate_scaleValue, ht t, Marks.with_failure_zero, Marks.with_failure_zero, integrate_scaleValue]

theorem posterior (p r k z : ℝ)
    (h : observeWith d = some (fun g => massValue (weightValue (some (w g)) lebesgueValue)))
    (hp : 0 < p) (hr : -1 < r) (he : p-1+p*k = r) (hz : z = (r+1)⁻¹)
    (row : Row w p r) :
    Normalized (GraphFibre.realBindValue d (some some))
      (scaleValue (some z⁻¹) (law (density p k))) := by
  have ht := success p r k h hp he row
  have hm := (image hp he).mass.symm.trans (evidence hr)
  refine ⟨z, by rw [hz]; exact inv_pos.mpr (by linarith),
    ht.mass.trans (hm.trans (congrArg some hz.symm)), ?_⟩
  intro t
  rw [integrate_scaleValue, ht t, integrate_scaleValue]

theorem power {x p : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) :
    Functions.powerR.apply (some x) (some p) = some (x ^ p) := by
  have hd : Functions.powerR.domain x p :=
    hx.eq_or_lt.elim (fun h => .inr (.inl ⟨h.symm,hp⟩)) Or.inl
  simp [Function2.apply, hd, show Functions.powerR.value = Real.rpow from rfl, Real.rpow_eq_pow]

theorem not_lt_zero {x p : ℝ} (hx : 0 ≤ x) : ¬ x ^ p < 0 :=
  not_lt.mpr (Real.rpow_nonneg hx _)

theorem not_gt_one {x p : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) (hp : 0 ≤ p) :
    ¬ 1 < x ^ p := not_lt.mpr (Real.rpow_le_one hx hu hp)

theorem not_le_one {x p : ℝ} (hu : 1 < x) (hp : 0 < p) :
    ¬ x ^ p ≤ 1 := not_le.mpr (Real.one_lt_rpow hu hp)

theorem powers {x a b : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    x ^ a * x ^ b = x ^ (a+b) := (Real.rpow_add_of_nonneg hx ha hb).symm

theorem combine {x a b : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (v : ℝ) :
    x ^ a * (x ^ b * v) = x ^ (a+b) * v := by rw [← mul_assoc, powers hx ha hb]

theorem increase {x a : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) :
    x * x ^ a = x ^ (1+a) := by rw [Real.rpow_add_of_nonneg hx zero_le_one ha, Real.rpow_one]

theorem increase_mul {x a : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (v : ℝ) :
    x * (x ^ a * v) = x ^ (1+a) * v := by rw [← mul_assoc, increase hx ha]

macro "qsym_weighted_power " p:term:max r:term:max k:term:max z:term:max h:term:arg : tactic =>
  `(tactic| (
  first
  | refine conditional $p $r $k $z $h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_
  | refine posterior $p $r $k $z $h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_
  | refine raw $p $r $k $h (by norm_num) (by norm_num) ?_
  | refine success $p $r $k $h (by norm_num) (by norm_num) ?_
  intro t f z ht hz x
  simp only [Binding.Env.cons, Option.some_bind, Option.map_some, diracValue, zeroValue, Function1.apply]
  norm_num
  by_cases hn : x < 0
  · norm_num [input, Set.indicator, hn, not_le.mpr hn, hz, Value.le, Value.lt,
      Value.and, Value.or, Value.mask, Value.add, Value.mul]
  have hx : 0 ≤ x := le_of_not_gt hn
  by_cases hu : x ≤ 1
  · simp (disch := positivity) [input, Set.indicator, hn, hx, hu, not_lt.mpr hu, ht, hz,
      Value.le, Value.lt, Value.and, Value.or, Value.mask, Value.add, Value.mul, Functions.sqrtR,
      power hx, Real.sqrt_eq_rpow, Real.rpow_nonneg hx, Real.rpow_le_one hx hu,
      not_lt_zero hx, not_gt_one hx hu] <;>
      simp (disch := positivity) only [mul_comm, mul_left_comm, mul_assoc, powers hx, combine hx,
        increase hx, increase_mul hx] <;> norm_num <;> ring
  have hu' := not_le.mp hu
  simp (disch := positivity) [input, Set.indicator, hn, hx, hu, hu', ht, hz,
    Value.le, Value.lt, Value.and, Value.or, Value.mask, Value.add, Value.mul, Functions.sqrtR,
    power hx, Real.rpow_nonneg hx, Real.one_lt_rpow hu', not_lt_zero hx, not_le_one hu']
))

#qsym_check_axioms raw
#qsym_check_axioms success
#qsym_check_axioms conditional
#qsym_check_axioms posterior
end QSym.Distribution.PowerWeight

namespace QSym.Distribution.PowerWeight
open MeasureTheory Set Convolution

/-- Integer powers of both x and 1-x are closed under multiplication.
Integration by parts computes their evidence without expanding the
polynomial or requiring special functions. -/
def area (r : ℕ) : ℕ → ℝ
  | 0 => (r+1 : ℝ)⁻¹
  | s+1 => ((s+1 : ℝ) / (r+1 : ℝ)) * area (r+1) s

theorem area_eq (r s : ℕ) :
    (∫ x in (0:ℝ)..1, x^r * (1-x)^s) = area r s := by
  induction s generalizing r with
  | zero => simp [area, integral_pow]
  | succ s ih =>
    let f := fun x : ℝ => x^(r+1) * (1-x)^(s+1)
    let g := fun x : ℝ => (r+1 : ℝ) * (x^r * (1-x)^(s+1)) -
      (s+1 : ℝ) * (x^(r+1) * (1-x)^s)
    have hd (x : ℝ) : HasDerivAt f (g x) x := by
      refine (((hasDerivAt_id' x).pow (r+1)).mul
        (((hasDerivAt_id' x).const_sub 1).pow (s+1))).congr_deriv ?_
      simp [g]; ring
    have h := intervalIntegral.integral_deriv_eq_sub' (a := 0) (b := 1) f
      (funext fun x => (hd x).deriv) (fun x _ => (hd x).differentiableAt)
      (by unfold g; exact Continuous.continuousOn (by fun_prop))
    unfold g at h
    rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
         (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ih] at h
    simp [f] at h
    rw [area]
    field_simp
    linarith

def polynomial (c : ℝ) (r s : ℕ) : ℝ → ℝ :=
  (Icc 0 1).indicator (fun x => c * (x^r * (1-x)^s))

theorem poly_mass (c : ℝ) (r s : ℕ) :
    massValue (law (polynomial c r s)) = some (c * area r s) := by
  have hi : Integrable (polynomial c r s) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (Continuous.integrableOn_Icc (by fun_prop))
  change partialIntegral volume (fun x => some (polynomial c r s x * 1)) = _
  simp_rw [mul_one]
  rw [partial_of_integrable hi, polynomial, integral_indicator measurableSet_Icc,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul, area_eq]

variable {a : Option (D (D ℝ))} {rhs : Option ((D ℝ → Option ℝ) → Option ℝ)}

def Scores (rhs : Option ((D ℝ → Option ℝ) → Option ℝ)) (c : ℝ) (r s : ℕ) : Prop :=
  ∀ (t : D ℝ → Option ℝ) (f : ℝ → ℝ) (z : ℝ),
    (∀ x, t (.dirac x) = some (f x)) → t .zero = some z →
    rhs.bind (· t) =
      massValue (weightValue (some (fun x => some (polynomial c r s x * f x))) lebesgueValue)

private theorem pair_mass (u f : ℝ → ℝ) :
    massValue (weightValue (some (fun x => some (u x * f x))) lebesgueValue) =
    ImageDensity.pair u f := by
  rw [mass_weight_test]
  change partialIntegral volume (fun x => Value.mul (some 1) (some (u x * f x))) = _
  simp_rw [Value.mul_one_left]
  rfl

theorem poly_raw (c : ℝ) (r s : ℕ) (h : observeWith a = rhs) (hs : Scores rhs c r s) :
    TotalEq a (withFailure (law (polynomial c r s)) 0) := by
  refine raw_of_linear h ?_
  intro t
  rw [Marks.with_failure_zero]
  exact (hs (fun d => some (t d)) (fun x => t (.dirac x)) (t .zero) (fun _ => rfl) rfl).trans
    (pair_mass _ _)

theorem poly_success (c : ℝ) (r s : ℕ) (h : observeWith a = rhs) (hs : Scores rhs c r s) :
    TotalEq (GraphFibre.realBindValue a (some some)) (law (polynomial c r s)) := by
  refine raw_flat_linear h ?_
  intro t
  exact (hs (fun d => integrate d (fun x => some (t x))) t 0 (fun _ => rfl) rfl).trans
    (pair_mass _ _)

theorem poly_norm (c : ℝ) (r s : ℕ) (z : ℝ) (h : observeWith a = rhs)
    (hz : z = c * area r s) (hp : 0 < z) (hs : Scores rhs c r s) :
    Normalized a (withFailure (scaleValue (some z⁻¹) (law (polynomial c r s))) 0) := by
  have ht := poly_raw c r s h hs
  refine ⟨z, hp, ht.mass.trans (Marks.mass.trans ((poly_mass c r s).trans (congrArg some hz.symm))), ?_⟩
  intro t
  rw [integrate_scaleValue, ht t, Marks.with_failure_zero, Marks.with_failure_zero, integrate_scaleValue]

theorem poly_posterior (c : ℝ) (r s : ℕ) (z : ℝ) (h : observeWith a = rhs)
    (hz : z = c * area r s) (hp : 0 < z) (hs : Scores rhs c r s) :
    Normalized (GraphFibre.realBindValue a (some some))
      (scaleValue (some z⁻¹) (law (polynomial c r s))) := by
  have ht := poly_success c r s h hs
  refine ⟨z, hp, ht.mass.trans ((poly_mass c r s).trans (congrArg some hz.symm)), ?_⟩
  intro t
  rw [integrate_scaleValue, ht t, integrate_scaleValue]

macro "qsym_weighted_poly " c:term:max r:term:max s:term:max z:term:max h:term:arg : tactic =>
  `(tactic| (
  first
  | refine poly_norm $c $r $s $z $h (by norm_num [area]) (by norm_num) ?_
  | refine poly_posterior $c $r $s $z $h (by norm_num [area]) (by norm_num) ?_
  | refine poly_raw $c $r $s $h ?_
  | refine poly_success $c $r $s $h ?_
  intro t f z ht hz
  have mult (a b : ℝ) : Value.mul (some a) (some b) = some (a*b) := rfl
  norm_num [Binding.Env.cons, diracValue, zeroValue, ht, hz, mult, Value.add_zero_right, Value.add_zero_left]
  apply congrArg massValue
  apply congrArg (fun g => weightValue (some g) lebesgueValue)
  funext x
  by_cases hl : 0 ≤ x <;> by_cases hu : x ≤ 1 <;>
    norm_num [polynomial, Set.indicator, hl, hu, Value.mask, Value.le, Value.lt,
      Value.and, Value.or, Value.mul, Value.add, ← not_le] <;> ring
))

#qsym_check_axioms poly_raw
#qsym_check_axioms poly_norm
#qsym_check_axioms poly_success
#qsym_check_axioms poly_posterior
end QSym.Distribution.PowerWeight
