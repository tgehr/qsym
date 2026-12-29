import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import QSym.Distribution
import QSym.Functions
import QSym.GaussianConvolution
import QSym.AxiomCheck

/-! Rays in a Gaussian coordinate divided by the square root of an
independent gamma coordinate. The rates and the threshold are arbitrary.
The half power in the gamma weight combines with the square-root Jacobian
to leave a first exponential moment. -/
noncomputable section
namespace QSym.Distribution.StudentRatio
open MeasureTheory Set Filter Real
open scoped Topology
set_option maxHeartbeats 700000

def curve (u : ℝ) : ℝ := (1 + u^2)⁻¹ ^ 2

private theorem curve_int : Integrable curve := by
  apply integrable_inv_one_add_sq.mono' (by apply Measurable.aestronglyMeasurable; unfold curve; fun_prop)
  filter_upwards with u
  rw [curve, Real.norm_of_nonneg (sq_nonneg _)]
  have h : 0 < 1+u^2 := by positivity
  rw [inv_pow]
  exact (inv_le_inv₀ (sq_pos_of_pos h) h).mpr (by nlinarith [sq_nonneg u, sq_nonneg (u^2)])

def cdf (u : ℝ) : ℝ := (u / (1 + u^2) + arctan u) / π + 1/2

theorem integrate_curve (z : ℝ) :
    (∫ u in Iic z, curve u) = (z / (1+z^2) + arctan z + π/2)/2 := by
  let F (u : ℝ) := (u / (1+u^2) + arctan u)/2
  have der (u : ℝ) (_ : u ∈ Iic z) : HasDerivAt F (curve u) u := by
    have h : 1+u^2 ≠ 0 := by positivity
    convert (((hasDerivAt_id' u).div ((hasDerivAt_pow 2 u).const_add 1) h).add (hasDerivAt_arctan u)).div_const 2 using 1
    unfold curve
    field_simp
    ring
  have lim : Tendsto F atBot (𝓝 ((0 + -(π/2))/2)) := by
    have small : Tendsto (fun u : ℝ => u / (1+u^2)) atBot (𝓝 0) := by
      have h := (tendsto_inv_atBot_zero (𝕜 := ℝ)).div
        ((tendsto_inv_atBot_zero (𝕜 := ℝ)).pow 2 |>.add_const 1) (by norm_num)
      simp only [zero_div] at h
      apply h.congr'
      filter_upwards [eventually_lt_atBot (0:ℝ)] with u hu
      have := hu.ne
      field_simp
      ring
    exact (small.add (tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atBot)).div_const _
  rw [integral_Iic_of_hasDerivAt_of_tendsto' der curve_int.integrableOn lim]
  unfold F
  ring

private def radial (b u y : ℝ) : ℝ := b^2 * (y * exp (-(b*(1+u^2))*y))

private theorem radial_int {b : ℝ} (hb : 0 < b) (u : ℝ) :
    IntegrableOn (radial b u) (Ioi 0) := by
  unfold radial IntegrableOn
  apply Integrable.const_mul
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := b*(1+u^2)) (by norm_num) le_rfl (by positivity)
  simp only [Real.rpow_one] at h
  exact h

private theorem radial_mass {b : ℝ} (hb : 0 < b) (u : ℝ) :
    (∫ y in Ioi 0, radial b u y) = curve u := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (q := 1) one_pos (by norm_num)
    (by positivity : 0 < b*(1+u^2))
  have g : Gamma (1+1) = 1 := by rw [Gamma_add_one one_ne_zero, Gamma_one, one_mul]
  rw [div_one, one_div, div_one, inv_one, mul_one, g, mul_one, rpow_neg (by positivity),
    show (1:ℝ)+1 = 2 by norm_num, Real.rpow_two] at h
  simp only [Real.rpow_one] at h
  unfold radial curve
  rw [integral_const_mul, h]
  field_simp
  ring

private theorem radial_cdf {b : ℝ} (hb : 0 < b) (z : ℝ) :
    (∫ y in Ioi 0, ∫ u in Iic z, radial b u y) = (∫ u in Iic z, curve u) := by
  have i : Integrable (Function.uncurry (radial b))
      ((volume.restrict (Iic z)).prod (volume.restrict (Ioi 0))) := by
    apply (integrable_prod_iff (by apply Measurable.aestronglyMeasurable; unfold Function.uncurry radial; fun_prop)).mpr
    refine ⟨Eventually.of_forall (fun u => radial_int hb u), ?_⟩
    apply curve_int.integrableOn.congr
    filter_upwards with u
    change curve u = ∫ y in Ioi 0, ‖radial b u y‖
    rw [← radial_mass hb]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    have hy' : 0 < y := hy
    exact (Real.norm_of_nonneg (by unfold radial; positivity)).symm
  rw [← integral_integral_swap i]
  simp_rw [radial_mass hb]

def bell (a x : ℝ) := exp (-a * x^2)
def half (b y : ℝ) := √y * exp (-b * y)
def slice (b z x y : ℝ) := if x ≤ z*√y then half b y else 0

theorem half_int {b : ℝ} (hb : 0 < b) : IntegrableOn (half b) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1/2) (by norm_num) le_rfl hb
  simp only [Real.rpow_one, ← sqrt_eq_rpow] at h
  exact h

theorem slice_int {b : ℝ} (hb : 0 < b) (x z : ℝ) : IntegrableOn (slice b z x) (Ioi 0) := by
  exact (half_int hb).indicator (measurableSet_le measurable_const (by fun_prop : Measurable fun y : ℝ => z*√y))

def joint (a b z x y : ℝ) := bell a x * slice b z x y

private theorem joint_int {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z : ℝ) :
    Integrable (Function.uncurry (joint a b z)) (volume.prod (volume.restrict (Ioi 0))) := by
  have h := ((integrable_exp_neg_mul_sq ha).mul_prod (half_int hb)).indicator
    (measurableSet_le measurable_fst (by fun_prop : Measurable fun p : ℝ × ℝ => z * √p.2))
  convert h using 1
  funext p
  simp [Function.uncurry, joint, bell, slice, indicator, mul_ite]

private theorem scale {a b y : ℝ} (ha : 0 < a) (hb : 0 < b) (hy : 0 < y) (z : ℝ) :
    (∫ x, joint a b z x y) = (√(b/a)/b^2) * ∫ u in Iic (z/√(b/a)), radial b u y := by
  let q := √(b/a)
  let d := q*√y
  have hq : 0 < q := by unfold q; positivity
  have hd : 0 < d := by unfold d; positivity
  have change (f : ℝ → ℝ) : (∫ x, f x) = ∫ u, d * f (d*u) := by
    rw [integral_const_mul, Measure.integral_comp_mul_left, smul_eq_mul, abs_of_pos (inv_pos.mpr hd),
      ← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul]
  rw [change, ← integral_indicator measurableSet_Iic, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  have eq : d*u ≤ z*√y ↔ u ∈ Iic (z/q) := by
    rw [mem_Iic, le_div_iff₀ hq, show d*u = (u*q)*√y by unfold d; ring]
    exact mul_le_mul_iff_of_pos_right (by positivity)
  have hq' : q^2 = b/a := sq_sqrt (by positivity)
  have pow : d^2 = b/a*y := by rw [show d = q*√y by rfl, mul_pow, hq', sq_sqrt hy.le]
  have exp' : -a * (d*u)^2 + -b*y = -(b*(1+u^2))*y := by
    rw [mul_pow, pow]
    field_simp
    ring
  change d * joint a b z (d*u) y = q / b^2 * (Iic (z/q)).indicator (fun t => radial b t y) u
  simp only [joint, slice, eq, indicator]
  split
  · unfold bell half radial
    rw [show exp (-a*(d*u)^2)*(√y*exp (-b*y)) = √y*exp (-(b*(1+u^2))*y) by
      rw [← exp', Real.exp_add];ring]
    unfold d
    field_simp
    linear_combination q * b^2 * exp (-(b*(1+u^2)*y)) * Real.sq_sqrt hy.le
  · ring

theorem ray {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z : ℝ) :
    (∫ x, bell a x * ∫ y in Ioi 0, slice b z x y) =
      (√(b/a)/b^2) * ∫ u in Iic (z/√(b/a)), curve u := by
  simp_rw [← integral_const_mul (bell a _)]
  change (∫ x, ∫ y in Ioi (0:ℝ), joint a b z x y) = _
  rw [integral_integral_swap (joint_int ha hb z), ← radial_cdf hb, ← integral_const_mul _ (fun y => ∫ u in Iic (z/√(b/a)), radial b u y)]
  exact setIntegral_congr_fun measurableSet_Ioi (fun _ h => scale ha hb h z)

def line (w : ℝ → Option ℝ) := massValue (weightValue (some w) lebesgueValue)

private theorem line_eq {w : ℝ → Option ℝ} {f : ℝ → ℝ}
    (h : ∀ x, w x = some (f x)) (hi : Integrable f) :
    line w = some (∫ x, f x) := by
  change partialIntegral volume (fun x => Value.mul (Value.mul (some 1) (w x)) (some 1)) = _
  simp only [Value.mul_one_left, Value.mul_one_right, h]
  exact partialIntegral_valid volume (fun x => some (f x)) (fun x => ⟨_, rfl⟩) hi

def chi (z x y : ℝ) := (Ioi (0:ℝ)).indicator
  (fun t => (√(2*π))⁻¹ * slice (1/2) z x t) y

theorem outer {v z x : ℝ} {w : Option ℝ} {d : ℝ → Option ℝ}
    (hw : w = some (Gaussian.pdf 0 v x)) (hd : ∀ y, d y = some (chi z x y)) :
    Value.mul w (line d) = some ((√(2*π*v))⁻¹ * (√(2*π))⁻¹ *
      (∫ y in Ioi (0:ℝ), joint (2*v)⁻¹ (1/2) z x y)) := by
  have hi : Integrable (chi z x) := by
    apply IntegrableOn.integrable_indicator _ measurableSet_Ioi
    exact Integrable.const_mul (slice_int (by norm_num : (0:ℝ)<1/2) x z) _
  rw [hw, line_eq hd hi]
  unfold chi joint bell Gaussian.pdf
  rw [integral_indicator measurableSet_Ioi, integral_const_mul, integral_const_mul]
  simp only [Value.mul, sub_zero, Option.some.injEq]
  ring

theorem result {v : ℝ} (hv : 0 < v) (z : ℝ) {w : ℝ → Option ℝ}
    (hw : ∀ x, w x = some ((√(2*π*v))⁻¹ * (√(2*π))⁻¹ *
      (∫ y in Ioi (0:ℝ), joint (2*v)⁻¹ (1/2) z x y))) :
    line w = some (cdf (z/√v)) := by
  have ha : 0 < (2*v)⁻¹ := by positivity
  have hb : (0:ℝ) < 1/2 := by norm_num
  rw [line_eq hw ((joint_int ha hb z).integral_prod_left.const_mul _), integral_const_mul]
  unfold joint
  simp_rw [integral_const_mul (bell _ _)]
  rw [ray ha hb z, integrate_curve, show (1:ℝ)/2/(2*v)⁻¹ = v by field_simp,
    Real.sqrt_mul (show (0:ℝ) ≤ 2*π by positivity)]
  generalize z/√v = u
  unfold cdf
  congr 1
  rw [← mul_inv, show √(2*π)*√v*√(2*π) = (2*π)*√v by
    rw [mul_right_comm, ← sq, Real.sq_sqrt (by positivity)]]
  field_simp
  ring

/-- The half-integer chi-square coefficient. -/
theorem factor (f : Option ℝ → Option ℝ → Option ℝ → Option ℝ)
    (h : ∀ x y z, f (some x) (some y) (some z) = some (x * (y*z))) :
    f (some ((2:ℤ) : ℝ)) (Value.inv (Functions.sqrtR.apply (some π)))
      (Value.inv (Functions.powerR.apply (some ((2:ℤ) : ℝ)) (some (((3/2 : ℚ)) : ℝ))))
      = some (√(2*π))⁻¹ := by
  have p : (2:ℝ) ^ (3/2:ℝ) = 2*√2 := by
    rw [Real.sqrt_eq_rpow, show (3:ℝ)/2 = 1 + 1/2 by norm_num, rpow_add (by norm_num), rpow_one]
  have pos : (0:ℝ) < 2*√2 := by positivity
  norm_num [Value.inv, Value.mul, Function1.apply, Function2.apply, Functions.sqrtR,
    Functions.powerR, pi_pos.le, (sqrt_pos_of_pos pi_pos).ne', p, pos.ne', h]
  ring

theorem leaf {y : ℝ} (hy : 0 < y) :
    Value.mul (some (√(2*π))⁻¹)
      (Value.mul (Functions.sqrtR.apply (some y))
        (Functions.expR.apply (Value.mul (some y) (some (((-1/2 : ℚ)) : ℝ))))) =
      some ((√(2*π))⁻¹ * half (1/2) y) := by
  norm_num [Value.mul, Function1.apply, Functions.sqrtR, Functions.expR, half, hy.le]
  ring_nf
  simp

/-- Moving a constant across a threshold is valid even for a partial
quotient. In particular this does not discharge the nonzero guard. -/
theorem shiftLeft (r : ℝ) {d : Option ℝ} {c : ℝ} (hd : d = some c) (u : Option ℝ) :
    Value.le (Value.add d u) (some r) = Value.le u (some (r-c)) := by
  rw [hd]
  cases u with
  | none => rfl
  | some x => simp [Value.add, Value.le, add_comm c x, le_sub_iff_add_le]

theorem shiftRight (r : ℝ) {d : Option ℝ} {c : ℝ} (hd : d = some c) (u : Option ℝ) :
    Value.le (Value.add u d) (some r) = Value.le u (some (r-c)) := by
  rw [hd]
  cases u with
  | none => rfl
  | some x => simp [Value.add, Value.le, le_sub_iff_add_le]

theorem guard {x y k m r : ℝ} (hk : 0 < k) (hm : 0 < m)
    {p q : Option ℝ} (hp : p = some (x*k)) (hq : q = some (y*m))
    {event : Option Bool}
    (hevent : event = Value.le (Value.mul p (Value.inv (Functions.sqrtR.apply q))) (some r))
    {w : Option ℝ} (hw : 0 < y → w = some ((√(2*π))⁻¹ * half (1/2) y)) :
    Value.mask (Value.and (Value.le (some ((0:ℤ):ℝ)) (some y))
      (Value.and (Value.nonzero (some y)) event)) w = some (chi (r*√m/k) x y) := by
  rw [hevent]
  rcases lt_trichotomy y 0 with h | h | h
  · simp [chi, indicator, Value.le, Value.and, Value.mask, not_le.mpr h, not_lt.mpr h.le]
  · simp [chi, indicator, h, Value.le, Value.nonzero, Value.and, Value.mask]
  have h1 : 0 < y*m := by positivity
  have h2 : 0 < √(y*m) := by positivity
  have eq : x*k * (√(y*m))⁻¹ ≤ r ↔ x ≤ r * √m / k * √y := by
    rw [← div_eq_mul_inv, div_le_iff₀ h2, Real.sqrt_mul h.le, div_mul_eq_mul_div, le_div_iff₀ hk]
    ring_nf
  have arg : Value.mul p (Value.inv (Functions.sqrtR.apply q)) = some (x*k*(√(y*m))⁻¹) := by
    rw [hp, hq]
    simp only [Value.mul, Value.inv, Function1.apply, Functions.sqrtR, Option.some_bind, h1.le,
      if_true, if_neg h2.ne']
  rw [arg, hw h]
  rw [Real.sqrt_mul h.le, mul_inv_rev] at eq
  by_cases he : x ≤ r * √m / k * √y
  · simp [chi, indicator, h, h.le, h.ne', Value.le, Value.and, Value.nonzero, Value.mask, eq.mpr he, he, slice]
  · simp [chi, indicator, h, h.le, h.ne', Value.le, Value.and, Value.nonzero, Value.mask, mt eq.mp he, he, slice]

#qsym_check_axioms result

theorem weight {c : Option ℝ} (hc : c = some (√(2*π))⁻¹)
    {y : ℝ} (hy : 0 < y) :
    Value.mul c
      (Value.mul (Functions.sqrtR.apply (some y))
        (Functions.expR.apply (Value.mul (some y) (some (((-1/2 : ℚ)) : ℝ))))) =
      some ((√(2*π))⁻¹ * half (1/2) y) := hc.symm ▸ leaf hy

#qsym_check_axioms guard
#qsym_check_axioms weight
#qsym_check_axioms factor
#qsym_check_axioms outer

/-- Combine the numerator, denominator and Gaussian scales into one
positive parameter. The proof also justifies rationalizing the arctangent
argument in the reported expression. -/
theorem scaled {v k m s t : ℝ} (r : ℝ) (hv : 0 < v) (hk : 0 < k) (hm : 0 < m)
    (hs : s = k^2*v/m) (ht : t = 1/s) {a : Option ℝ}
    (ha : a = some (cdf (r*√m/k/√v))) :
    a = some ((r * (r^2+s)⁻¹ * √s + arctan (r*t*√s)) * π⁻¹ + 1/2) := by
  have h : 0 < s := by rw [hs]; positivity
  have sq : (√s)^2 = s := Real.sq_sqrt h.le
  have arg : r * √m / k / √v = r / √s := by
    rw [hs, Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hk.le]
    field_simp
  have atn : r*t*√s = r/√s := by
    rw [ht]; field_simp
    rw [mul_assoc, ← pow_two, sq]
  have frac : r/√s / (1 + (r/√s)^2) = r * (r^2+s)⁻¹ * √s := by
    rw [div_pow, sq]
    field_simp
    ring_nf
    rw [sq]
    ring
  rw [ha, arg, cdf, atn, frac, div_eq_mul_inv]

#qsym_check_axioms scaled
end QSym.Distribution.StudentRatio
