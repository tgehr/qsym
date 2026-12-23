import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import QSym.DistributionInterval
import QSym.DistributionMissingPoint
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Moments of products of positive-axis powers. Each factor has to be
defined on the actual support, independently of cancellation or convergence.
In particular an inverse power is allowed at an open end only. The scale
may depend on the other coordinates and need not be defined. -/
noncomputable section
namespace QSym.Distribution.StepSource.Moments
open MeasureTheory Set

def edge (strict : Bool) (x : ℝ) := if strict then 0 < x else 0 ≤ x

/-- Powers are read before multiplication so that removable singularities
in a product cannot conceal a missing factor. -/
structure Power (strict : Bool) (q : ℚ) (f : Option ℝ → Option ℝ) : Prop where
  regular : strict = false → 0 ≤ q
  point : ∀ x, edge strict x → f (some x) = some (x ^ (q : ℝ))

variable {s u : Bool} {p q r a b d : ℚ} {F : Option ℝ → Option ℝ} {f g : ℝ → Option ℝ} {c z : Option ℝ}

private theorem nonneg {x} (h : edge s x) : 0 ≤ x := by
  cases s
  · exact h
  · exact le_of_lt h

theorem axis (s : Bool) : Power s 1 (fun x => x) :=
  ⟨by simp, fun x _ => by simp⟩

theorem natural (s : Bool) (n : ℕ) : Power s (n : ℚ)
    (fun x => x.map (fun y => y ^ n)) :=
  ⟨by simp, fun x _ => by simp⟩

theorem root (s : Bool) : Power s (1/2)
    (fun x => Functions.sqrtR.apply x) := by
  refine ⟨by norm_num, fun x hx => ?_⟩
  simp [Function1.apply, Functions.sqrtR, nonneg hx, Real.sqrt_eq_rpow]

theorem real (s : Bool) (q : ℚ) {v : Option ℝ}
    (valid : decide (s = true ∨ 0 ≤ q) = true)
    (h : v = some (Numeric.denote (s := .real) q)) :
    Power s q (fun x => Functions.powerR.apply x v) := by
  have hq := of_decide_eq_true valid
  have reg : s = false → 0 ≤ q := by cases s <;> simp_all
  refine ⟨reg, fun x hx => ?_⟩
  rw [h]
  simp only [Function2.apply, Functions.powerR, Numeric.denote, Option.some_bind]
  apply if_pos
  rcases (nonneg hx).eq_or_lt with h0 | hp
  · refine Or.inr (Or.inl ⟨h0.symm, ?_⟩)
    have hs : s = false := by cases s <;> simp_all [edge]
    exact_mod_cast reg hs
  · exact Or.inl hp

theorem inverse (h : Power true q F) : Power true (-q) (fun x => Value.inv (F x)) := by
  refine ⟨by simp, fun x hx => ?_⟩
  rw [h.point x hx]
  have hp : 0 < x := hx
  simp [Value.inv, Real.rpow_neg hp.le, (Real.rpow_pos_of_pos hp (q : ℝ)).ne']

/-- When u is true the upper endpoint is 1 and open. Otherwise this is a
ray. The exponential is constant for b = 0. -/
structure Row (s u : Bool) (p q r b : ℚ) (c : Option ℝ) (f : ℝ → Option ℝ) : Prop where
  regular : s = false → 0 ≤ q
  upper : u = false → r = 0
  point : ∀ x, edge s x → (u = true → x < 1) →
    f x = Value.mul c (some (x ^ (q : ℝ) * (1-x) ^ (r : ℝ) * Real.exp ((b : ℝ) * x ^ (p : ℝ))))

private theorem unit_eq (h : z = some (Numeric.denote (s := .real) (1:ℚ))) :
    z = some 1 := by simp [h, Numeric.denote]

theorem left (u : Bool) (p : ℚ) (h : Power s q F)
    (hz : z = some (Numeric.denote (s := .real) (1:ℚ))) :
    Row s u p q 0 0 z (fun x => F (some x)) := by
  refine ⟨h.regular, by simp, fun x hx _ => ?_⟩
  simp [h.point x hx, unit_eq hz, Value.mul]

theorem right (s : Bool) (p : ℚ) (h : Power true q F) {v poly}
    (src : PolynomialOn (fun _ => True) v poly)
    (coeff : polyZero (polyAdd poly (polyScale (-1) [1, 2*(-1/2), 0])) = true)
    (hz : z = some (Numeric.denote (s := .real) (1:ℚ))) :
    Row s true p 0 q 0 z (fun x => F (v x)) := by
  refine ⟨by simp, by simp, fun x _ hx => ?_⟩
  have he : v x = some (1-x) := by
    rw [quadratic_source 1 (-1/2) 0 src coeff]
    push_cast
    congr 1
    ring
  simp [he, unit_eq hz, h.point (1-x) (show edge true (1-x) from sub_pos.mpr (hx rfl)), Value.mul]

theorem constant (s u : Bool) (p : ℚ) (v : Option ℝ) :
    Row s u p 0 0 0 v (fun _ => v) := by
  refine ⟨by simp, by simp, fun x _ _ => ?_⟩
  cases v <;> simp [Value.mul]

theorem decay (h : Power s p F) (b : ℚ) (swap : Bool) {v : Option ℝ}
    (hv : v = some (Numeric.denote (s := .real) b))
    (hz : z = some (Numeric.denote (s := .real) (1:ℚ))) :
    Row s false p 0 0 b z (fun x =>
      Functions.expR.apply (if swap then Value.mul (F (some x)) v else Value.mul v (F (some x)))) := by
  refine ⟨by simp, by simp, fun x hx _ => ?_⟩
  cases swap <;> simp [h.point x hx, hv, unit_eq hz, Function1.apply, Functions.expR,
    Numeric.denote, Value.mul, mul_comm]

theorem product {t : ℚ} (h : Row s u p q r b c f) (k : Row s u p a d t z g) :
    Row s u p (q+a) (r+d) (b+t) (Value.mul c z) (fun x => Value.mul (f x) (g x)) := by
  refine ⟨fun hs => add_nonneg (h.regular hs) (k.regular hs),
    fun e => by rw [h.upper e, k.upper e, add_zero], fun x hx hu => ?_⟩
  have hxq : x ^ ((q:ℝ)+a) = x ^ (q:ℝ) * x ^ (a:ℝ) := by
    cases s
    · exact Real.rpow_add_of_nonneg hx (by exact_mod_cast h.regular rfl)
        (by exact_mod_cast k.regular rfl)
    · exact Real.rpow_add hx _ _
  rw [h.point x hx hu, k.point x hx hu]
  have hr : (1-x) ^ ((r:ℝ)+d) = (1-x) ^ (r:ℝ) * (1-x) ^ (d:ℝ) := by
    cases u
    · simp [h.upper rfl, k.upper rfl]
    · exact Real.rpow_add (sub_pos.mpr (hu rfl)) _ _
  cases c <;> cases z <;>
    simp [Value.mul, hxq, hr, add_mul, Real.exp_add]
  ring

/-- A separate certificate for evaluating Γ. For arbitrary positive shape
one can leave Γ explicit. Integer shifts and the half-integer value need
no special logic in the integral proof. -/
def Gamma (a : ℚ) (v : Option ℝ) := v = some (Real.Gamma (a : ℝ))

theorem half : Gamma (1/2) (Functions.sqrtR.apply (some Functions.pi)) := by
  simpa [Gamma, Functions.pi, Function1.apply, Functions.sqrtR, Real.pi_pos.le] using
    Real.Gamma_one_half_eq.symm

theorem one {v : Option ℝ} (h : v = some (Numeric.denote (s := .real) (1:ℚ))) : Gamma 1 v := by
  simp [Gamma, h, Numeric.denote]

theorem explicit (a : ℚ) (ha : decide (0 < a) = true) {v : Option ℝ}
    (h : v = some (Numeric.denote (s := .real) a)) : Gamma a (Functions.gammaR.apply v) := by
  have hp : 0 < (a : ℝ) := by exact_mod_cast of_decide_eq_true ha
  have hdom : ∀ n : ℕ, (a:ℝ) ≠ -n := fun n => ne_of_gt (lt_of_le_of_lt (by simp) hp)
  simp [Gamma, h, Numeric.denote, Function1.apply, Functions.gammaR, hdom]

theorem shift (h : Gamma a c) {v : Option ℝ} {a' : ℚ}
    (hv : v = some (Numeric.denote (s := .real) a'))
    (valid : decide (0 < a ∧ a' = a) = true) : Gamma (a+1) (Value.mul v c) := by
  obtain ⟨ha,he⟩ := of_decide_eq_true valid
  subst a'
  have hp : 0 < (a : ℝ) := by exact_mod_cast ha
  unfold Gamma at *
  simp [h, hv, Numeric.denote, Value.mul, Real.Gamma_add_one hp.ne']

private theorem integrable {t : Set ℝ} {f : ℝ → ℝ} {v : ℝ}
    (h : ∫ x in t, f x = v) (hp : 0 < v) : IntegrableOn f t := by
  by_contra hn
  exact hp.ne' (h.symm.trans (integral_undef hn))

theorem ray (s : Bool) (p q b : ℚ) {p' q' r' b' a' l' e' f' : ℚ}
    (h : Row s false p' q' r' b' c f)
    (valid : decide (0 < p ∧ -1 < q ∧ b < 0) = true)
    (hg : Gamma a' z) {lo rate exponent factor : Option ℝ}
    (hl : lo = some (Numeric.denote (s := .real) (0:ℚ)))
    (hr : rate = some (Numeric.denote (s := .real) l'))
    (he : exponent = some (Numeric.denote (s := .real) e'))
    (hf : factor = some (Numeric.denote (s := .real) f'))
    (coeff : decide (p' = p ∧ q' = q ∧ r' = 0 ∧ b' = b ∧ a' = (q+1)/p ∧
      l' = -b ∧ e' = -(q+1)/p ∧ f' = 1/p) = true) :
    massValue (weightValue (some (fun x => Value.mask (compare s lo (some x)) (f x))) lebesgueValue) =
      Value.mul c (Value.mul (Value.mul (Functions.powerR.apply rate exponent) factor) z) := by
  obtain ⟨hp,hq,hb⟩ := of_decide_eq_true valid
  obtain ⟨hp',hq',hr',hb',ha',hl',he',hf'⟩ := of_decide_eq_true coeff
  subst p' q' r' b' a' l' e' f'
  have hpr : 0 < (p:ℝ) := by exact_mod_cast hp
  have hqr : -1 < (q:ℝ) := by exact_mod_cast hq
  have hbr : 0 < -(b:ℝ) := neg_pos.mpr (by exact_mod_cast hb)
  have ht : 0 < ((q:ℝ)+1)/p := div_pos (by linarith) hpr
  rw [hl, hr, he, hf, weighted_lebesgue_mass_bridge, Model.densityMassValue_eq]
  rw [Option.some_bind]
  unfold Gamma at hg
  rw [hg]
  simp only [Numeric.denote, Rat.cast_zero, Rat.cast_add, Rat.cast_one, Rat.cast_div, Rat.cast_neg]
  cases c with
  | none =>
    apply if_neg
    rintro ⟨hd,_⟩
    specialize hd 1
    dsimp only at hd
    rw [h.point 1 (by cases s <;> simp [edge]) (by simp)] at hd
    cases s <;> simp [Value.Defined, compare, Value.lt, Value.le, Value.mask, Value.mul] at hd
  | some v =>
    let k := fun x : ℝ => x ^ (q:ℝ) * Real.exp (-(-(b:ℝ)) * x ^ (p:ℝ))
    have eq := integral_rpow_mul_exp_neg_mul_rpow hpr hqr hbr
    have hi : IntegrableOn k (Ioi 0) := integrable eq <|
      mul_pos (mul_pos (Real.rpow_pos_of_pos hbr _) (one_div_pos.mpr hpr)) (Real.Gamma_pos_of_pos ht)
    have src : ∀ x, edge s x → f x = some (v * k x) := by
      intro x hx
      simp [h.point x hx (by simp), k, Value.mul]
    rw [(above_observation_value s 0 src).1 (hi.const_mul v), integral_const_mul]
    unfold k
    rw [eq]
    simp [Value.mul, Function2.apply, Functions.powerR, hbr]

private theorem betaIntegral (q r : ℝ) (hq : -1 < q) (hr : -1 < r) :
    ∫ x in Ioo (0:ℝ) 1, x^q * (1-x)^r =
      Real.Gamma (q+1) * Real.Gamma (r+1) * (Real.Gamma (q+1+(r+1)))⁻¹ := by
  have hq' : 0 < q+1 := by linarith
  have hr' : 0 < r+1 := by linarith
  have eq := Complex.Gamma_mul_Gamma_eq_betaIntegral
    (s := ↑(q+1)) (t := ↑(r+1)) hq' hr'
  rw [← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    Complex.Gamma_ofReal, Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo] at eq
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_inv, eq,
    mul_comm ((Real.Gamma (q+1+(r+1)) : ℝ) : ℂ), mul_assoc, mul_inv_cancel₀, mul_one,
    ← integral_complex_ofReal]
  · refine setIntegral_congr_fun measurableSet_Ioo (fun x hx => ?_)
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hx.1.le, Complex.ofReal_cpow (sub_nonneg.mpr hx.2.le)]
    simp
  · exact_mod_cast (Real.Gamma_pos_of_pos (add_pos hq' hr')).ne'

def interval (swap nested : Bool) (l r : Option ℝ) (v : ℝ → Option ℝ) (x : ℝ) :=
  let mask := fun a b => if nested then Value.mask a (Value.mask b (v x))
    else Value.mask (Value.and a b) (v x)
  let lo := Value.lt l (some x)
  let hi := Value.lt (some x) r
  if swap then mask hi lo else mask lo hi

theorem unit (swap nested : Bool) (q r : ℚ) {p' q' r' b' a' d' e' : ℚ}
    (h : Row true true p' q' r' b' c f)
    (valid : decide (-1 < q ∧ -1 < r) = true) {x y : Option ℝ}
    (hx : Gamma a' x) (hy : Gamma d' y) (hz : Gamma e' z) {l t : Option ℝ}
    (hl : l = some (Numeric.denote (s := .real) (0:ℚ)))
    (ht : t = some (Numeric.denote (s := .real) (1:ℚ)))
    (coeff : decide (p' = 1 ∧ q' = q ∧ r' = r ∧ b' = 0 ∧ a' = q+1 ∧
      d' = r+1 ∧ e' = q+1+(r+1)) = true) :
    massValue (weightValue (some (interval swap nested l t f)) lebesgueValue) =
      Value.mul c (Value.mul (Value.mul x y) (Value.inv z)) := by
  obtain ⟨hq,hr⟩ := of_decide_eq_true valid
  obtain ⟨hp',hq',hr',hb',ha',hd',he'⟩ := of_decide_eq_true coeff
  subst p' q' r' b' a' d' e'
  have hqr : -1 < (q : ℝ) := by exact_mod_cast hq
  have hrr : -1 < (r : ℝ) := by exact_mod_cast hr
  have hpr : 0 < (q:ℝ)+1 := by linarith
  have htr : 0 < (r:ℝ)+1 := by linarith
  have hgp := Real.Gamma_pos_of_pos (add_pos hpr htr)
  have hm : Masked (interval swap nested (some 0) (some 1) f)
      (intervalGuard swap true true (some 0) (some 1)) f := by
    refine ⟨fun v => ?_⟩
    have eq (a b : Option Bool) (w : Option ℝ) :
        (if nested then Value.mask a (Value.mask b w) else Value.mask (Value.and a b) w) =
        Value.mask (Value.and a b) w := by
      cases nested <;> rcases a with _ | _ | _ <;> rfl
    cases swap <;> exact eq _ _ _
  rw [hl, ht, weighted_lebesgue_mass_bridge, Model.densityMassValue_eq, Option.some_bind]
  unfold Gamma at hx hy hz
  rw [hx, hy, hz]
  simp only [Numeric.denote, Rat.cast_zero, Rat.cast_add, Rat.cast_one]
  cases c with
  | none =>
    apply interval_observation_missing swap true true 0 1 hm (x := 1/2) (by norm_num)
    rw [h.point (1/2) (by norm_num [edge]) (by norm_num)]
    rfl
  | some v =>
    have eq := betaIntegral q r hqr hrr
    have hi := integrable eq (mul_pos (mul_pos (Real.Gamma_pos_of_pos hpr)
      (Real.Gamma_pos_of_pos htr)) (inv_pos.mpr hgp))
    have src : ∀ t : ℝ, 0 < t ∧ t < 1 →
        f t = some (v * (t ^ (q:ℝ) * (1-t) ^ (r:ℝ))) := by
      rintro t ⟨h1,h2⟩
      simp [h.point t h1 (fun _ => h2), Value.mul]
    rw [(interval_observation_value swap true true 0 1 hm src).1 (hi.const_mul v),
      integral_const_mul, eq]
    simp [Value.mul, Value.inv, hgp.ne']

end QSym.Distribution.StepSource.Moments
