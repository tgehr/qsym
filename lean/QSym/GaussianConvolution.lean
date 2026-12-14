import QSym.Readable
import QSym.BindingEval
import QSym.Region
import QSym.Collected
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
A terminal observation of independent samples. Fubini is justified for
bounded measurable observables, including indicators of measurable events.
No claim is made about replacing the input of a partial operation or about
interchanging iterated integrals that are only conditionally convergent.
-/
namespace QSym.Distribution
open MeasureTheory
noncomputable section

/-- Equality of all bounded measurable terminal probes. The quantification over
constant functions includes the total mass, and indicators give event probabilities. -/
def BoundedEq (d e : Option (D ℝ)) : Prop :=
  ∀ f : ℝ → ℝ, Measurable f → (∃ C, ∀ x, ‖f x‖ ≤ C) →
    (d.bind fun a => integrate a (fun x => some (f x))) =
      (e.bind fun a => integrate a (fun x => some (f x)))

theorem BoundedEq.mass {d e : Option (D ℝ)} (h : BoundedEq d e) :
    massValue d = massValue e :=
  h (fun _ => 1) measurable_const ⟨‖(1 : ℝ)‖, fun _ => le_rfl⟩

theorem BoundedEq.event {d e : Option (D ℝ)} (h : BoundedEq d e)
    {s : Set ℝ} (hs : MeasurableSet s) :
    (d.bind fun a => integrate a (fun x => some (s.indicator (fun _ => (1:ℝ)) x))) =
      (e.bind fun a => integrate a (fun x => some (s.indicator (fun _ => (1:ℝ)) x))) := by
  apply h _ (measurable_const.indicator hs)
  refine ⟨1, fun x => ?_⟩
  by_cases hx : x ∈ s <;> simp [hx]

namespace Convolution

def law (p : ℝ → ℝ) : Option (D ℝ) := some (.density (fun x => some (p x)) some)

theorem weight_law {p : ℝ → ℝ} {f : ℝ → Option ℝ} (hf : ∀ x, f x = some (p x)) :
    weightValue (some f) lebesgueValue = law p := by
  simp [weightValue, weight, lebesgueValue, densityValue, Value.mul_one_left, hf, law]

def sumLaw (p q : ℝ → ℝ) : Option (D ℝ) :=
  GraphFibre.realBindValue (law p) (some fun x =>
    GraphFibre.realBindValue (law q) (some fun y => some (.dirac (x + y))))

theorem partial_of_integrable {u : ℝ → ℝ} (hu : Integrable u) :
    partialIntegral volume (fun x => some (u x)) = some (∫ x, u x) :=
  partialIntegral_valid volume _ (fun _ => ⟨_, rfl⟩) hu

private theorem applyLaw (p f : ℝ → ℝ) (k : ℝ → Option (D ℝ)) :
    ((GraphFibre.realBindValue (law p) (some k)).bind
        fun d => integrate d (fun y => some (f y))) =
    partialIntegral volume (fun x => Value.mul (some (p x))
        ((k x).bind fun d => integrate d (fun y => some (f y)))) := by
  rw [GraphFibre.realBind_total]
  change partialIntegral volume (fun x =>
    integrate ((scaleValue (some (p x)) (k x)).getD .invalid) (fun y => some (f y))) = _
  apply congrArg (partialIntegral volume)
  funext x
  cases k x <;> rfl

private theorem test_integrable {p f : ℝ → ℝ} (hp : Integrable p) (hf : Measurable f)
    (hb : ∃ C, ∀ x, ‖f x‖ ≤ C) : Integrable (fun x => p x * f x) := by
  exact (hp.bdd_mul hf.aestronglyMeasurable hb).congr
    (Filter.Eventually.of_forall fun x => mul_comm (f x) (p x))

/-- The density of the sum of two independent integrable densities at a
terminal observation. The convolution integral must exist at each point. -/
theorem sum_eq {p q r : ℝ → ℝ} (hp : Integrable p) (hq : Integrable q) (hr : Integrable r)
    (mp : Measurable p) (mq : Measurable q)
    (conv : ∀ z, (∫ x, p x * q (z - x)) = r z) :
    BoundedEq (sumLaw p q) (law r) := by
  intro f hf hb
  let g (x z : ℝ) := p x * q (z - x)
  have mg : Measurable (Function.uncurry g) :=
    (mp.comp measurable_fst).mul (mq.comp (measurable_snd.sub measurable_fst))
  have hg : Integrable (Function.uncurry g) (volume.prod volume) := by
    refine (integrable_prod_iff mg.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · exact Filter.Eventually.of_forall fun x => (hq.comp_sub_right x).const_mul (p x)
    · refine (hp.norm.mul_const (∫ z, ‖q z‖)).congr (Filter.Eventually.of_forall fun x => ?_)
      simp only [Function.uncurry, g, norm_mul, integral_const_mul]
      rw [integral_sub_right_eq_self (fun z => ‖q z‖) x]
  let h (x z : ℝ) := g x z * f z
  have hi : Integrable (Function.uncurry h) (volume.prod volume) := by
    obtain ⟨C, hC⟩ := hb
    exact (hg.bdd_mul (hf.comp measurable_snd).aestronglyMeasurable
      ⟨C, fun v => hC v.2⟩).congr (Filter.Eventually.of_forall fun v => mul_comm _ _)
  have changeVar (x : ℝ) :
      p x * (∫ y, q y * f (x + y)) = ∫ z, h x z := by
    rw [← integral_add_left_eq_self (h x) x, ← integral_const_mul]
    simp only [h, g, add_sub_cancel_left, mul_assoc]
  unfold sumLaw
  rw [applyLaw]
  have inner (x : ℝ) : ((GraphFibre.realBindValue (law q)
      (some fun y => some (.dirac (x + y)))).bind fun d => integrate d (fun z => some (f z))) =
      some (∫ y, q y * f (x + y)) := by
    rw [applyLaw]
    exact partial_of_integrable (test_integrable hq (hf.comp (measurable_const.add measurable_id))
      (by obtain ⟨C,hC⟩ := hb; exact ⟨C, fun y => hC (x+y)⟩))
  simp_rw [inner]
  change partialIntegral volume (fun x => some (p x * ∫ y, q y * f (x + y))) =
    partialIntegral volume (fun z => some (r z * f z))
  simp_rw [changeVar]
  rw [partial_of_integrable (u := fun x => ∫ z, h x z) hi.integral_prod_left, partial_of_integrable (test_integrable hr hf hb)]
  rw [integral_integral_swap (f := h) hi]
  simp only [h, g, integral_mul_const, conv]

end Convolution

namespace Gaussian

def pdf (m v x : ℝ) : ℝ := (√(2 * Real.pi * v))⁻¹ * Real.exp (-(2*v)⁻¹ * (x-m)^2)

theorem integrable (m : ℝ) {v : ℝ} (hv : 0 < v) : Integrable (pdf m v) :=
  ((integrable_exp_neg_mul_sq (show 0 < (2*v)⁻¹ by positivity)).comp_sub_right m).const_mul _

theorem integral (m : ℝ) {v : ℝ} (hv : 0 < v) : (∫ x, pdf m v x) = 1 := by
  unfold pdf
  rw [integral_const_mul, integral_sub_right_eq_self (fun x : ℝ => Real.exp (-(2*v)⁻¹ * x^2)) m,
      integral_gaussian, div_inv_eq_mul]
  rw [show Real.pi * (2*v) = 2 * Real.pi * v by ring]
  exact inv_mul_cancel₀ (by positivity)

theorem convolution (m n : ℝ) {v w : ℝ} (hv : 0 < v) (hw : 0 < w) (z : ℝ) :
    (∫ x, pdf m v x * pdf n w (z-x)) = pdf (m+n) (v+w) z := by
  let c := (w*m + v*(z-n)) / (v+w)
  let u := v*w / (v+w)
  have hu : 0 < u := by dsimp [u]; positivity
  have square (x : ℝ) : pdf m v x * pdf n w (z-x) = pdf (m+n) (v+w) z * pdf c u x := by
    unfold pdf
    rw [mul_mul_mul_comm, mul_mul_mul_comm (√(2 * Real.pi * (v+w)))⁻¹,
        ← Real.exp_add, ← Real.exp_add]
    congr 1
    · rw [← mul_inv, ← mul_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
      congr 2
      dsimp [u]
      field_simp
      ring
    · congr 1
      dsimp [c, u]
      field_simp
      ring
  simp_rw [square]
  rw [integral_const_mul, integral c hu, mul_one]

theorem sum (m n : ℝ) {v w : ℝ} (hv : 0 < v) (hw : 0 < w) :
    BoundedEq (Convolution.sumLaw (pdf m v) (pdf n w)) (Convolution.law (pdf (m+n) (v+w))) :=
  Convolution.sum_eq (integrable m hv) (integrable n hw) (integrable _ (add_pos hv hw))
    (by unfold pdf; fun_prop) (by unfold pdf; fun_prop) (convolution m n hv hw)

/-- A rule for certificates whose simplified kernels are qsym weights. Only scalar
identities remain to be proved by the certificate after applying this rule. -/
theorem sum_weights (m n : ℝ) {v w : ℝ} (hv : 0 < v) (hw : 0 < w)
    {p q : ℝ → Option ℝ}
    (hp : ∀ x, p x = some (pdf m v x)) (hq : ∀ y, q y = some (pdf n w y)) :
    BoundedEq (GraphFibre.realBindValue (weightValue (some p) lebesgueValue) (some fun x =>
      GraphFibre.realBindValue (weightValue (some q) lebesgueValue)
        (some fun y => some (.dirac (x + y)))))
      (Convolution.law (pdf (m+n) (v+w))) := by
  rw [Convolution.weight_law hp, Convolution.weight_law hq]
  exact sum m n hv hw

theorem mass_one (m : ℝ) {v : ℝ} (hv : 0 < v) :
    massValue (Convolution.law (pdf m v)) = some 1 := by
  change partialIntegral volume (fun x => some (pdf m v x * 1)) = some 1
  simp only [mul_one]
  rw [Convolution.partial_of_integrable (integrable m hv), integral m hv]

/-- An unbounded score needs a separate proof of integrability. Split off
the odd centered first moment before integrating the remaining constant. -/
theorem shift_mean (m : ℝ) {v : ℝ} (hv : 0 < v) (t : ℝ) :
    partialIntegral volume (fun x => some (pdf m v x * (x+t))) = some (m+t) := by
  let centered (u : ℝ) := (√(2 * Real.pi * v))⁻¹ * (u * Real.exp (-(2*v)⁻¹ * u^2))
  have hi : Integrable centered :=
    (integrable_mul_exp_neg_mul_sq (show 0 < (2*v)⁻¹ by positivity)).const_mul _
  have hz : (∫ u, centered u) = 0 := by
    apply eq_zero_of_neg_eq
    simpa only [centered, neg_sq, neg_mul, mul_neg, integral_neg] using
      integral_neg_eq_self centered volume
  have split (x : ℝ) : pdf m v x * (x+t) = centered (x-m) + pdf m v x * (m+t) := by
    unfold pdf
    dsimp [centered]
    ring
  have h1 := hi.comp_sub_right m
  have h2 := (integrable m hv).mul_const (m+t)
  simp_rw [split]
  rw [Convolution.partial_of_integrable (u := fun x => centered (x-m) + pdf m v x * (m+t)) (h1.add h2),
      integral_add h1 h2,
      integral_sub_right_eq_self centered m, hz, integral_mul_const, integral m hv]
  simp

/-- Integrate the two draws in their original order, without using Fubini
on a signed unbounded test. -/
theorem sum_mean (m n : ℝ) {v w : ℝ} (hv : 0 < v) (hw : 0 < w) :
    ConditionalMean (Convolution.sumLaw (pdf m v) (pdf n w)) (fun x => x) (m+n) := by
  refine ⟨1, one_pos, (sum m n hv hw).mass.trans (mass_one _ (add_pos hv hw)), ?_⟩
  unfold Convolution.sumLaw
  rw [one_mul, Convolution.applyLaw _ (fun y => y)]
  have inner (x : ℝ) : ((GraphFibre.realBindValue (Convolution.law (pdf n w))
      (some fun y => some (.dirac (x + y)))).bind fun d => integrate d some) = some (x+n) := by
    rw [Convolution.applyLaw _ (fun y => y)]
    change partialIntegral volume (fun y => some (pdf n w y * (x+y))) = some (x+n)
    simpa only [add_comm x] using shift_mean n hw x
  simp_rw [inner]
  exact shift_mean m hv n

/-- The checked report allows either order of addition and any provably total
guard in the final continuation. No data-dependent weight is discarded. -/
theorem report (m v n w : ℝ) {m' v' : ℝ} (hv : 0 < v) (hw : 0 < w)
    {p q : ℝ → Option ℝ} {k : ℝ → ℝ → Option (D ℝ)}
    (hm : m' = m + n) (hs : v' = v + w)
    (hp : ∀ x, p x = some (pdf m v x)) (hq : ∀ y, q y = some (pdf n w y))
    (hk : ∀ x y, k x y = some (.dirac (x + y))) :
    BoundedEq (GraphFibre.realBindValue (weightValue (some p) lebesgueValue) (some fun x =>
      GraphFibre.realBindValue (weightValue (some q) lebesgueValue) (some (k x))))
      (Convolution.law (pdf m' v')) := by
  rw [hm, hs, show k = (fun x y => some (.dirac (x + y))) from
    funext (fun x => funext (hk x))]
  exact sum_weights m n hv hw hp hq

theorem report_mean (m v n w : ℝ) {m' : ℝ} (hv : 0 < v) (hw : 0 < w)
    {p q : ℝ → Option ℝ} {k : ℝ → ℝ → Option (D ℝ)}
    (hm : m' = m + n)
    (hp : ∀ x, p x = some (pdf m v x)) (hq : ∀ y, q y = some (pdf n w y))
    (hk : ∀ x y, k x y = some (.dirac (x + y))) :
    ConditionalMean (GraphFibre.realBindValue (weightValue (some p) lebesgueValue) (some fun x =>
      GraphFibre.realBindValue (weightValue (some q) lebesgueValue) (some (k x))))
      (fun x => x) m' := by
  rw [hm, Convolution.weight_law hp, Convolution.weight_law hq,
      show k = (fun x y => some (.dirac (x + y))) from funext (fun x => funext (hk x))]
  exact sum_mean m n hv hw

open scoped QSym.Readable
theorem eval_mul {Γ} (ξ : Env) (ρ : Binding.Env Γ)
    (x y : Binding.Expr Γ (.scalar .real)) :
    (x * y).eval ξ ρ = Value.mul (x.eval ξ ρ) (y.eval ξ ρ) := rfl
theorem eval_add {Γ} (ξ : Env) (ρ : Binding.Env Γ)
    (x y : Binding.Expr Γ (.scalar .real)) :
    (x + y).eval ξ ρ = Value.add (x.eval ξ ρ) (y.eval ξ ρ) := rfl

macro "qsym_gauss_weight" : tactic => `(tactic| (
  norm_num [pdf, Functions.sqrtR, Functions.expR, Functions.pi, Function1.apply,
    Value.inv, Value.mul, Real.pi_pos.le, Real.pi_pos.ne'] <;>
    first
    | ring1
    | apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
      simp (disch := positivity) only [mul_pow, inv_pow, div_pow, Real.sq_sqrt]
      ring
))

/-- Supply the two means and variances, in binder order. The kernel checks
the actual weights, their domains and the reported parameters. -/
macro "qsym_gauss " m:term:max v:term:max n:term:max w:term:max : tactic => `(tactic| (
  simp only [Binding.Expr.evalDirect_eq, eval_mul, eval_add, Binding.Expr.eval, Binding.Env.cons,
    Binding.definedValue, Binding.guardValue, diracValue, Value.add, Option.map_some, Option.isSome,
    Expr.eval_productR, Expr.eval_sumR, Region.fold, Positive.repeat, Expr.eval]
  first
  | apply report $m $v $n $w (by norm_num) (by norm_num)
    · norm_num
  | apply report_mean $m $v $n $w (by norm_num) (by norm_num)
  · norm_num
  · intro x
    qsym_gauss_weight
  · intro x
    qsym_gauss_weight
  · intro x y
    first | rfl | simp [add_comm]
))

end Gaussian
end
end QSym.Distribution
