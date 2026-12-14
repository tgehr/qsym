import QSym.Readable
import QSym.BindingEval
import QSym.Region
import QSym.Collected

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

theorem applyLaw (p f : ℝ → ℝ) (k : ℝ → Option (D ℝ)) :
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
theorem sum_eq_of_convolution {p q r : ℝ → ℝ} (hp : Integrable p) (hq : Integrable q)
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
  have hr : Integrable r :=
    hg.integral_prod_right.congr (Filter.Eventually.of_forall conv)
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

/-- Variant retaining the explicit integrability premise for existing callers. -/
theorem sum_eq {p q r : ℝ → ℝ} (hp : Integrable p) (hq : Integrable q) (_hr : Integrable r)
    (mp : Measurable p) (mq : Measurable q)
    (conv : ∀ z, (∫ x, p x * q (z - x)) = r z) :
    BoundedEq (sumLaw p q) (law r) :=
  sum_eq_of_convolution hp hq mp mq conv

/-- Independent normalized laws stay normalized under addition. -/
theorem sum_mass_one {p q : ℝ → ℝ}
    (hp : massValue (law p) = some 1) (hq : massValue (law q) = some 1) :
    massValue (sumLaw p q) = some 1 := by
  let inner (x : ℝ) := GraphFibre.realBindValue (law q) (some fun y => some (.dirac (x + y)))
  have row (x : ℝ) : massValue (inner x) = some 1 := by
    unfold inner massValue
    rw [GraphFibre.realBind_total]
    exact hq
  unfold sumLaw massValue
  rw [GraphFibre.realBind_total]
  change partialIntegral volume (fun x => Value.mul (some (p x)) (massValue (inner x))) = _
  simp_rw [row]
  exact hp

/-- Integrate the unbounded score in the original sampling order. Only the
two shifted first moments and the mass of each draw are needed. -/
theorem sum_mean {p q : ℝ → ℝ} {m n : ℝ}
    (hp : massValue (law p) = some 1) (hq : massValue (law q) = some 1)
    (mp : ∀ t, partialIntegral volume (fun x => some (p x * (x+t))) = some (m+t))
    (mq : ∀ t, partialIntegral volume (fun y => some (q y * (y+t))) = some (n+t)) :
    ConditionalMean (sumLaw p q) (fun x => x) (m+n) := by
  refine ⟨1, one_pos, sum_mass_one hp hq, ?_⟩
  let inner (x : ℝ) := GraphFibre.realBindValue (law q) (some fun y => some (.dirac (x + y)))
  have row (x : ℝ) : ((inner x).bind fun d => integrate d (fun y => some (id y))) = some (x+n) := by
    unfold inner
    rw [GraphFibre.realBind_total]
    change partialIntegral volume (fun y => some (q y * (x+y))) = _
    simpa only [add_comm x] using mq x
  unfold sumLaw
  rw [one_mul, GraphFibre.realBind_total]
  change partialIntegral volume (fun x => Value.mul (some (p x))
    ((inner x).bind fun d => integrate d (fun y => some (id y)))) = _
  simp_rw [row]
  exact mp n

open scoped QSym.Readable
theorem eval_mul {Γ} (ξ : Env) (ρ : Binding.Env Γ)
    (x y : Binding.Expr Γ (.scalar .real)) :
    (x * y).eval ξ ρ = Value.mul (x.eval ξ ρ) (y.eval ξ ρ) := rfl
theorem eval_add {Γ} (ξ : Env) (ρ : Binding.Env Γ)
    (x y : Binding.Expr Γ (.scalar .real)) :
    (x + y).eval ξ ρ = Value.add (x.eval ξ ρ) (y.eval ξ ρ) := rfl

end Convolution
end
end QSym.Distribution
