import QSym.GaussianAffine
import QSym.GaussianOrder

/-! A centered Gaussian linear form folded at zero. This is also the
square root of a positive rank-one quadratic form. The identity test
is unbounded, so its convolution needs a separate integrability check. -/
noncomputable section
namespace QSym.Distribution.Gaussian.Fold
open MeasureTheory Set Convolution Affine

def density (v x : ℝ) := if 0 ≤ x then 2 * pdf 0 v x else 0

private theorem even (v x : ℝ) : pdf 0 v (-x) = pdf 0 v x := by
  simp [pdf]

private theorem both {h : ℝ → ℝ} (hi : Integrable h) :
    (∫ y, h y + h (-y)) = 2 * ∫ y, h y := by
  rw [integral_add hi hi.comp_neg, integral_neg_eq_self, two_mul]

private theorem folded {v : ℝ} (hv : 0 < v) (f : ℝ → ℝ) (hf : Measurable f)
    (hb : ∃ C, ∀ x, ‖f x‖ ≤ C) :
    expect 0 v (fun x => some (f |x|)) =
      ((law (density v)).bind fun a => integrate a (fun x => some (f x))) := by
  let g (x : ℝ) := pdf 0 v x * f |x|
  let h (x : ℝ) := density v x * f x
  have ig : Integrable g := by
    obtain ⟨C,hC⟩ := hb
    exact ((integrable 0 hv).bdd_mul (hf.comp (show Measurable (fun x : ℝ => |x|) by fun_prop)).aestronglyMeasurable
      ⟨C, fun x => hC |x|⟩).congr (Filter.Eventually.of_forall fun x => mul_comm _ _)
  have ih : Integrable h := by
    refine ((ig.const_mul 2).indicator (measurableSet_Ici (a := 0))).congr
      (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : 0 ≤ x <;> simp [g, h, indicator, density, hx, abs_of_nonneg, mul_assoc]
  have eq : (fun x => 2 * g x) =ᵐ[volume] (fun x => h x + h (-x)) := by
    have nonzero : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
    filter_upwards [nonzero] with x hx
    rcases lt_or_gt_of_ne hx with hl|hr
    · simp [g, h, density, even, not_le.mpr hl, hl.le, abs_of_neg hl, mul_assoc]
    · simp [g, h, density, even, hr.le, not_le.mpr hr, abs_of_pos hr, mul_assoc]
  change partialIntegral volume (fun x => some (g x)) =
    partialIntegral volume (fun x => some (h x))
  rw [partial_of_integrable ig, partial_of_integrable ih]
  have e := integral_congr_ae eq
  rw [integral_const_mul, both ih] at e
  exact congrArg some (mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) e)

theorem mass {v : ℝ} (hv : 0 < v) : massValue (law (density v)) = some 1 := by
  unfold massValue
  rw [← folded hv (fun _ => 1) measurable_const ⟨1, fun _ => by simp⟩]
  exact mass_one 0 hv

private theorem abs_integrable {v : ℝ} (hv : 0 < v) (x : ℝ) :
    Integrable (fun y => pdf 0 v y * |x+y|) := by
  refine (Order.shifted 0 hv (-x)).abs.congr (Filter.Eventually.of_forall fun y => ?_)
  have hn : 0 ≤ pdf 0 v y := by unfold pdf; positivity
  simp [abs_mul, abs_of_nonneg hn, add_comm]

private theorem abs_mean {v : ℝ} (hv : 0 < v) :
    (∫ x, pdf 0 v x * |x|) = (√Real.pi)⁻¹ * √(2*v) := by
  let h (x : ℝ) := pdf 0 v x * max x 0
  have ih : Integrable h := by
    have i : Integrable (fun x => pdf 0 v x * x) := by simpa using Order.shifted 0 hv 0
    refine (i.indicator (measurableSet_Ici (a := 0))).congr (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : 0 ≤ x
    · simp [h, indicator, hx, max_eq_left hx]
    · simp [h, indicator, hx, max_eq_right (le_of_not_ge hx)]
  have eq (x : ℝ) : pdf 0 v x * |x| = h x + h (-x) := by
    dsimp [h]
    rw [even, ← mul_add]
    congr 1
    rw [abs_eq_max_neg, max_def, max_def, max_def]
    split_ifs <;> linarith
  simp_rw [eq]
  rw [both ih]
  dsimp [h]
  rw [Order.positive_mean 0 hv, Order.positiveMean, zero_mul, zero_add, Order.centered_density hv]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, inv_pow,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  field_simp
  ring

private theorem sum_abs {v w : ℝ} (hv : 0 < v) (hw : 0 < w) :
    expect 0 v (fun x => expect 0 w (fun y => some |x+y|)) =
      some ((√Real.pi)⁻¹ * √(2*(v+w))) := by
  let g (x z : ℝ) := pdf 0 v x * pdf 0 w (z-x) * |z|
  let c (z : ℝ) := (w*0 + v*z)/(v+w)
  let u := v*w/(v+w)
  have hu : 0 < u := by dsimp [u]; positivity
  have factor (x z : ℝ) : g x z = pdf (c z) u x * (pdf 0 (v+w) z * |z|) := by
    have hs : pdf 0 w (z-x) = pdf z w x := by
      unfold pdf
      rw [show (z-x-0)^2 = (x-z)^2 by ring]
    unfold g
    rw [hs, product 0 z hv hw]
    dsimp [c,u]
    ring
  have gi : Integrable (Function.uncurry g) (volume.prod volume) := by
    have mg : Measurable (Function.uncurry g) := by unfold Function.uncurry g pdf; fun_prop
    refine (integrable_prod_iff' mg.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · refine Filter.Eventually.of_forall fun z => ?_
      simp only [Function.uncurry,factor]
      exact (integrable (c z) hu).mul_const _
    · have hj : Integrable (fun z => pdf 0 (v+w) z * |z|) := by
        simpa using abs_integrable (add_pos hv hw) 0
      refine hj.norm.congr (Filter.Eventually.of_forall fun z => ?_)
      have pos (x : ℝ) : 0 ≤ pdf (c z) u x := by unfold pdf; positivity
      simp only [Function.uncurry,factor,norm_mul,Real.norm_of_nonneg (pos _),
        integral_mul_const, integral (c z) hu, one_mul]
  have row (x : ℝ) :
      Value.mul (some (pdf 0 v x)) (expect 0 w (fun y => some |x+y|)) =
        some (∫ z, g x z) := by
    change Value.mul _ (partialIntegral volume (fun y => some (pdf 0 w y * |x+y|))) = _
    rw [partial_of_integrable (abs_integrable hw x), ← integral_add_left_eq_self (g x) x]
    change some (pdf 0 v x * (∫ y, pdf 0 w y * |x+y|)) = _
    rw [← integral_const_mul]
    simp only [g, add_sub_cancel_left, mul_assoc]
  rw [expect]
  simp_rw [row]
  rw [partial_of_integrable (u := fun x => ∫ z, g x z) gi.integral_prod_left,
      integral_integral_swap (f := g) gi]
  simp only [factor, integral_mul_const, integral _ hu, one_mul, abs_mean (add_pos hv hw)]

/-- Keep the full strict observation until the law or the mean is requested. -/
def Draws (v w : ℝ) (d : Option (D (D ℝ))) :=
  ∀ f : D ℝ → Option ℝ,
    (d.bind fun a => integrate a f) =
      expect 0 v (fun x => expect 0 w (fun y => f (.dirac |x+y|)))

private theorem bind_test {α β : Type} (d : Option (D α)) (k : α → Option (D β)) (f : β → Option ℝ) :
    (bindValue d (some k)).bind (fun b => integrate b f) =
      d.bind (fun a => integrate a (fun x => (k x).bind (fun b => integrate b f))) := by
  simpa only [mass_weight_test] using mass_weight_bind d k f

private theorem axis {v a : ℝ} (m : ℝ) (hv : 0 < v) (ha : a ≠ 0) (k : ℝ → Option ℝ) :
    expect m v (fun x => k (a*(x-m))) = expect 0 (a^2*v) k := by
  simpa only [mul_add, mul_neg, sub_eq_add_neg, add_neg_cancel] using change_axis m (-(a*m)) hv ha k

theorem independent (m s n t c k : ℝ) (hs : 0 < s) (ht : 0 < t) (hc : 0 < c) (hk : k ≠ 0)
    {p : ℝ → Option ℝ} {q : ℝ → ℝ → Option ℝ} {r : ℝ → ℝ → Option (D (D ℝ))}
    (hp : ∀ x, p x = some (pdf m s x)) (hq : ∀ x y, q x y = some (pdf n t y))
    (hr : ∀ x y, r x y = some (.dirac (.dirac |√c * ((x-m)+k*(y-n))|))) :
    Draws (c*s) (c*k^2*t) (bindValue (weightValue (some p) lebesgueValue) (some fun x =>
      bindValue (weightValue (some (q x)) lebesgueValue) (some (r x)))) := by
  intro f
  rw [weight_law hp, bind_test]
  simp_rw [fun x => weight_law (hq x), bind_test, hr]
  change expect m s (fun x => expect n t (fun y =>
    f (.dirac |√c * ((x-m)+k*(y-n))|))) = _
  have ha := (Real.sqrt_pos.mpr hc).ne'
  have hb := mul_ne_zero ha hk
  have inner (x : ℝ) := axis n ht hb (fun z => f (.dirac |√c*(x-m)+z|))
  simp only [mul_pow, Real.sq_sqrt hc.le] at inner
  simp_rw [mul_add, ← mul_assoc, inner]
  have outer := axis m hs ha (fun z => expect 0 (c*k^2*t) (fun u => f (.dirac |z+u|)))
  rwa [Real.sq_sqrt hc.le] at outer

theorem observe (v w : ℝ) {u : ℝ} (hv : 0 < v) (hw : 0 < w) (hu : v+w = u)
    {d : Option (D (D ℝ))} (h : Draws v w d) :
    MarkedBoundedEq d (withFailure (law (density u)) 0) := by
  subst u
  intro f hf hb
  rw [h, Marks.with_failure_zero, ← folded (add_pos hv hw) _ hf hb]
  have hs := Gaussian.sum 0 0 hv hw (fun x => f (.dirac |x|))
    (hf.comp (show Measurable (fun x : ℝ => |x|) by fun_prop))
    (by obtain ⟨C,hC⟩ := hb; exact ⟨C, fun x => hC |x|⟩)
  unfold sumLaw at hs
  simp_rw [applyLaw, zero_add] at hs
  exact hs

theorem mean (v w : ℝ) {u : ℝ} (hv : 0 < v) (hw : 0 < w) (hu : v+w = u)
    {d : Option (D (D ℝ))} (h : Draws v w d) :
    ConditionalMean (bindValue d (some some)) (fun x => x) ((√Real.pi)⁻¹ * √(2*u)) := by
  subst u
  refine ⟨1, one_pos, ?_, ?_⟩
  · unfold massValue
    rw [bind_test, h]
    change expect 0 v (fun _ => expect 0 w (fun _ => some 1)) = some 1
    have eq : expect 0 w (fun _ => some 1) = some 1 := mass_one 0 hw
    simp_rw [eq]
    exact mass_one 0 hv
  rw [bind_test, h, one_mul]
  exact sum_abs hv hw

#qsym_check_axioms independent
#qsym_check_axioms observe
#qsym_check_axioms mean

theorem root {e : Option ℝ} {z : ℝ} (h : e = some (z^2)) :
    Option.map (@Presentation.dirac (D ℝ)) (Option.map (@Presentation.dirac ℝ) (Functions.sqrtR.apply e)) =
    some (.dirac (.dirac |z|)) := by
  subst e
  simp [Functions.sqrtR, Function1.apply, sq_nonneg, Real.sqrt_sq_eq_abs, diracValue]

theorem guarded {lo e : Option ℝ} {z : ℝ} {fail : Option (D (D ℝ))}
    (hl : lo = some 0) (h : e = some (z^2)) :
    Binding.conditionalValue (Value.le lo e)
      (Option.map (@Presentation.dirac (D ℝ)) (Option.map (@Presentation.dirac ℝ) (Functions.sqrtR.apply e))) fail =
    some (.dirac (.dirac |z|)) := by
  rw [root h]
  simp [Binding.conditionalValue, Value.le, hl, h, sq_nonneg]

macro "qsym_gauss_fold " m:term:max s:term:max n:term:max t:term:max c:term:max k:term:max v:term:max : tactic => `(tactic| (
  qsym_gauss_eval
  first
  | apply observe ($c*$s) ($c*$k^2*$t) (u := $v) (by norm_num) (by norm_num) (by norm_num)
  | apply mean ($c*$s) ($c*$k^2*$t) (u := $v) (by norm_num) (by norm_num) (by norm_num)
  apply independent $m $s $n $t $c $k (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · intro x; qsym_gauss_weight
  · intro x y; qsym_gauss_weight
  intro x y
  first
  | apply guarded
    · norm_num [Functions.castQR, Functions.castZQ, Functions.castNZ, Function1.apply]
  | apply root
  rw [mul_pow, Real.sq_sqrt (show (0:ℝ) ≤ $c by norm_num)]
  norm_num [Functions.castQR, Functions.castZQ, Functions.castNZ,
    Function1.apply, Function2.apply, Functions.powRN, Value.mul, Value.add] <;> ring
))
end QSym.Distribution.Gaussian.Fold
