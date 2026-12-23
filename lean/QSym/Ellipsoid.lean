import QSym.RawObservation
import QSym.IndependentProduct
import QSym.UniformLaw
import QSym.Semicircle
import QSym.DistributionBindObservation

/-! Sections of a diagonal quadratic under independent uniform coordinates.
The available interval on either side of the centre must contain a whole
semiaxis or have length zero. The choice is made independently on each axis. -/
namespace QSym.Distribution.Ellipsoid
open MeasureTheory Real Set
noncomputable section

structure Axis where
  lo : ℝ
  hi : ℝ
  center : ℝ
  radius : ℝ

namespace Axis
variable (a : Axis)

def q (x : ℝ) := ((x - a.center) / a.radius)^2
def sides := (if a.lo = a.center then 0 else 1 : ℝ) + (if a.hi = a.center then 0 else 1 : ℝ)
def scale := a.radius * a.sides / (a.hi - a.lo)

structure Fits : Prop where
  pos : 0 < a.radius
  width : a.lo < a.hi
  left : a.lo = a.center ∨ a.lo ≤ a.center - a.radius
  right : a.hi = a.center ∨ a.center + a.radius ≤ a.hi

theorem nonneg (x : ℝ) : 0 ≤ a.q x := sq_nonneg _

private theorem restrict (f : ℝ → ℝ) {l h b : ℝ} (hl : l ≤ b) (hh : b ≤ h)
    (hf : ∀ x, b < x → f x = 0) :
    (∫ x in l..h, f x) = ∫ x in l..b, f x := by
  rw [intervalIntegral.integral_of_le (hl.trans hh), intervalIntegral.integral_of_le hl,
    ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
  congr 1
  funext x
  by_cases hx : b < x
  · simp [Set.indicator, hf x hx]
  have hxb := le_of_not_gt hx
  simp [Set.indicator, hxb, hxb.trans hh]

private theorem half (f : ℝ → ℝ) (t : ℝ) (ht : t ≤ 1) (hf : ∀ u, u < 0 → f u = 0)
    (u : ℝ) (hu : 1 ≤ u) :
    (∫ x in (0:ℝ)..u, f (t - x^2)) = ∫ x in (0:ℝ)..√t, f (t - x^2) := by
  apply restrict _ (sqrt_nonneg _) ((sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩))
  intro x hx
  apply hf
  have hx' := (show 0 ≤ √t from sqrt_nonneg _)
  by_cases ht' : 0 ≤ t
  · nlinarith [sq_sqrt ht']
  · nlinarith [sq_nonneg x]

theorem sectionIntegral (h : a.Fits) (f : ℝ → ℝ) (t : ℝ) (ht : t ≤ 1)
    (hf : ∀ x, x < 0 → f x = 0)
    (hi : IntegrableOn (fun x => f (t - a.q x)) (Icc a.lo a.hi)) :
    (∫ x in a.lo..a.hi, f (t - a.q x)) =
      a.radius * a.sides * ∫ x in (0:ℝ)..√t, f (t - x^2) := by
  have hp := h.pos
  have hl : a.lo ≤ a.center := by rcases h.left with he|he <;> linarith
  have hu : a.center ≤ a.hi := by rcases h.right with he|he <;> linarith
  have sub {x y : ℝ} (hx : a.lo ≤ x) (hy : y ≤ a.hi) (hxy : x ≤ y) :
      IntervalIntegrable (fun x => f (t - a.q x)) volume x y :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hxy).mpr (hi.mono_set (Icc_subset_Icc hx hy))
  rw [← intervalIntegral.integral_add_adjacent_intervals (sub le_rfl hu hl) (sub hl le_rfl hu)]
  have changeVar (l r c : ℝ) (hc : c ≠ 0) :
      (∫ x in l..r, f (t - ((x-a.center)/c)^2)) =
      c * ∫ x in (l-a.center)/c..(r-a.center)/c, f (t - x^2) := by
    rw [intervalIntegral.integral_comp_sub_right (fun y => f (t-(y/c)^2)) a.center,
      intervalIntegral.integral_comp_div (fun y => f (t-y^2)) hc, smul_eq_mul]
  unfold q sides
  rw [mul_add, add_mul]
  congr 1
  · split
    · rename_i he
      rw [he]; simp
    · rename_i hn
      have hb := h.left.resolve_left hn
      have hq : 1 ≤ (a.lo - a.center) / -a.radius :=
        (le_div_iff_of_neg (by linarith : -a.radius < 0)).mpr (by linarith)
      have e (x : ℝ) : ((x - a.center) / a.radius)^2 = ((x - a.center) / -a.radius)^2 := by
        rw [div_neg, neg_sq]
      simp_rw [e]
      rw [changeVar _ _ _ (neg_ne_zero.mpr hp.ne'), sub_self, zero_div,
        intervalIntegral.integral_symm, half f t ht hf _ hq]
      ring
  · split
    · rename_i he
      rw [he]; simp
    · rename_i hn
      have hb := h.right.resolve_left hn
      have hq : 1 ≤ (a.hi - a.center) / a.radius := (le_div_iff₀ hp).mpr (by linarith)
      rw [changeVar _ _ _ hp.ne', sub_self, zero_div, half f t ht hf _ hq, mul_one]

/-- Integrate one section, including a constant background. The section
coefficient can be signed, since the test of a Boolean is arbitrary. -/
theorem draw (h : a.Fits) {k : ℝ → Option (D Bool)} (score : Bool → ℝ)
    (t b w : ℝ) (ht : t ≤ 1) (f : ℝ → ℝ) (hf : ∀ x, x < 0 → f x = 0)
    (hi : IntegrableOn (fun x => f (t - a.q x)) (Icc a.lo a.hi))
    (hk : ∀ x, (k x).bind (fun d => integrate d (fun y => some (score y))) =
      some (b + w * f (t - a.q x))) :
    (bindValue (Convolution.law (Uniform.pdf a.lo a.hi)) (some k)).bind
      (fun d => integrate d (fun y => some (score y))) =
    some (b + w * a.scale * ∫ x in (0:ℝ)..√t, f (t - x^2)) := by
  have h0 : IntegrableOn (fun x => b + w * f (t - a.q x)) (Icc a.lo a.hi) :=
    (integrableOn_const.mpr (Or.inr measure_Icc_lt_top)).add (hi.const_mul w)
  have hp : Integrable (fun x => Uniform.pdf a.lo a.hi x * (b + w * f (t - a.q x))) := by
    have he := (integrable_indicator_iff measurableSet_Icc).mpr (h0.const_mul (a.hi - a.lo)⁻¹)
    convert he using 1
    funext x
    by_cases hx : x ∈ Icc a.lo a.hi <;> simp [Uniform.pdf,indicator,hx]
  change (bind (.density (fun x => some (Uniform.pdf a.lo a.hi x)) some) k).bind _ = _
  rw [integrate_bind]
  change partialIntegral volume (fun x => Value.mul (some (Uniform.pdf a.lo a.hi x))
    ((k x).bind (fun d => integrate d (fun y => some (score y))))) = _
  simp_rw [hk]
  change partialIntegral volume (fun x => some (Uniform.pdf a.lo a.hi x *
    (b + w * f (t - a.q x)))) = _
  have hi' := (intervalIntegrable_iff_integrableOn_Icc_of_le h.width.le).mpr hi
  rw [Convolution.partial_of_integrable hp, Uniform.pairing h.width.le,
    intervalIntegral.integral_add intervalIntegrable_const (hi'.const_mul w),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
    a.sectionIntegral h f t ht hf hi]
  unfold scale
  have hw := (sub_pos.mpr h.width).ne'
  congr 1
  field_simp
  ring

end Axis

def event (strict : Bool) (t : ℝ) : Prop := if strict then 0 < t else 0 ≤ t
open scoped Classical in
def step (strict : Bool) (t : ℝ) : ℝ := if event strict t then 1 else 0

theorem step_i (a : Axis) (strict : Bool) (t : ℝ) :
    IntegrableOn (fun x => step strict (t - a.q x)) (Icc a.lo a.hi) := by
  have hc : Continuous (fun x => t - a.q x) := by unfold Axis.q; fun_prop
  have hm : MeasurableSet {x | event strict (t - a.q x)} := by
    cases strict
    · exact measurableSet_le measurable_const hc.measurable
    · exact measurableSet_lt measurable_const hc.measurable
  exact (integrableOn_const.mpr (Or.inr measure_Icc_lt_top)).indicator hm

theorem step_area (strict : Bool) (t : ℝ) :
    (∫ x in (0:ℝ)..√t, step strict (t - x^2)) = √t := by
  by_cases ht : 0 ≤ t
  · rw [intervalIntegral.integral_of_le (sqrt_nonneg t), ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    trans ∫ _ in Ioo (0:ℝ) (√t), (1:ℝ)
    · refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
      have h : 0 < t - x^2 := by nlinarith [hx.1,hx.2,sq_sqrt ht]
      cases strict <;> simp [step,event,h,h.le]
    · rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (sqrt_nonneg t),
        intervalIntegral.integral_const]; simp
  · rw [sqrt_eq_zero_of_nonpos (le_of_not_ge ht)]; simp

theorem arch_area (t : ℝ) :
    (∫ x in (0:ℝ)..√t, √(t - x^2)) = π / 4 * max t 0 := by
  by_cases ht : 0 < t
  · have h := StepSource.Semicircle.rightArea 0 (√t) 1 (sqrt_pos.mpr ht) one_pos
    simp only [zero_add, sub_zero, one_mul, sqrt_one, sq_sqrt ht.le] at h
    rw [h,max_eq_left ht.le]; ring
  · rw [sqrt_eq_zero_of_nonpos (le_of_not_gt ht),max_eq_right (le_of_not_gt ht)]; simp

theorem cap_area : (∫ x in (0:ℝ)..√1, max (1 - x^2) 0) = 2/3 := by
  rw [sqrt_one]
  trans ∫ x in (0:ℝ)..1, 1 - x^2
  · apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    exact max_eq_left (by nlinarith [hx.1,hx.2])
  rw [intervalIntegral.integral_sub (g := fun x : ℝ => x^2) intervalIntegrable_const
        ((continuous_id.pow 2).intervalIntegrable _ _),
      intervalIntegral.integral_const,integral_pow]
  norm_num


open scoped Classical in
def pick (strict inside : Bool) (t : ℝ) := if event strict t then inside else !inside

def sample (a : Axis) := Convolution.law (Uniform.pdf a.lo a.hi)

def reply (d : Option (D Bool)) (s : Bool → ℝ) :=
  d.bind (fun e => integrate e (fun y => some (s y)))

def Section (d : Option (D Bool)) (inside : Bool) (p : ℝ) :=
  ∀ s, reply d s = some (s (!inside) + (s inside - s (!inside)) * p)

variable {a b c : Axis} {strict inside : Bool} {t : ℝ}

theorem chord (h : a.Fits) (ht : t ≤ 1) {k : ℝ → Option (D Bool)}
    (hk : ∀ x, k x = some (.dirac (pick strict inside (t - a.q x)))) :
    Section (bindValue (sample a) (some k)) inside (a.scale * √t) := by
  intro s
  unfold reply sample
  rw [← mul_assoc, ← step_area strict t]
  refine a.draw h s t _ _ ht (step strict) ?_ (step_i a strict t) ?_
  · intro x hx
    cases strict <;> simp [step,event,not_le.mpr hx,not_lt.mpr hx.le]
  intro x
  rw [hk]
  change some (s (pick _ _ _)) = _
  by_cases he : event strict (t - a.q x) <;> simp [pick, step, he]

theorem disk (ha : a.Fits) (hb : b.Fits) (ht : t ≤ 1) {k : ℝ → ℝ → Option (D Bool)}
    (hk : ∀ x y, k x y = some (.dirac (pick strict inside (t - a.q x - b.q y)))) :
    Section (bindValue (sample a) (some fun x => bindValue (sample b) (some (k x))))
      inside (a.scale * b.scale * (π/4) * max t 0) := by
  intro s
  have hi : Continuous (fun x => √(t - a.q x)) := by unfold Axis.q; fun_prop
  have d := a.draw ha (k := fun x => bindValue (sample b) (some (k x))) s t
    (s (!inside)) ((s inside - s (!inside)) * b.scale) ht Real.sqrt
    (fun _ hx => sqrt_eq_zero_of_nonpos hx.le) (hi.integrableOn_Icc) (by
      intro x
      rw [mul_assoc]
      exact chord hb (by linarith [a.nonneg x]) (hk x) s)
  rw [arch_area] at d
  unfold reply sample
  apply d.trans
  congr 1
  ring

theorem ball (ha : a.Fits) (hb : b.Fits) (hc : c.Fits)
    {k : ℝ → ℝ → ℝ → Option (D Bool)}
    (hk : ∀ x y z, k x y z = some (.dirac (pick strict inside (1 - a.q x - b.q y - c.q z)))) :
    Section (bindValue (sample a) (some fun x => bindValue (sample b) (some fun y =>
      bindValue (sample c) (some (k x y)))))
      inside (a.scale * b.scale * c.scale * (π/6)) := by
  intro s
  have hi : Continuous (fun x => max (1 - a.q x) 0) := by unfold Axis.q; fun_prop
  have d := a.draw ha (k := fun x => bindValue (sample b) (some fun y =>
      bindValue (sample c) (some (k x y)))) s 1
    (s (!inside)) ((s inside - s (!inside)) * (b.scale * c.scale * (π/4))) le_rfl
    (fun u => max u 0) (fun _ hx => max_eq_right hx.le) hi.integrableOn_Icc (by
      intro x
      rw [mul_assoc]
      exact disk hb hc (by linarith [a.nonneg x]) (hk x) s)
  rw [cap_area] at d
  unfold reply sample
  apply d.trans
  congr 1
  ring

def coin (p : ℝ) := some (IndependentProduct.two (1-p) p false true)

theorem law {d : Option (D Bool)} {p v : ℝ} (i : Bool)
    (hv : v = if i then p else 1-p) (h : Section d i p) : TotalEq d (coin v) := by
  intro s
  change reply d s = some ((1-v)*s false + v*s true)
  rw [h,hv]
  cases i <;> simp <;> ring

theorem normalized {d : Option (D Bool)} {p : ℝ} (h : TotalEq d (coin p)) :
    Normalized d (coin p) := by
  refine ⟨1, one_pos, ?_, ?_⟩
  · rw [h.mass]
    change some ((1-p)*1 + p*1) = (some (1:ℝ))
    congr 1
    ring
  · intro s
    rw [integrate_scaleValue,inv_one,Value.mul_one_left]
    exact h s

theorem mean {d : Option (D Bool)} {p : ℝ} (h : Normalized d (coin p)) :
    ConditionalMean d (fun x => if x then 1 else 0) p := by
  apply h.mean
  change some ((1-p)*0 + p*1) = _
  simp

theorem raw {d : Option (D Bool)} {p : ℝ} (h : TotalEq d (coin p)) :
    RawIntegral d (fun x => if x then 1 else 0) p := by
  unfold RawIntegral
  rw [h]
  change some ((1-p)*0 + p*1) = _
  simp


theorem report2 (a b : Axis) (strict inside : Bool)
    {p q : ℝ → Option ℝ} {k : ℝ → ℝ → Option (D Bool)} {v : ℝ}
    (ha : a.Fits) (hb : b.Fits)
    (hp : ∀ x, p x = some (Uniform.pdf a.lo a.hi x))
    (hq : ∀ y, q y = some (Uniform.pdf b.lo b.hi y))
    (hv : v = if inside then a.scale*b.scale*(π/4) else 1-a.scale*b.scale*(π/4))
    (hk : ∀ x y, k x y = some (.dirac (pick strict inside (1 - a.q x - b.q y)))) :
    TotalEq (bindValue (weightValue (some p) lebesgueValue) (some fun x =>
      bindValue (weightValue (some q) lebesgueValue) (some (k x)))) (coin v) := by
  rw [Convolution.weight_law hp,Convolution.weight_law hq]
  exact law inside (by simpa using hv) (disk ha hb le_rfl hk)

theorem report3 (a b c : Axis) (strict inside : Bool)
    {p q r : ℝ → Option ℝ} {k : ℝ → ℝ → ℝ → Option (D Bool)} {v : ℝ}
    (ha : a.Fits) (hb : b.Fits) (hc : c.Fits)
    (hp : ∀ x, p x = some (Uniform.pdf a.lo a.hi x))
    (hq : ∀ y, q y = some (Uniform.pdf b.lo b.hi y))
    (hr : ∀ z, r z = some (Uniform.pdf c.lo c.hi z))
    (hv : v = if inside then a.scale*b.scale*c.scale*(π/6) else 1-a.scale*b.scale*c.scale*(π/6))
    (hk : ∀ x y z, k x y z = some (.dirac (pick strict inside (1 - a.q x - b.q y - c.q z)))) :
    TotalEq (bindValue (weightValue (some p) lebesgueValue) (some fun x =>
      bindValue (weightValue (some q) lebesgueValue) (some fun y =>
        bindValue (weightValue (some r) lebesgueValue) (some (k x y))))) (coin v) := by
  rw [Convolution.weight_law hp, Convolution.weight_law hq, Convolution.weight_law hr]
  exact law inside hv (ball ha hb hc hk)

#qsym_check_axioms report2
#qsym_check_axioms report3
#qsym_check_axioms normalized
#qsym_check_axioms mean
#qsym_check_axioms raw

open scoped QSym.Readable
macro "qsym_ellipsoid_fits" : tactic => `(tactic| (
  constructor
  · norm_num <;> positivity
  · norm_num
  · first | left; norm_num; done
          | right; rw [le_sub_comm]; first | norm_num; done | rw [Real.sqrt_le_iff]; norm_num
  · first | left; norm_num; done
          | right; rw [← le_sub_iff_add_le']; first | norm_num; done | rw [Real.sqrt_le_iff]; norm_num
))
macro "qsym_ellipsoid_volume" : tactic => `(tactic| (
  norm_num [Axis.scale, Axis.sides]
  first
    | ring1
    | (try rw [sub_right_inj])
      apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
      simp (disch := norm_num) only [mul_pow, div_pow, Real.sq_sqrt]
      norm_num <;> ring
))
macro "qsym_ellipsoid_point" : tactic => `(tactic| (
  intros
  norm_num [Functions.castQR, Functions.castZQ, Functions.castNZ,
    Function1.apply, Function2.apply, Functions.powRN, Value.mul, Value.add,
    Value.lt, Value.le, pick, event, Axis.q, div_pow]
  try apply Bool.eq_iff_iff.mpr
  try simp (disch := norm_num) only [mul_pow, Real.sq_sqrt, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, not_le, not_lt]
  constructor <;> intro h <;> linarith
))
end
end QSym.Distribution.Ellipsoid
