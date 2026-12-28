import QSym.GaussianAffine
import QSym.MarkedImage
import QSym.UniformLaw
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! A full number of turns of a uniform phase, and the radial substitution for
a pair of independent Gaussian coordinates. These formulas are for bounded
measurable tests, so they can also be used after a measurable map. -/

noncomputable section
namespace QSym.Distribution.Gaussian.Polar
open MeasureTheory Set Convolution
open scoped Real

/-- Any nonzero whole number of turns, in either direction. -/
theorem turns {g : ℝ → ℝ} (hp : Function.Periodic g (2*π))
    (hg : Measurable g) (hb : ∃ C, ∀ x, ‖g x‖ ≤ C)
    {n : ℤ} (hn : n ≠ 0) (b : ℝ) :
    (∫ x in Ioo (0 : ℝ) 1, g ((n:ℝ)*(2*π) * x + b)) =
      (2*π)⁻¹ * ∫ x in Ioo (-π) π, g x := by
  have hi : ∀ s t, IntervalIntegrable g volume s t := by
    intro s t
    rw [intervalIntegrable_iff]
    have h : IntegrableOn (fun _ => (1:ℝ)) (uIoc s t) :=
      integrableOn_const.mpr (.inr measure_Ioc_lt_top)
    simpa using h.bdd_mul hg.aestronglyMeasurable hb
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π)]
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  rw [intervalIntegral.integral_comp_mul_add g (mul_ne_zero hn' (by positivity)),
    mul_zero, zero_add, mul_one, add_comm _ b,
    ← zsmul_eq_mul, hp.intervalIntegral_add_zsmul_eq n b hi,
    hp.intervalIntegral_add_eq b (-π), show -π + 2*π = π by ring,
    smul_eq_mul, zsmul_eq_mul]
  field_simp
  ring

def radius (c t : ℝ) := √(-c * Real.log t)

theorem radial {c : ℝ} (hc : 0 < c) (f : ℝ → ℝ) :
    (∫ u in Ioo (0 : ℝ) 1, f (radius c u)) =
      ∫ r in Ioi (0 : ℝ), (2*c⁻¹*r*Real.exp (-c⁻¹*r^2)) * f r := by
  let T (r : ℝ) := Real.exp (-c⁻¹*r^2)
  have inv (r : ℝ) (hr : 0 < r) : radius c (T r) = r := by
    unfold radius T
    rw [Real.log_exp, ← mul_assoc, neg_mul_neg, mul_inv_cancel₀ hc.ne',
      one_mul, Real.sqrt_sq hr.le]
  have im : T '' Ioi 0 = Ioo 0 1 := by
    ext u
    constructor
    · rintro ⟨r,hr,rfl⟩
      exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr
        (mul_neg_of_neg_of_pos (by simp [hc]) (sq_pos_of_pos hr))⟩
    · rintro ⟨hu,hu'⟩
      have hl := Real.log_neg hu hu'
      refine ⟨radius c u, Real.sqrt_pos.2 (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hc) hl), ?_⟩
      unfold T radius
      rw [Real.sq_sqrt (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hc) hl).le, ← mul_assoc,
        neg_mul_neg, inv_mul_cancel₀ hc.ne', one_mul, Real.exp_log hu]
  have hd (r : ℝ) (_ : r ∈ Ioi (0 : ℝ)) :
      HasDerivWithinAt T (-(2*c⁻¹*r*T r)) (Ioi 0) r := by
    convert (((hasDerivAt_pow 2 r).const_mul (-c⁻¹)).exp).hasDerivWithinAt using 1
    unfold T
    norm_num
    ring
  have inj : InjOn T (Ioi 0) := fun r hr s hs e =>
    (inv r hr).symm.trans ((congrArg (radius c) e).trans (inv s hs))
  rw [← im, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd inj]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr' : 0 < r := hr
  rw [inv r hr', smul_eq_mul, abs_neg, abs_of_pos (by unfold T; positivity)]

def point (r a : ℝ) := (r*Real.cos a,r*Real.sin a)

def sample (c : ℝ) (n : ℤ) (b u v : ℝ) := point (radius c u) ((n:ℝ)*(2*π)*v+b)

def density (c : ℝ) (p : ℝ × ℝ) := (π*c)⁻¹ * Real.exp (-c⁻¹ * (p.1^2+p.2^2))

theorem change {c : ℝ} (hc : 0 < c) {n : ℤ} (hn : n ≠ 0) (b : ℝ)
    {f : ℝ × ℝ → ℝ} (hf : Measurable f) (hb : ∃ C, ∀ x, ‖f x‖ ≤ C) :
    (∫ u in Ioo (0 : ℝ) 1, ∫ v in Ioo (0 : ℝ) 1, f (sample c n b u v)) =
    ∫ p : ℝ × ℝ, density c p * f p := by
  obtain ⟨C,hC⟩ := hb
  let k (p : ℝ × ℝ) := f (point p.1 p.2) * (p.1*Real.exp (-c⁻¹*p.1^2))
  have ik : IntegrableOn k (Ioi 0 ×ˢ Ioo (-π) π) (volume.prod volume) := by
    have hi : IntegrableOn (fun _ => (1 : ℝ)) (Ioo (-π) π) :=
      integrableOn_const.mpr (.inr measure_Ioo_lt_top)
    have hj := ((integrable_mul_exp_neg_mul_sq (inv_pos.mpr hc)).integrableOn
      (s := Ioi 0)).mul_prod hi
    simp only [mul_one] at hj
    rw [IntegrableOn, ← Measure.prod_restrict]
    exact hj.bdd_mul (hf.comp (show Measurable (fun p : ℝ × ℝ => point p.1 p.2)
      from by unfold point; fun_prop)).aestronglyMeasurable ⟨C, fun p => hC _⟩
  have h (r : ℝ) : (∫ v in Ioo (0 : ℝ) 1, f (point r ((n:ℝ)*(2*π)*v+b))) =
      (2*π)⁻¹ * ∫ a in Ioo (-π) π, f (point r a) :=
    turns (g := fun a => f (point r a)) (by
      intro a
      simp only [point, Real.sin_periodic a, Real.cos_periodic a])
      (hf.comp (show Measurable (point r) from by unfold point; fun_prop)) ⟨C,fun _ => hC _⟩ hn b
  unfold sample
  simp_rw [h]
  rw [radial hc (fun r => (2*π)⁻¹ * ∫ a in Ioo (-π) π, f (point r a))]
  calc
    _ = (π*c)⁻¹ * ∫ p in Ioi (0:ℝ) ×ˢ Ioo (-π) π, k p ∂volume.prod volume := by
      rw [setIntegral_prod _ ik, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
      simp only [k, integral_mul_const]
      field_simp
      ring
    _ = _ := by
      rw [← integral_comp_polarCoord_symm, ← integral_const_mul, Measure.volume_eq_prod]
      congr with p : 1
      simp only [k, point, density, polarCoord_symm_apply, smul_eq_mul, mul_pow,
        ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
      ring

def pair {α : Type} (p : ℝ → ℝ) (F : ℝ × ℝ → α) : Option (D α) :=
  bindValue (law p) (some fun u => bindValue (law p) (some fun v =>
    some (.dirac (F (u,v)))))

theorem pair_test {α : Type} {p : ℝ → ℝ} (hp : Integrable p) (F : ℝ × ℝ → α)
    (f : α → ℝ) (hf : Measurable (fun x => f (F x))) (hb : ∃ C, ∀ x, ‖f (F x)‖ ≤ C) :
    ((pair p F).bind fun a => integrate a (fun x => some (f x))) =
      some (∫ u, p u * ∫ v, p v * f (F (u,v))) := by
  obtain ⟨C,hC⟩ := hb
  have hj := ((hp.mul_prod hp).bdd_mul hf.aestronglyMeasurable ⟨C,hC⟩).congr
    (Filter.Eventually.of_forall fun x => mul_comm _ _)
  have hi := hj.integral_prod_left
  simp only [mul_assoc,integral_const_mul] at hi
  let P : D ℝ := .density (fun x => some (p x)) some
  have row (u : ℝ) :
      ((bindValue (law p) (some fun v => some (.dirac (F (u,v))))).bind
        fun a => integrate a (fun x => some (f x))) =
         some (∫ v, p v * f (F (u,v))) := by
    refine (integrate_bind P _ _).trans ?_
    have h : Measurable (fun v => f (F (u,v))) :=
      hf.comp (show Measurable (fun v : ℝ => (u,v)) from by fun_prop)
    exact partial_of_integrable ((hp.bdd_mul h.aestronglyMeasurable
      ⟨C,fun v => hC (u,v)⟩).congr (Filter.Eventually.of_forall fun x => mul_comm _ _))
  refine (integrate_bind P _ _).trans ?_
  simp_rw [row]
  exact partial_of_integrable hi

theorem unit {α : Type} {p : ℝ → ℝ} (hp : Integrable p) (h : massValue (law p) = some 1)
    (F : ℝ × ℝ → α) :
    massValue (pair p F) = some 1 := by
  have n : (∫ x, p x * 1) = 1 := Option.some.inj
    ((partial_of_integrable (hp.mul_const (1:ℝ))).symm.trans h)
  exact (pair_test hp F (fun _ => 1) measurable_const ⟨1,by simp⟩).trans (by rw [n,n])

theorem mark {α : Type} (d : Option (D α)) (f : D α → ℝ) :
    ((withFailure d 0).bind fun a => integrate a (fun x => some (f x))) =
    (d.bind fun a => integrate a (fun x => some (f (.dirac x)))) := by
  unfold withFailure
  rw [integrate_addValue]
  have test : ((bindValue d (some fun x => some (.dirac (.dirac x)))).bind
      fun a => integrate a fun x => some (f x)) =
      (d.bind fun a => integrate a (fun x => some (f (.dirac x)))) := by
    cases d with
    | none => rfl
    | some d => exact integrate_bind d _ _
  rw [test]
  change Value.add _ (some (0*f .zero)) = _
  rw [zero_mul,Value.add_zero_right]

def gaussian {α : Type} (c : ℝ) (F : ℝ × ℝ → α) := pair (pdf 0 (c/2)) F

theorem mass {α : Type} {c : ℝ} (hc : 0 < c) (F : ℝ × ℝ → α) :
    massValue (withFailure (gaussian c F) 0) = some 1 :=
  (mark _ (fun _ => 1)).trans
    (unit (integrable 0 (by positivity : 0 < c/2)) (mass_one 0 (by positivity)) F)

theorem gaussian_test {α : Type} {c : ℝ} (hc : 0 < c) (F : ℝ × ℝ → α)
    (f : α → ℝ) (hf : Measurable (fun x => f (F x))) (hb : ∃ C, ∀ x, ‖f (F x)‖ ≤ C) :
    ((gaussian c F).bind fun a => integrate a (fun x => some (f x))) =
      some (∫ p : ℝ × ℝ, density c p * f (F p)) := by
  have hp := integrable 0 (by positivity : 0 < c/2)
  have hj := ((hp.mul_prod hp).bdd_mul hf.aestronglyMeasurable hb).congr
    (Filter.Eventually.of_forall fun x => mul_comm _ _)
  have e (p : ℝ × ℝ) : density c p = pdf 0 (c/2) p.1 * pdf 0 (c/2) p.2 := by
    unfold density pdf
    rw [sub_zero, sub_zero, mul_mul_mul_comm, ← Real.exp_add, ← mul_inv, ← sq,
      Real.sq_sqrt (by positivity), ← mul_add, show 2*π*(c/2) = π*c by ring,
      show 2*(c/2)= c by ring]
  simp_rw [e]
  rw [Measure.volume_eq_prod, integral_prod _ hj]
  simp only [mul_assoc,integral_const_mul]
  exact pair_test hp F f hf hb

def radialInput (rev : Bool) (u : ℝ) := if rev then 1-u else u

def checked {α : Type} (t : ℝ) (x : α) : D α :=
  if 0 < t ∧ t ≤ 1 then .dirac x else .zero

def model {α : Type} (rev : Bool) (c : ℝ) (n : ℤ) (b : ℝ) (F : ℝ × ℝ → α) :=
  pair (Uniform.pdf 0 1) (fun p => checked (radialInput rev p.1)
    (F (sample c n b (radialInput rev p.1) p.2)))

private theorem unit_pair (g : ℝ → ℝ) :
    (∫ x, Uniform.pdf 0 1 x * g x) = ∫ x in Ioo (0:ℝ) 1, g x := by
  rw [Uniform.pairing zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, sub_zero, inv_one, one_mul]

private theorem unit_flip (rev : Bool) (g : ℝ → ℝ) :
    (∫ x in Ioo (0:ℝ) 1, g (radialInput rev x)) = ∫ x in Ioo (0:ℝ) 1, g x := by
  cases rev
  · rfl
  change (∫ x in Ioo (0:ℝ) 1, g (1-x)) = _
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_left, sub_self, sub_zero,
    intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]

theorem report {α : Type} [MeasurableSpace α] {c : ℝ} {n : ℤ} {b : ℝ} {rev : Bool}
    {F : ℝ × ℝ → α} (hc : 0 < c) (hn : n ≠ 0) (hF : Measurable F) :
    MarkedImageEq (model rev c n b F) (withFailure (gaussian c F) 0) := by
  intro f hf hb
  rw [mark]
  obtain ⟨C,hC⟩ := hb
  let G (p : ℝ × ℝ) := f (checked (radialInput rev p.1)
      (F (sample c n b (radialInput rev p.1) p.2)))
  have hG : Measurable G := by
    have ht : Measurable (fun p : ℝ × ℝ => radialInput rev p.1) := by
      cases rev <;> simp [radialInput] <;> fun_prop
    have hs : Measurable (fun p : ℝ × ℝ => sample c n b (radialInput rev p.1) p.2) := by
      unfold sample point radius
      fun_prop
    unfold G checked
    simp_rw [apply_ite f]
    exact Measurable.ite (MeasurableSet.inter
      (measurableSet_lt (measurable_const (a := (0:ℝ))) ht)
      (measurableSet_le ht (measurable_const (a := (1:ℝ)))))
      (hf.comp (hF.comp hs)) measurable_const
  have bG : ∃ B, ∀ p, ‖G p‖ ≤ B := by
    refine ⟨max C ‖f .zero‖, fun p => ?_⟩
    unfold G checked
    split
    · exact le_max_of_le_left (hC _)
    · exact le_max_right _ _
  have hm : Measurable (fun p => f (.dirac (F p))) := hf.comp hF
  have bm : ∃ B, ∀ p, ‖f (.dirac (F p))‖ ≤ B := ⟨C,fun _ => hC _⟩
  rw [gaussian_test hc F _ hm bm, ← change hc hn b hm bm]
  unfold model
  rw [pair_test (Uniform.integrable 0 1) _ f hG bG]
  congr 1
  simp_rw [unit_pair]
  rw [unit_flip rev (fun t => ∫ v in Ioo (0:ℝ) 1, f (checked t (F (sample c n b t v))))]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
  simp only [checked,if_pos (show 0 < u ∧ u ≤ 1 from ⟨hu.1,hu.2.le⟩)]

/-- Read a pair of output coordinates, without restricting the order of
addition or multiplication in the original program. -/
def row (a b c d p q : ℝ) (z : ℝ × ℝ) : Fin 2 → ℝ :=
  ![a*z.1+b*z.2+p,c*z.1+d*z.2+q]

theorem row_measurable (a b c d p q : ℝ) : Measurable (row a b c d p q) := by
  refine measurable_pi_lambda _ (fun i => ?_)
  fin_cases i <;> simp [row] <;> fun_prop

theorem complement {α : Type} (u : ℝ) {x : α} {k : Option (D (D α))}
    {o z : Option ℝ} (ho : o = some 1) (hz : z = some 0)
    (h : 0 < 1-u → 1-u ≤ 1 → k = some (.dirac (.dirac x))) :
    Binding.conditionalValue (Value.lt (some u) o)
      (Binding.conditionalValue (Value.le z (some u)) k (some (.dirac .zero)))
        (some (.dirac .zero)) = some (.dirac (checked (1-u) x)) := by
  subst ho hz
  by_cases hu : u < 1
  · by_cases hv : 0 ≤ u
    · have hi := sub_pos.mpr hu
      have hj := sub_le_self (1:ℝ) hv
      simp [Value.lt,Value.le,Binding.conditionalValue,hu,hv,checked,hi,hj,h hi hj]
    · simp [Value.lt,Value.le,Binding.conditionalValue,hu,hv,checked,
        show ¬1-u ≤ 1 by linarith]
  · simp [Value.lt,Binding.conditionalValue,hu,checked,show ¬0 < 1-u by linarith]

theorem root {c u : ℝ} (hc : 0 < c) (hu : 0 < u) (hv : u ≤ 1)
    {r : Option ℝ} (hr : r = some (-c*Real.log u)) :
    Functions.sqrtR.apply r = some (radius c u) := by
  subst hr
  simp [radius,Function1.apply,Functions.sqrtR,
    mul_nonpos_of_nonneg_of_nonpos hc.le (Real.log_nonpos hu.le hv)]

theorem direct {α : Type} (u : ℝ) {x : α} {k : Option (D (D α))}
    {o z : Option ℝ} (ho : o = some 1) (hz : z = some 0)
    (h : 0 < u → u ≤ 1 → k = some (.dirac (.dirac x))) :
    Binding.conditionalValue (Value.lt z (some u))
      (Binding.conditionalValue (Value.le (some u) o) k (some (.dirac .zero)))
        (some (.dirac .zero)) = some (.dirac (checked u x)) := by
  subst ho hz
  by_cases hu : 0 < u
  · by_cases hv : u ≤ 1
    · simp [Value.lt,Value.le,Binding.conditionalValue,hu,hv,checked,h hu hv]
    · simp [Value.lt,Value.le,Binding.conditionalValue,hu,hv,checked]
  · simp [Value.lt,Binding.conditionalValue,hu,checked]

theorem domain {α : Type} (u : ℝ) {x : α} {k : Option (D (D α))}
    {z z' s : Option ℝ} {c : ℝ} (hc : 0 < c) (hz : z = some 0) (hz' : z' = some 0)
    (hs : 0 < u → s = some (-c * Real.log u))
    (h : 0 < u → u ≤ 1 → k = some (.dirac (.dirac x))) :
    Binding.conditionalValue (Value.lt z (some u))
      (Binding.conditionalValue (Value.le z' s) k (some (.dirac .zero)))
        (some (.dirac .zero)) = some (.dirac (checked u x)) := by
  subst hz hz'
  by_cases hu : 0 < u
  · have hq : c * Real.log u ≤ 0 ↔ u ≤ 1 := by
      rw [← Real.log_nonpos_iff hu.le]
      constructor
      · intro h
        by_contra! hpos
        exact not_le.mpr (mul_pos hc hpos) h
      · exact mul_nonpos_of_nonneg_of_nonpos hc.le
    by_cases hv : u ≤ 1
    · simp [hs hu,Value.lt,Value.le,Binding.conditionalValue,checked,hu,hv,hq,h hu hv]
    · simp [hs hu,Value.lt,Value.le,Binding.conditionalValue,checked,hu,hv,hq]
  · simp [Value.lt,Binding.conditionalValue,hu,checked]

/-- A total return from two independent draws is a convenient intermediate
row. The next kernel sees the complete row before any coordinate is erased. -/
theorem through {α β : Type} {d : Option (D α)} {k : α → Option (D β)}
    {p : ℝ → ℝ} (H : ℝ × ℝ → α) {F : ℝ × ℝ → β}
    (hd : d = pair p H) (h : ∀ u v, k (H (u,v)) = some (.dirac (F (u,v)))) :
    bindValue d (some k) = pair p F := by
  subst hd
  change some (Presentation.integral (α := β) (fun u => .scale (p u) (.integral (fun v =>
    (scaleValue (some (p v)) (k (H (u,v)))).getD .invalid)))) = _
  simp_rw [h]
  rfl

theorem success {α β : Type} (x : α) {k : α → Option (D (D β))} {t : Option (D (D β))}
    (hk : k x = t) :
    Binding.conditionalValue (Value.not (Value.nonzero (massValue (some (.dirac x)))))
      (some (.dirac .zero)) (bindValue (some (.dirac x)) (some k)) = t := by
  have ht : Value.not (Value.nonzero (massValue (some (.dirac x)))) = some false := by
    change Value.not (Value.nonzero (some (1:ℝ))) = _
    simp [Value.not,Value.nonzero]
  rw [ht]
  exact hk

/-- The displayed density is checked on the same tests as the
Gaussian law, including the Jacobian of the final affine coordinates. -/
def HasDensity (d : Option (D (Fin 2 → ℝ))) (w : ℝ → ℝ → ℝ) : Prop :=
  ∀ f : (Fin 2 → ℝ) → ℝ, Measurable f → (∃ C, ∀ x, ‖f x‖ ≤ C) →
    (d.bind fun a => integrate a (fun x => some (f x))) =
      some (∫ z : ℝ × ℝ, w z.1 z.2 * f ![z.1,z.2])

theorem affine_density (s a b c d p q k : ℝ) (E : ℝ → ℝ → ℝ)
    (hs : 0 < s) (hk : 0 < k)
    (hJ : ((a*d-b*c)*k)^2 = (s⁻¹)^2)
    (hE : ∀ x y, E (a*x+b*y+p) (c*x+d*y+q) = -s⁻¹*(x^2+y^2)) :
    HasDensity (gaussian s (row a b c d p q))
      (fun x y => π⁻¹ * k * Real.exp (E x y)) := by
  intro f hf hb
  obtain ⟨C,hC⟩ := hb
  have hj : |a*d-b*c| * k = s⁻¹ := by
    rw [← abs_of_pos hk, ← abs_mul]
    exact (sq_eq_sq₀ (abs_nonneg _) (by positivity)).mp ((sq_abs _).trans hJ)
  have hd : a*d-b*c ≠ 0 := by
    intro h
    rw [h,abs_zero,zero_mul] at hj
    exact (inv_pos.mpr hs).ne hj
  let T (z : ℝ × ℝ) := (a*z.1+b*z.2+p,c*z.1+d*z.2+q)
  let R (z : ℝ × ℝ) := ((d*(z.1-p)-b*(z.2-q))/(a*d-b*c),
    (a*(z.2-q)-c*(z.1-p))/(a*d-b*c))
  have hr : Function.LeftInverse R T := by
    intro z
    ext <;> simp only [R,T] <;> field_simp <;> ring
  have ht : Function.RightInverse R T := by
    intro z
    ext <;> simp only [R,T] <;> field_simp <;> ring
  let L := LinearMap.toContinuousLinearMap
    (Matrix.toLin (Basis.finTwoProd ℝ) (Basis.finTwoProd ℝ) !![a,b;c,d])
  have der (z : ℝ × ℝ) (_ : z ∈ univ) : HasFDerivWithinAt T L univ z := by
    apply HasFDerivAt.hasFDerivWithinAt
    unfold T L
    rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
    have hx : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) z := hasFDerivAt_fst
    have hy : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) z := hasFDerivAt_snd
    convert HasFDerivAt.prodMk (𝕜 := ℝ)
      (((hx.const_mul a).add (hy.const_mul b)).add_const p)
      (((hx.const_mul c).add (hy.const_mul d)).add_const q)
      using 2
  have det : L.det = a*d-b*c := by
    simp only [L,LinearMap.det_toContinuousLinearMap,LinearMap.det_toLin,Matrix.det_fin_two_of]
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume
    MeasurableSet.univ der hr.injective.injOn
    (fun z => π⁻¹ * k * Real.exp (E z.1 z.2) * f ![z.1,z.2])
  rw [image_univ,ht.surjective.range_eq,setIntegral_univ,setIntegral_univ] at h
  rw [gaussian_test hs (row a b c d p q) f (hf.comp (row_measurable a b c d p q))
    ⟨C,fun z => hC _⟩,h]
  congr with z : 2
  simp only [smul_eq_mul,det,density,T,row,hE,mul_inv]
  rw [← hj]
  ring

end QSym.Distribution.Gaussian.Polar
