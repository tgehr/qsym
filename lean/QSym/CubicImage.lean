import QSym.IntervalImage
import QSym.Inverse

/-! Monotone cubic images of a uniform law.  Depress the cubic, then
choose an inverse on a certified interval.  Only the open interval is
used in the change of variables.  In particular the slope may vanish at
an endpoint, or at the stationary inflection of a translated cube. -/
noncomputable section
namespace QSym.Distribution.CubicImage
open Set MeasureTheory ImageDensity Convolution Real

inductive Shape where
  | cube | rising | middle | right | left

def sign : Shape → ℝ
  | .cube => 0
  | .rising => 1
  | _ => -1

def poly (k : Shape) (x : ℝ) := x^3 + 3 * sign k * x

/-- The outer inverse crosses from a trigonometric to a hyperbolic
formula at the second preimage of the critical value. -/
def outer (t : ℝ) :=
  if t < 1 then 2 * cos (arccos t / 3) else 2 * cosh (Functions.acoshR.value t / 3)

def root : Shape → ℝ → ℝ
  | .cube, y => Functions.cbrtR.value y
  | .rising, y => 2 * sinh (arsinh (y/2) / 3)
  | .middle, y => -2 * sin (arcsin (y/2) / 3)
  | .right, y => outer (y/2)
  | .left, y => -outer (-y/2)

def domain : Shape → ℝ → Prop
  | .middle, x => -1 ≤ x ∧ x ≤ 1
  | .right, x => 1 ≤ x
  | .left, x => x ≤ -1
  | _, _ => True

private theorem middle_anti : StrictAntiOn (poly .middle) (Icc (-1) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (by unfold poly; fun_prop)
  rw [interior_Icc]
  intro x hx
  have hd := ((hasDerivAt_id' x).pow 3).add ((hasDerivAt_id' x).const_mul (3 * sign .middle))
  unfold poly
  rw [hd.deriv]
  norm_num [sign]
  exact abs_lt.mpr ⟨by linarith [hx.1],hx.2⟩

private theorem outside {x y : ℝ} (h : x < y) (hx : 1 ≤ x ∨ y ≤ -1) :
    x^3 - 3*x < y^3 - 3*y := by
  have h' : 0 < x^2 + x*y + y^2 - 3 := by
    rcases hx with h₁ | h₁
    · nlinarith
    · nlinarith
  nlinarith only [mul_pos (sub_pos.mpr h) h']

private theorem increasing {k : Shape} (hk : k ≠ .middle) {x y : ℝ}
    (hx : domain k x) (hy : domain k y) (h : x < y) : poly k x < poly k y := by
  have hc : x^3 < y^3 := (show Odd 3 from ⟨1,rfl⟩).strictMono_pow h
  cases k with
  | middle => exact (hk rfl).elim
  | cube => simpa [poly, sign] using hc
  | rising => exact add_lt_add hc (mul_lt_mul_of_pos_left h (by norm_num [sign]))
  | right => unfold poly; simp only [sign]; linarith [outside h (.inl hx)]
  | left => unfold poly; simp only [sign]; linarith [outside h (.inr hy)]

private theorem right_root (x : ℝ) (hx : 1 ≤ x) : root .right (poly .right x) = x := by
  let y := poly .right x
  have h : -1 ≤ y / 2 := by
    rcases hx.eq_or_lt with e | l
    · norm_num [y, ← e, poly, sign]
    · unfold y poly; simp only [sign]; linarith [outside l (.inl le_rfl)]
  have eq : 1 ≤ root .right y ∧ poly .right (root .right y) = y := by
    simp only [root, outer, poly, sign]
    split
    next h' =>
      have m := cos_le_cos_of_nonneg_of_le_pi (x := arccos (y/2)/3) (y := π/3)
        (by linarith [arccos_nonneg (y/2)]) (by linarith [pi_pos])
        (by linarith [arccos_le_pi (y/2)])
      rw [cos_pi_div_three] at m
      have e := cos_three_mul (arccos (y/2)/3)
      rw [mul_div_cancel₀ _ (by norm_num : (3:ℝ) ≠ 0), cos_arccos h h'.le] at e
      constructor <;> linarith
    next h' =>
      have e := cosh_three_mul (Functions.acoshR.value (y/2)/3)
      rw [mul_div_cancel₀ _ (by norm_num : (3:ℝ) ≠ 0), Inverse.real_cosh_acosh _ (le_of_not_gt h')] at e
      constructor
      · linarith [one_le_cosh (Functions.acoshR.value (y/2)/3)]
      · linarith
  exact (show StrictMonoOn (poly .right) (Ici 1) from
    fun _ a _ b c => increasing (by intro h; cases h) a b c).injOn eq.1 hx eq.2

theorem invert (k : Shape) (x : ℝ) (hx : domain k x) : root k (poly k x) = x := by
  cases k with
  | cube => simpa [poly, root, sign] using FunctionOrder.cbrt_cube_input x
  | right => exact right_root _ hx
  | left =>
    have e : -poly .left x = poly .right (-x) := by simp [poly, sign]; ring
    simp only [root, e, neg_mul]
    exact (congrArg Neg.neg (right_root (-x) (by change x ≤ -1 at hx; linarith))).trans (neg_neg _)
  | rising =>
    let y := poly .rising x
    have eq : poly .rising (root .rising y) = y := by
      have e := sinh_three_mul (arsinh (y/2)/3)
      rw [mul_div_cancel₀ _ (by norm_num : (3:ℝ) ≠ 0), sinh_arsinh] at e
      unfold poly root
      simp only [sign]
      linarith
    exact (show StrictMono (poly .rising) from
      fun _ _ c => increasing (by intro h; cases h) trivial trivial c).injective eq
  | middle =>
    let y := poly .middle x
    have a : -1 ≤ y/2 := by
      have j := middle_anti.antitoneOn hx (right_mem_Icc.mpr (by norm_num)) hx.2
      change poly .middle 1 ≤ y at j
      norm_num [poly, sign] at j; linarith
    have b : y/2 ≤ 1 := by
      have j := middle_anti.antitoneOn (left_mem_Icc.mpr (by norm_num)) hx hx.1
      change y ≤ poly .middle (-1) at j
      norm_num [poly, sign] at j; linarith
    have hr : root .middle y ∈ Icc (-1) 1 := by
      have lo := neg_pi_div_two_le_arcsin (y/2)
      have hi := arcsin_le_pi_div_two (y/2)
      have l := sin_le_sin_of_le_of_le_pi_div_two (x := -(π/6)) (y := arcsin (y/2)/3)
        (by linarith [pi_pos]) (by linarith [pi_pos]) (by linarith)
      have r := sin_le_sin_of_le_of_le_pi_div_two (x := arcsin (y/2)/3) (y := π/6)
        (by linarith [pi_pos]) (by linarith [pi_pos]) (by linarith)
      rw [sin_neg, sin_pi_div_six] at l
      rw [sin_pi_div_six] at r
      unfold root
      constructor <;> linarith
    refine middle_anti.injOn hr hx ?_
    change poly .middle (root .middle y) = y
    have e := sin_three_mul (arcsin (y/2)/3)
    rw [mul_div_cancel₀ _ (by norm_num : (3:ℝ) ≠ 0), sin_arcsin a b] at e
    unfold poly root
    simp only [sign]
    linarith

structure Sheet where
  shape : Shape
  l : ℝ
  h : ℝ
  center : ℝ
  scale : ℝ
  gain : ℝ
  offset : ℝ

namespace Sheet
variable (p : Sheet)

def coord (x : ℝ) := (x - p.center) / p.scale
def f (x : ℝ) := p.gain * poly p.shape (p.coord x) + p.offset
def inv (y : ℝ) := p.center + p.scale * root p.shape ((y-p.offset)/p.gain)
def slope (x : ℝ) := 3 * p.gain / p.scale * (p.coord x ^ 2 + sign p.shape)
def lo := min (p.f p.l) (p.f p.h)
def hi := max (p.f p.l) (p.f p.h)
def pdf (y : ℝ) :=
  if p.lo < y ∧ y < p.hi then 1 / ((p.h-p.l) * |p.slope (p.inv y)|) else 0

def Valid := p.l < p.h ∧ 0 < p.scale ∧ p.gain ≠ 0 ∧
  domain p.shape (p.coord p.l) ∧ domain p.shape (p.coord p.h)

/-- Compare endpoints before scaling. This avoids dividing a critical
point by its own square root when certifying an interval split. -/
def contains (k : Shape) (o s x : ℝ) : Prop :=
  match k with
  | .middle => o - s ≤ x ∧ x ≤ o + s
  | .right => o + s ≤ x
  | .left => x ≤ o - s
  | _ => True

theorem scaledValid (k : Shape) (l h o d a m : ℝ)
    (hl : l < h) (hd : 0 < d) (ha : a ≠ 0)
    (left : contains k o (√d) l) (right : contains k o (√d) h) :
    (mk k l h o (√d) (a*d*√d) m).Valid := by
  have hs := Real.sqrt_pos.2 hd
  have inside (x : ℝ) (hx : contains k o (√d) x) :
      domain k ((x-o)/√d) := by
    cases k <;> simp [contains, domain, le_div_iff₀ hs, div_le_iff₀ hs] at hx ⊢
    · constructor <;> linarith
    · linarith
    · linarith
  exact ⟨hl, hs, mul_ne_zero (mul_ne_zero ha hd.ne') hs.ne', inside l left, inside h right⟩

/-- Check the rational depressed polynomial against the original source.
Only its inverse and the sheet boundaries require the square root. -/
theorem scaledPoint (k : Shape) (o d a m x : ℝ) (hd : 0 < d)
    {v : Option (D ℝ)} (h : v = some (.dirac (a*((x-o)^3 + 3*sign k*d*(x-o)) + m))) :
    v = some (.dirac (a*d*√d * poly k ((x-o)/√d) + m)) := by
  have hs := (Real.sqrt_pos.2 hd).ne'
  have e : a*d*√d * poly k ((x-o)/√d) = a*((x-o)^3 + 3*sign k*d*(x-o)) := by
    unfold poly
    rw [mul_add, div_pow, ← mul_assoc, mul_div_assoc', show (√d)^3 = d*√d from
      (pow_succ _ 2).trans (congrArg (· * √d) (Real.sq_sqrt hd.le))]
    field_simp
    ring
  rw [e]
  exact h

#qsym_check_axioms scaledValid
#qsym_check_axioms scaledPoint

variable {p} (v : p.Valid)

theorem derivative (p : Sheet) (x : ℝ) : HasDerivAt p.f (p.slope x) x := by
  have d : HasDerivAt p.coord (1 / p.scale) x :=
    ((hasDerivAt_id' x).sub_const p.center).div_const p.scale
  refine ((((d.pow 3).add (d.const_mul (3 * sign p.shape))).const_mul p.gain).add_const
    p.offset).congr_deriv ?_
  unfold slope
  norm_num
  ring

include v

theorem coord_lt : StrictMono p.coord := fun _ _ h =>
  div_lt_div_of_pos_right (sub_lt_sub_right h _) v.2.1

theorem inside {x : ℝ} (hx : x ∈ Icc p.l p.h) : domain p.shape (p.coord x) := by
  have l := (coord_lt v).monotone hx.1
  have h := (coord_lt v).monotone hx.2
  have a := v.2.2.2.1
  have b := v.2.2.2.2
  cases k : p.shape <;> rw [k] at a b <;> simp only [domain] at a b ⊢ <;> first
    | trivial
    | exact a.trans l
    | exact h.trans b
    | exact ⟨a.1.trans l,h.trans b.2⟩

theorem leftInv {x : ℝ} (hx : x ∈ Icc p.l p.h) : p.inv (p.f x) = x := by
  rw [inv, f, add_sub_cancel_right, mul_div_cancel_left₀ _ v.2.2.1, invert _ _ (inside v hx),
    coord, mul_div_cancel₀ _ v.2.1.ne']
  ring

theorem oriented : StrictMonoOn p.f (Icc p.l p.h) ∨ StrictAntiOn p.f (Icc p.l p.h) := by
  have step : StrictMonoOn (fun x => poly p.shape (p.coord x)) (Icc p.l p.h) ∨
      StrictAntiOn (fun x => poly p.shape (p.coord x)) (Icc p.l p.h) := by
    by_cases e : p.shape = .middle
    · right
      intro x hx y hy h
      have a := inside v hx
      have b := inside v hy
      rw [e] at a b ⊢
      exact middle_anti a b (coord_lt v h)
    · exact .inl (fun _ hx _ hy h => increasing e (inside v hx) (inside v hy) (coord_lt v h))
  rcases step with h | h <;> rcases lt_or_gt_of_ne v.2.2.1 with a | a
  · exact .inr (fun _ x _ y z => add_lt_add_right (mul_lt_mul_of_neg_left (h x y z) a) _)
  · exact .inl (fun _ x _ y z => add_lt_add_right (mul_lt_mul_of_pos_left (h x y z) a) _)
  · exact .inl (fun _ x _ y z => add_lt_add_right (mul_lt_mul_of_neg_left (h x y z) a) _)
  · exact .inr (fun _ x _ y z => add_lt_add_right (mul_lt_mul_of_pos_left (h x y z) a) _)

theorem image : p.f '' Ioo p.l p.h = Ioo p.lo p.hi := by
  have cont : ContinuousOn p.f (Icc p.l p.h) := fun _ _ =>
    (derivative p _).continuousAt.continuousWithinAt
  rcases oriented v with h | h
  · have e := (h (left_mem_Icc.mpr v.1.le) (right_mem_Icc.mpr v.1.le) v.1).le
    rw [lo, hi, min_eq_left e, max_eq_right e]
    exact Subset.antisymm h.image_Ioo_subset (intermediate_value_Ioo v.1.le cont)
  · have e := (h (left_mem_Icc.mpr v.1.le) (right_mem_Icc.mpr v.1.le) v.1).le
    rw [lo, hi, min_eq_right e, max_eq_left e]
    exact Subset.antisymm h.image_Ioo_subset (intermediate_value_Ioo' v.1.le cont)

theorem regular {x : ℝ} (hx : x ∈ Ioo p.l p.h) (hn : x ≠ p.center) : p.slope x ≠ 0 := by
  have a := v.2.2.2.1
  have b := v.2.2.2.2
  have l := coord_lt v hx.1
  have h := coord_lt v hx.2
  refine mul_ne_zero (div_ne_zero (mul_ne_zero (by norm_num) v.2.2.1) v.2.1.ne') ?_
  cases k : p.shape <;> rw [k] at a b <;> simp only [domain, sign] at a b ⊢
  · rw [add_zero]; exact pow_ne_zero 2 (div_ne_zero (sub_ne_zero.mpr hn) v.2.1.ne')
  · positivity
  · have lt := a.1.trans_lt l
    have gt := h.trans_le b.2
    nlinarith [mul_pos (sub_pos.mpr lt) (sub_pos.mpr gt)]
  · nlinarith
  · nlinarith

/-- The change of variables is applied to a source weight that agrees
with the box almost everywhere.  Its value at a stationary point is
chosen by the Jacobian, so no partial inverse is assumed there. -/
theorem transport : Transport (Uniform.pdf p.l p.h) p.f p.pdf := by
  classical
  let w := (Ioo p.l p.h).indicator fun x => |p.slope x| * p.pdf (p.f x)
  have t : Transport w p.f p.pdf := by
    refine branch (d := p.slope) measurableSet_Ioo measurableSet_Ioo ?_
      (fun x _ => p.derivative x) (image v) (Filter.Eventually.of_forall ?_) ?_ ?_
    · intro x hx y hy eq
      rw [← leftInv v (Ioo_subset_Icc_self hx), eq, leftInv v (Ioo_subset_Icc_self hy)]
    · exact fun x h => indicator_of_not_mem h _
    · exact fun y h => if_neg (fun hy => h hy)
    · intro x h; rw [show w x = |p.slope x| * p.pdf (p.f x) from indicator_of_mem h _]
  have e : Uniform.pdf p.l p.h =ᵐ[volume] w := by
    filter_upwards [show ∀ᵐ x : ℝ, x ≠ p.l by simp [ae_iff],
      show ∀ᵐ x : ℝ, x ≠ p.h by simp [ae_iff], show ∀ᵐ x : ℝ, x ≠ p.center by simp [ae_iff]]
      with x a b c
    by_cases hx : x ∈ Ioo p.l p.h
    · have h : p.f x ∈ Ioo p.lo p.hi := (image v) ▸ mem_image_of_mem p.f hx
      rw [Uniform.pdf, indicator_of_mem (Ioo_subset_Icc_self hx), show w x =
          |p.slope x| * p.pdf (p.f x) from indicator_of_mem hx _, pdf, if_pos (mem_Ioo.mp h),
          leftInv v (Ioo_subset_Icc_self hx)]
      have nz := abs_ne_zero.mpr (regular v hx c)
      have pw := (sub_pos.mpr v.1).ne'
      field_simp
    · have h : x ∉ Icc p.l p.h := fun H =>
        hx ⟨lt_of_le_of_ne H.1 a.symm,lt_of_le_of_ne H.2 b⟩
      rw [Uniform.pdf, indicator_of_not_mem h _]
      exact (show w x = 0 from indicator_of_not_mem hx _).symm
  intro u
  rw [← t u]
  have eq := e.mul (Filter.EventuallyEq.rfl (f := fun x => u (p.f x)))
  unfold pair partialIntegral
  simp only [Value.Defined, Option.some.injEq, exists_eq', true_and, forall_const, Option.getD_some]
  rw [integrable_congr eq, integral_congr_ae eq]


theorem unit : massValue (law p.pdf) = some 1 :=
  (transport v).unit (Uniform.mass_one v.1)

variable {w : ℝ → Option ℝ} {k : ℝ → Option (D ℝ)}

theorem report (hw : ∀ x, w x = some (Uniform.pdf p.l p.h x))
    (hk : ∀ x, k x = some (.dirac (p.f x))) :
    TotalEq (GraphFibre.realBindValue (weightValue (some w) lebesgueValue) (some k)) (law p.pdf) :=
  ImageDensity.map (weights hw) (transport v) hk

#qsym_check_axioms report
#qsym_check_axioms unit

def cdf (q : Sheet) (t : ℝ) :=
  if t ≤ q.lo then 0 else if q.hi ≤ t then 1 else
    (q.h-q.l)⁻¹ * (if q.f q.l < q.f q.h then q.inv t-q.l else q.h-q.inv t)

omit v in
private theorem cut (t a b : ℝ) (e : ∀ x, x ∈ Icc p.l p.h ∧ p.f x ≤ t ↔ x ∈ Icc a b) :
    pair (Uniform.pdf p.l p.h) (fun x => if p.f x ≤ t then 1 else 0) =
      some (max (b-a) 0 * (p.h-p.l)⁻¹) := by
  have eq : (fun x => Uniform.pdf p.l p.h x * if p.f x ≤ t then 1 else 0) =
      (Icc a b).indicator (fun _ => (p.h-p.l)⁻¹) := by
    funext x
    simp only [Uniform.pdf, indicator, ← e]
    split_ifs <;> simp <;> tauto
  unfold pair
  simp_rw [congrFun eq]
  rw [partial_of_integrable ((integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const.mpr (.inr measure_Icc_lt_top))), integral_indicator measurableSet_Icc,
    setIntegral_const, volume_real_Icc, smul_eq_mul]


private theorem ray (t : ℝ) :
    pair (Uniform.pdf p.l p.h) (fun x => if p.f x ≤ t then 1 else 0) = some (p.cdf t) := by
  have l := left_mem_Icc.mpr v.1.le
  have h := right_mem_Icc.mpr v.1.le
  have range (x : ℝ) (hx : x ∈ Icc p.l p.h) : p.lo ≤ p.f x ∧ p.f x ≤ p.hi := by
    rcases oriented v with o | o
    · exact ⟨min_le_of_left_le (o.monotoneOn l hx hx.1),
        le_max_of_le_right (o.monotoneOn hx h hx.2)⟩
    · exact ⟨min_le_of_right_le (o.antitoneOn hx h hx.2),
        le_max_of_le_left (o.antitoneOn l hx hx.1)⟩
  have sep : p.lo < p.hi := by
    rcases oriented v with o | o
    · exact lt_of_le_of_lt (min_le_left _ _) ((o l h v.1).trans_le (le_max_right _ _))
    · exact lt_of_le_of_lt (min_le_right _ _) ((o l h v.1).trans_le (le_max_left _ _))
  by_cases below : t < p.lo
  · refine (cut t 1 0 ?_).trans ?_
    · intro x
      exact iff_of_false (fun E => below.not_le ((range x E.1).1.trans E.2))
        (fun E => one_pos.not_le (E.1.trans E.2))
    · simp [cdf, below.le]
  by_cases above : p.hi ≤ t
  · refine (cut t p.l p.h ?_).trans ?_
    · exact fun x => ⟨And.left, fun hx => ⟨hx, (range x hx).2.trans above⟩⟩
    · rw [cdf, if_neg (sep.trans_le above).not_le, if_pos above, max_eq_left (sub_nonneg.mpr v.1.le),
        mul_inv_cancel₀ (sub_pos.mpr v.1).ne']
  have cont : ContinuousOn p.f (Icc p.l p.h) := fun _ _ =>
    (derivative p _).continuousAt.continuousWithinAt
  rcases oriented v with o | o
  · have up := o l h v.1
    have bounds : t ∈ Icc (p.f p.l) (p.f p.h) := by
      simpa [lo,hi,min_eq_left up.le,max_eq_right up.le] using
        (show t ∈ Icc p.lo p.hi from ⟨le_of_not_gt below,(not_le.mp above).le⟩)
    obtain ⟨z,hz,rfl⟩ := intermediate_value_Icc v.1.le cont bounds
    refine (cut _ p.l z ?_).trans ?_
    · exact fun x => ⟨fun H => ⟨H.1.1,(o.le_iff_le H.1 hz).mp H.2⟩, fun H =>
        ⟨⟨H.1,H.2.trans hz.2⟩,o.monotoneOn ⟨H.1,H.2.trans hz.2⟩ hz H.2⟩⟩
    · rw [cdf, if_neg above, if_pos up, leftInv v hz, max_eq_left (sub_nonneg.mpr hz.1),
        lo,min_eq_left up.le]
      split_ifs with e
      · simp [((o.le_iff_le hz l).mp e).antisymm hz.1]
      · rw [mul_comm]
  · have dn := o l h v.1
    have bounds : t ∈ Icc (p.f p.h) (p.f p.l) := by
      simpa [lo,hi,min_eq_right dn.le,max_eq_left dn.le] using
        (show t ∈ Icc p.lo p.hi from ⟨le_of_not_gt below,(not_le.mp above).le⟩)
    obtain ⟨z,hz,rfl⟩ := intermediate_value_Icc' v.1.le cont bounds
    refine (cut _ z p.h ?_).trans ?_
    · exact fun x => ⟨fun H => ⟨le_of_not_gt (fun e => (o H.1 hz e).not_le H.2), H.1.2⟩, fun H =>
        ⟨⟨hz.1.trans H.1,H.2⟩,o.antitoneOn hz ⟨hz.1.trans H.1,H.2⟩ H.1⟩⟩
    · rw [cdf, if_neg above, if_neg dn.le.not_lt, leftInv v hz, max_eq_left (sub_nonneg.mpr hz.2),
        lo,min_eq_right dn.le]
      split_ifs with e
      · have eq := hz.2.antisymm (le_of_not_gt (fun f => (o hz h f).not_le e))
        simp [eq]
      · rw [mul_comm]

theorem cumulative (hw : ∀ x, w x = some (Uniform.pdf p.l p.h x))
    (hk : ∀ x, k x = some (.dirac (p.f x))) (t : ℝ) :
    RawIntegral (GraphFibre.realBindValue (weightValue (some w) lebesgueValue) (some k))
      (fun x => if x ≤ t then 1 else 0) (p.cdf t) := by
  let u := fun x : ℝ => if x ≤ t then (1:ℝ) else 0
  exact (report v hw hk u).trans ((transport v u).symm.trans (ray v t))

#qsym_check_axioms cumulative
theorem chart : ImageDensity.Chart p.l p.h p.f p.pdf p.cdf :=
  ImageDensity.Chart.of_transport v.1
    (continuous_iff_continuousAt.mpr fun x => (p.derivative x).continuousAt).measurable (transport v) (ray v)
#qsym_check_axioms chart
end Sheet
end QSym.Distribution.CubicImage
