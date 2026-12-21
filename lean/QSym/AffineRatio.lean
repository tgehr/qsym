import QSym.GaussianAffine

/-! A terminal ratio of two independent continuous coordinates. A checked
division fails on the axis where the denominator vanishes. The failure is
kept through evaluation of the inner kernel and then discarded only by
almost-everywhere equality. Fubini is used on bounded measurable tests. -/

noncomputable section
namespace QSym.Distribution.AffineRatio
open MeasureTheory Set Convolution Filter

private theorem away : ∀ᵐ y : ℝ, y ≠ 0 := by
  rw [ae_iff]
  simp

variable {p q r : ℝ → ℝ} {a b : ℝ}

def fibre (p q : ℝ → ℝ) (a b y z : ℝ) :=
  q y * (|y/a| * p ((y/a)*(z-b)))

/-- Inverse image of an affine coordinate, including the absolute Jacobian. -/
private theorem axis (p f : ℝ → ℝ) (b t : ℝ) (ht : t ≠ 0) :
    (∫ x, p x * f (t⁻¹*x+b)) = ∫ z, |t| * p (t*(z-b)) * f z := by
  rw [← integral_add_right_eq_self (fun z => |t| * p (t*(z-b)) * f z) b]
  have h := Measure.integral_comp_inv_mul_left (fun z => p (t*z) * f (z+b)) t
  simp only [mul_inv_cancel_left₀ ht, smul_eq_mul] at h
  simp only [add_sub_cancel_right, mul_assoc, integral_const_mul]
  exact h

theorem integrable (ha : a ≠ 0) (hp : Integrable p) (hq : Integrable q)
    (mp : Measurable p) (mq : Measurable q) :
    Integrable (Function.uncurry (fibre p q a b)) (volume.prod volume) := by
  have mg : Measurable (Function.uncurry (fibre p q a b)) := by
    unfold Function.uncurry fibre
    fun_prop
  refine (integrable_prod_iff mg.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · filter_upwards [away] with y hy
    exact (((hp.comp_mul_left' (div_ne_zero hy ha)).comp_sub_right b).const_mul |y/a|).const_mul (q y)
  · refine (hq.norm.mul_const (∫ x, ‖p x‖)).congr ?_
    filter_upwards [away] with y hy
    have h := axis (fun x => ‖p x‖) (fun _ => 1) b (y/a) (div_ne_zero hy ha)
    simp only [mul_one, integral_const_mul] at h
    simp only [Function.uncurry, fibre, norm_mul, Real.norm_eq_abs, abs_abs, integral_const_mul]
    simpa only [Real.norm_eq_abs] using congrArg (fun v => |q y| * v) h

theorem mass (ha : a ≠ 0) (hp : Integrable p) (hq : Integrable q)
    (mp : Measurable p) (mq : Measurable q) (ip : (∫ x, p x) = 1) (iq : (∫ y, q y) = 1)
    (e : ∀ z, (∫ y, fibre p q a b y z) = r z) : massValue (law r) = some 1 := by
  have hi := integrable (b := b) ha hp hq mp mq
  have hr : Integrable r := hi.integral_prod_right.congr (Eventually.of_forall e)
  change partialIntegral volume (fun x => some (r x * 1)) = _
  simp only [mul_one]
  rw [partial_of_integrable hr]
  congr 1
  simp_rw [← e]
  rw [← integral_integral_swap (f := fibre p q a b) hi, ← iq]
  apply integral_congr_ae
  filter_upwards [away] with y hy
  have h := axis p (fun _ => 1) b (y/a) (div_ne_zero hy ha)
  simp only [mul_one, ip] at h
  simp only [fibre, integral_const_mul, ← h, mul_one]

private theorem bounded {α : Type} [MeasurableSpace α] {μ : Measure α} {w f : α → ℝ}
    (hw : Integrable w μ) (hf : Measurable f) (hb : ∃ C, ∀ x, ‖f x‖ ≤ C) :
    Integrable (fun x => w x * f x) μ :=
  (hw.bdd_mul hf.aestronglyMeasurable hb).congr (Eventually.of_forall fun _ => mul_comm _ _)

private theorem draw {α : Type} (p : ℝ → ℝ) (k : ℝ → Option (D α)) (f : α → ℝ) :
    ((bindValue (law p) (some k)).bind fun d => integrate d (fun z => some (f z))) =
      partialIntegral volume (fun x => Value.mul (some (p x))
        ((k x).bind fun d => integrate d (fun z => some (f z)))) :=
  integrate_bind (.density (fun x => some (p x)) some) k (fun z => some (f z))

theorem report (p q : ℝ → ℝ) (a b : ℝ) (ha : a ≠ 0)
    (hp : Integrable p) (hq : Integrable q) (mp : Measurable p) (mq : Measurable q)
    (e : ∀ z, (∫ y, fibre p q a b y z) = r z)
    {w : ℝ → Option ℝ} {t : ℝ → ℝ → Option ℝ} {s : ℝ → ℝ → Option (D (D ℝ))}
    (hw : ∀ x, w x = some (p x)) (ht : ∀ x y, t x y = some (q y))
    (hs : ∀ x y, s x y = some (.dirac (if y = 0 then .zero else .dirac ((y/a)⁻¹*x+b)))) :
    MarkedBoundedEq (bindValue (weightValue (some w) lebesgueValue) (some fun x =>
      bindValue (weightValue (some (t x)) lebesgueValue) (some (s x)))) (withFailure (law r) 0) := by
  intro f hf hb
  let g (z : ℝ) := f (.dirac z)
  let h (x y : ℝ) := p x * q y * g ((y/a)⁻¹*x+b)
  let k (y z : ℝ) := fibre p q a b y z * g z
  obtain ⟨C,hC⟩ := hb
  have hi : Integrable (Function.uncurry h) (volume.prod volume) := by
    exact bounded (hp.mul_prod hq)
      (hf.comp (show Measurable (fun v : ℝ × ℝ => (v.2/a)⁻¹*v.1+b) by fun_prop))
      ⟨C, fun _ => hC _⟩
  have hg := integrable (b := b) ha hp hq mp mq
  have hr : Integrable r := hg.integral_prod_right.congr (Eventually.of_forall e)
  have hk : Integrable (Function.uncurry k) (volume.prod volume) :=
    bounded hg (hf.comp measurable_snd) ⟨C, fun _ => hC _⟩
  have inner (x : ℝ) : ((bindValue (law q) (some (s x))).bind fun d =>
      integrate d (fun u => some (f u))) = some (∫ y, q y * g ((y/a)⁻¹*x+b)) := by
    rw [draw]
    simp_rw [hs]
    let v (y : ℝ) := q y * f (if y = 0 then .zero else .dirac ((y/a)⁻¹*x+b))
    have eq : (fun y => q y * g ((y/a)⁻¹*x+b)) =ᵐ[volume] v := by
      filter_upwards [away] with y hy
      simp only [g, v, if_neg hy]
    have hv : Integrable v := (bounded hq
      (hf.comp (show Measurable (fun y : ℝ => (y/a)⁻¹*x+b) by fun_prop))
      ⟨C,fun _ => hC _⟩).congr eq
    rw [integral_congr_ae eq]
    exact partial_of_integrable hv
  simp_rw [weight_law hw, fun x => weight_law (ht x)]
  rw [Marks.with_failure_zero, draw]
  simp_rw [inner]
  change partialIntegral volume (fun x => some (p x * ∫ y, q y * g ((y/a)⁻¹*x+b))) =
    partialIntegral volume (fun z => some (r z * g z))
  have row (x : ℝ) : p x * (∫ y, q y * g ((y/a)⁻¹*x+b)) = ∫ y, h x y := by
    simp only [h, mul_assoc, integral_const_mul]
  simp_rw [row]
  rw [partial_of_integrable (u := fun x => ∫ y, h x y) hi.integral_prod_left,
    partial_of_integrable (bounded hr hf ⟨C,hC⟩), integral_integral_swap (f := h) hi]
  have swap : (∫ y, ∫ x, h x y) = ∫ y, ∫ z, k y z := by
    apply integral_congr_ae
    filter_upwards [away] with y hy
    simp_rw [h, mul_comm (p _) (q y)]
    simp only [k, fibre, mul_assoc, integral_const_mul]
    simpa only [mul_assoc, integral_const_mul] using
      congrArg (fun u => q y * u) (axis p g b (y/a) (div_ne_zero hy ha))
  rw [swap, integral_integral_swap (f := k) hk]
  simp only [k, g, integral_mul_const, e]


/-- If the denominator is sampled first, the exceptional axis is an
entire outer row. Its inner integral still has to exist. -/
theorem reportReverse (p q : ℝ → ℝ) (a b : ℝ) (ha : a ≠ 0)
    (hp : Integrable p) (hq : Integrable q) (mp : Measurable p) (mq : Measurable q)
    (e : ∀ z, (∫ y, fibre p q a b y z) = r z)
    {w : ℝ → Option ℝ} {t : ℝ → ℝ → Option ℝ} {s : ℝ → ℝ → Option (D (D ℝ))}
    (hw : ∀ y, w y = some (q y)) (ht : ∀ y x, t y x = some (p x))
    (hs : ∀ y x, s y x = some (.dirac (if y = 0 then .zero else .dirac ((y/a)⁻¹*x+b)))) :
    MarkedBoundedEq (bindValue (weightValue (some w) lebesgueValue) (some fun y =>
      bindValue (weightValue (some (t y)) lebesgueValue) (some (s y)))) (withFailure (law r) 0) := by
  intro f hf hb
  let g (z : ℝ) := f (.dirac z)
  let k (y z : ℝ) := fibre p q a b y z * g z
  let v (y x : ℝ) := p x * f (if y = 0 then .zero else .dirac ((y/a)⁻¹*x+b))
  obtain ⟨C,hC⟩ := hb
  have hg := integrable (b := b) ha hp hq mp mq
  have hr : Integrable r := hg.integral_prod_right.congr (Eventually.of_forall e)
  have hk : Integrable (Function.uncurry k) (volume.prod volume) :=
    bounded hg (hf.comp measurable_snd) ⟨C, fun _ => hC _⟩
  have inner (y : ℝ) : ((bindValue (law p) (some (s y))).bind fun d =>
      integrate d (fun u => some (f u))) = some (∫ x, v y x) := by
    rw [draw]
    simp_rw [hs]
    refine partial_of_integrable (u := v y) ?_
    by_cases hy : y = 0
    · simp only [v, if_pos hy]
      exact hp.mul_const _
    simp only [v, if_neg hy]
    exact bounded hp (hf.comp (show Measurable (fun x : ℝ => (y/a)⁻¹*x+b) by fun_prop))
      ⟨C,fun _ => hC _⟩
  have row : (fun y => q y * ∫ x, v y x) =ᵐ[volume] (fun y => ∫ z, k y z) := by
    filter_upwards [away] with y hy
    simp only [v, if_neg hy, k, fibre, g, mul_assoc, integral_const_mul]
    simpa only [g, mul_assoc, integral_const_mul] using
      congrArg (fun u => q y * u) (axis p g b (y/a) (div_ne_zero hy ha))
  have hi : Integrable (fun y => q y * ∫ x, v y x) := hk.integral_prod_left.congr row.symm
  simp_rw [weight_law hw, fun y => weight_law (ht y)]
  rw [Marks.with_failure_zero, draw]
  simp_rw [inner]
  change partialIntegral volume (fun y => some (q y * ∫ x, v y x)) =
    partialIntegral volume (fun z => some (r z * g z))
  rw [partial_of_integrable hi, partial_of_integrable (bounded hr hf ⟨C,hC⟩),
    integral_congr_ae row, integral_integral_swap (f := k) hk]
  simp only [k, g, integral_mul_const, e]

private theorem both {h : ℝ → ℝ} (hi : Integrable h) :
    (∫ y, h y + h (-y)) = 2 * ∫ y, h y := by
  rw [integral_add hi hi.comp_neg, integral_neg_eq_self, two_mul]

private theorem gaussianArea {c : ℝ} (hc : 0 < c) :
    (∫ y : ℝ, |y| * Real.exp (-c * y^2)) = c⁻¹ := by
  let h := (Ioi (0 : ℝ)).indicator (fun y => y * Real.exp (-c * y^2))
  have area : (∫ y, h y) = (2*c)⁻¹ := by
    unfold h
    rw [integral_indicator measurableSet_Ioi, ← Complex.ofReal_inj, ← integral_complex_ofReal]
    simpa using integral_mul_cexp_neg_mul_sq (b := (c : ℂ)) (by simpa)
  have eq (y : ℝ) : |y| * Real.exp (-c * y^2) = h y + h (-y) := by
    rcases lt_trichotomy y 0 with hy|hy|hy
    · simp [h, hy, not_lt.mpr hy.le, abs_of_neg hy]
    · simp [h, hy]
    · simp [h, hy, not_lt.mpr hy.le, abs_of_pos hy]
  simp_rw [eq]
  rw [both (h := h) ((integrable_mul_exp_neg_mul_sq hc).indicator measurableSet_Ioi), area]
  field_simp

def cauchy (b d z : ℝ) := Real.sqrt d * ((z-b)^2+d)⁻¹ * Real.pi⁻¹

theorem gaussian (v w a b d : ℝ) (hv : 0 < v) (hw : 0 < w) (ha : a ≠ 0)
    (hd : d = a^2*v/w) (z : ℝ) :
    (∫ y, fibre (Gaussian.pdf 0 v) (Gaussian.pdf 0 w) a b y z) = cauchy b d z := by
  subst d
  let c := (2*w)⁻¹ + (2*v)⁻¹*((z-b)/a)^2
  let t := (√(2*Real.pi*w))⁻¹ * |a|⁻¹ * (√(2*Real.pi*v))⁻¹
  have hc : 0 < c := by unfold c; positivity
  have eq (y : ℝ) : fibre (Gaussian.pdf 0 v) (Gaussian.pdf 0 w) a b y z =
      t * (|y| * Real.exp (-c * y^2)) := by
    unfold fibre Gaussian.pdf t c
    rw [abs_div, sub_zero, sub_zero, show -((2*w)⁻¹ + (2*v)⁻¹*((z-b)/a)^2) * y^2 =
      -(2*w)⁻¹ * y^2 + -(2*v)⁻¹*(y/a*(z-b))^2 by ring, Real.exp_add]
    ring
  simp_rw [eq]
  rw [integral_const_mul, gaussianArea hc]
  unfold cauchy t
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  simp (disch := positivity) only [mul_pow, inv_pow, Real.sq_sqrt, sq_abs]
  unfold c
  have hp := Real.pi_pos
  have he : 0 < (z-b)^2 + a^2*v/w := by positivity
  field_simp
  ring

theorem gaussianMass (v w a b d : ℝ) (hv : 0 < v) (hw : 0 < w) (ha : a ≠ 0)
    (hd : d = a^2*v/w) : massValue (law (cauchy b d)) = some 1 :=
  mass ha (Gaussian.integrable 0 hv) (Gaussian.integrable 0 hw)
    (by unfold Gaussian.pdf; fun_prop) (by unfold Gaussian.pdf; fun_prop)
    (Gaussian.integral _ hv) (Gaussian.integral _ hw) (gaussian v w a b d hv hw ha hd)

private theorem intervalArea (h : ℝ) (hh : 0 ≤ h) :
    (∫ y : ℝ, if |y| ≤ h then |y| else 0) = h^2 := by
  let g := (Icc 0 h).indicator (fun y => y)
  have hi : Integrable g := (integrable_indicator_iff measurableSet_Icc).mpr
    continuous_id.integrableOn_Icc
  have eq (y : ℝ) : (if |y| ≤ h then |y| else 0) = g y + g (-y) := by
    rcases lt_trichotomy y 0 with hy|hy|hy
    · simp [g, Set.indicator, abs_of_neg hy, not_le.mpr hy, hy.le]
    · simp [g, Set.indicator, hy]
    · simp [g, Set.indicator, abs_of_pos hy, not_le.mpr hy, hy.le]
  simp_rw [eq]
  rw [both hi]
  unfold g
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hh, integral_id]
  ring

private theorem boxArea (v w a b z h : ℝ) (ha : a ≠ 0) (hh : 0 ≤ h)
    (key : ∀ y : ℝ, (|y| ≤ w ∧ |y| *|z-b| ≤ v*|a|) ↔ |y| ≤ h) :
    (∫ y, fibre (Uniform.pdf (-v) v) (Uniform.pdf (-w) w) a b y z) =
      ((w- -w)⁻¹ * |a|⁻¹ * (v- -v)⁻¹) * h^2 := by
  have eq (y : ℝ) : fibre (Uniform.pdf (-v) v) (Uniform.pdf (-w) w) a b y z =
      ((w- -w)⁻¹ * |a|⁻¹ * (v- -v)⁻¹) * (if |y| ≤ h then |y| else 0) := by
    unfold fibre Uniform.pdf
    have arg : (y/a)*(z-b) ∈ Icc (-v) v ↔ |y| *|z-b| ≤ v*|a| := by
      rw [mem_Icc, ← abs_le, abs_mul, abs_div, div_mul_eq_mul_div, div_le_iff₀ (abs_pos.mpr ha)]
    have bound : y ∈ Icc (-w) w ↔ |y| ≤ w := by rw [mem_Icc, ← abs_le]
    simp only [Set.indicator, arg, bound, ← key y, abs_div]
    by_cases i : |y| ≤ w <;> by_cases j : |y| * |z-b| ≤ v*|a| <;> simp [i,j]
    ring
  simp_rw [eq]
  rw [integral_const_mul, intervalArea h hh]

def symmetric (b d z : ℝ) :=
  if |z-b| ≤ d then (4*d)⁻¹ else ((z-b)^2)⁻¹ * (d/4)

theorem uniform (v w a b d : ℝ) (hv : 0 < v) (hw : 0 < w) (ha : a ≠ 0)
    (hd : d = |a| *v/w) (z : ℝ) :
    (∫ y, fibre (Uniform.pdf (-v) v) (Uniform.pdf (-w) w) a b y z) = symmetric b d z := by
  have hpos := abs_pos.mpr ha
  unfold symmetric
  split_ifs with h
  · rw [boxArea v w a b z w ha hw.le]
    · subst d
      simp only [sub_neg_eq_add, ← two_mul]
      field_simp; ring
    intro y
    refine ⟨And.left, fun hy => ⟨hy, ?_⟩⟩
    calc
      _ ≤ w*d := mul_le_mul hy h (abs_nonneg _) hw.le
      _ = v*|a| := by rw [hd]; field_simp; ring
  · have hd' : 0 < d := by rw [hd]; positivity
    have hn := hd'.trans (lt_of_not_ge h)
    rw [boxArea v w a b z (v*|a|/|z-b|) ha (by positivity)]
    · rw [div_pow, sq_abs (z-b), hd]
      simp only [sub_neg_eq_add, ← two_mul]
      have := abs_pos.mp hn; field_simp; ring
    have hs : v*|a|/|z-b| ≤ w := by
      rw [div_le_iff₀ hn]
      rw [hd, not_le, div_lt_iff₀ hw] at h
      simpa only [mul_comm] using h.le
    intro y
    rw [le_div_iff₀ hn]
    exact ⟨And.right, fun ht => ⟨le_trans ((le_div_iff₀ hn).mpr ht) hs, ht⟩⟩

private theorem uniformIntegral {v : ℝ} (hv : 0 < v) : (∫ y, Uniform.pdf (-v) v y) = 1 := by
  have h := Uniform.mass_one (neg_lt_self hv)
  change partialIntegral volume (fun y => some (Uniform.pdf (-v) v y * 1)) = some 1 at h
  simp only [mul_one, partial_of_integrable (Uniform.integrable _ _), Option.some.injEq] at h
  exact h

theorem uniformMass (v w a b d : ℝ) (hv : 0 < v) (hw : 0 < w) (ha : a ≠ 0)
    (hd : d = |a| *v/w) : massValue (law (symmetric b d)) = some 1 :=
  mass ha (Uniform.integrable _ _) (Uniform.integrable _ _)
    (Uniform.measurable _ _) (Uniform.measurable _ _)
    (uniformIntegral hv) (uniformIntegral hw) (uniform v w a b d hv hw ha hd)

macro "qsym_ratio_point " y:ident : tactic => `(tactic| (
  by_cases h : $y = 0
  · subst $y
    norm_num [Value.nonzero, Binding.conditionalValue, zeroValue]
  · norm_num [Value.nonzero, h, Binding.conditionalValue, Value.inv, Value.mul,
      Functions.castQR, Functions.castNZ, Functions.castZQ, Function1.apply] <;>
      field_simp <;> ring
))

macro "qsym_ratio_gaussian " v:term:max w:term:max a:term:max b:term:max d:term:max : tactic => `(tactic| (
  qsym_gauss_eval
  refine report (Gaussian.pdf 0 $v) (Gaussian.pdf 0 $w) $a $b (by norm_num)
    (Gaussian.integrable 0 (by norm_num)) (Gaussian.integrable 0 (by norm_num))
    (by unfold Gaussian.pdf; fun_prop) (by unfold Gaussian.pdf; fun_prop)
    (gaussian $v $w $a $b $d (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_ ?_ ?_
  · intro x; qsym_gauss_weight
  · intro x y; qsym_gauss_weight
  · intro x y; qsym_ratio_point y
))

macro "qsym_ratio_uniform " v:term:max w:term:max a:term:max b:term:max d:term:max : tactic => `(tactic| (
  qsym_uniform_eval
  refine report (Uniform.pdf (-$v) $v) (Uniform.pdf (-$w) $w) $a $b (by norm_num)
    (Uniform.integrable _ _) (Uniform.integrable _ _)
    (Uniform.measurable _ _) (Uniform.measurable _ _)
    (uniform $v $w $a $b $d (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_ ?_ ?_
  · qsym_uniform_weight (-$v) $v
  · intro x; qsym_uniform_weight (-$w) $w
  · intro x y; qsym_ratio_point y
))

macro "qsym_ratio_gaussian_reverse " v:term:max w:term:max a:term:max b:term:max d:term:max : tactic => `(tactic| (
  qsym_gauss_eval
  refine reportReverse (Gaussian.pdf 0 $v) (Gaussian.pdf 0 $w) $a $b (by norm_num)
    (Gaussian.integrable 0 (by norm_num)) (Gaussian.integrable 0 (by norm_num))
    (by unfold Gaussian.pdf; fun_prop) (by unfold Gaussian.pdf; fun_prop)
    (gaussian $v $w $a $b $d (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_ ?_ ?_
  · intro x; qsym_gauss_weight
  · intro x y; qsym_gauss_weight
  · intro y x; qsym_ratio_point y
))

macro "qsym_ratio_uniform_reverse " v:term:max w:term:max a:term:max b:term:max d:term:max : tactic => `(tactic| (
  qsym_uniform_eval
  refine reportReverse (Uniform.pdf (-$v) $v) (Uniform.pdf (-$w) $w) $a $b (by norm_num)
    (Uniform.integrable _ _) (Uniform.integrable _ _)
    (Uniform.measurable _ _) (Uniform.measurable _ _)
    (uniform $v $w $a $b $d (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_ ?_ ?_
  · qsym_uniform_weight (-$w) $w
  · intro x; qsym_uniform_weight (-$v) $v
  · intro y x; qsym_ratio_point y
))

end QSym.Distribution.AffineRatio
