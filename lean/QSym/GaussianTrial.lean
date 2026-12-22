import QSym.DistributionIntegral
import QSym.GaussianIntervalLaw
import QSym.Statistics

/-! Conditioning a Gaussian against an affine success likelihood on an
interval. The complementary tails can carry different failure weights.
The kernel must pass every pointwise test below, even on the boundary. -/
noncomputable section
namespace QSym.Distribution.Gaussian.Trial
open MeasureTheory Set

def survive (m v l u a b : ℝ) : ℝ :=
  (a*m+b) * (Partition.cdf m v u - Partition.cdf m v l) + a*v * (pdf m v l - pdf m v u)

def reject (m v l u L R : ℝ) : ℝ :=
  L * Partition.cdf m v l + R * (1 - Partition.cdf m v u)

def score (m v l u a b : ℝ) : ℝ → ℝ :=
  (Icc l u).indicator (fun x => (a*x+b)*pdf m v x)

def law (m v l u a b L R : ℝ) : Option (D ℝ) :=
  scaleValue (some (survive m v l u a b + reject m v l u L R)⁻¹)
    (Convolution.law (score m v l u a b))

def share (m v l u a b L R : ℝ) : ℝ :=
  (survive m v l u a b + reject m v l u L R)⁻¹ * reject m v l u L R

def Observed (r : ℝ) (d : Option (D (D ℝ))) (p : Option (D ℝ)) : Prop :=
  MarkedBoundedNormalized d (withFailure p r) ∧
  (∃ z, 0 < z ∧ massValue (bindValue d (some some)) = some z) ∧
  FailureShare d (bindValue d (some some)) r

variable {m v l u a b L R : ℝ}

private theorem continuous (m v a b : ℝ) : Continuous (fun x => (a*x+b)*pdf m v x) := by
  unfold pdf
  fun_prop

private theorem integrable_score : Integrable (score m v l u a b) :=
  (integrable_indicator_iff measurableSet_Icc).mpr (continuous m v a b).integrableOn_Icc

private theorem integral_score (hv : 0 < v) (h : l < u) :
    (∫ x, score m v l u a b x) = survive m v l u a b := by
  let F := fun x => (a*m+b) * Partition.cdf m v x - (a*v)*pdf m v x
  have deriv (x : ℝ) : HasDerivAt F ((a*x+b)*pdf m v x) x := by
    have hc := (hasDerivAt_primitive m hv x).const_add (1/2 : ℝ)
    have hd := (((((hasDerivAt_id' x).sub_const m).pow 2).const_mul (-(2*v)⁻¹)).exp).const_mul
      (Real.sqrt (2 * Real.pi * v))⁻¹
    convert (hc.const_mul (a*m+b)).sub (hd.const_mul (a*v)) using 1
    unfold pdf
    field_simp
    ring
  unfold score
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le h.le, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => deriv x) ((continuous m v a b).intervalIntegrable l u)]
  unfold F survive
  ring

private theorem survive_pos (hv : 0 < v) (h : l < u)
    (hn : ∀ x ∈ Icc l u, 0 ≤ a*x+b) (hp : ∀ x ∈ Ioo l u, 0 < a*x+b) :
    0 < survive m v l u a b := by
  have pos (x : ℝ) : 0 < pdf m v x := by unfold pdf; positivity
  have nonneg : 0 ≤ score m v l u a b := by
    intro x
    by_cases hx : x ∈ Icc l u
    · change 0 ≤ score m v l u a b x
      rw [score, indicator_of_mem hx]
      exact mul_nonneg (hn x hx) (pos x).le
    · simp [score, hx]
  rw [← integral_score hv h, integral_pos_iff_support_of_nonneg nonneg integrable_score]
  refine lt_of_lt_of_le (b := volume (Ioo l u)) ?_ (measure_mono ?_)
  · rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr h)
  intro x hx
  change score m v l u a b x ≠ 0
  rw [score, indicator_of_mem (Ioo_subset_Icc_self hx)]
  exact (mul_pos (hp x hx) (pos x)).ne'

def fail (l u L R x : ℝ) : ℝ :=
  (Iio l).indicator (fun _ => L) x + (Ioi u).indicator (fun _ => R) x

private theorem tails (hv : 0 < v) :
    Integrable (fun x => fail l u L R x * pdf m v x) ∧
    (∫ x, fail l u L R x * pdf m v x) = reject m v l u L R := by
  have hl := ((integrable m hv).const_mul L).indicator (measurableSet_Iio (a := l))
  have hr := ((integrable m hv).const_mul R).indicator (measurableSet_Ioi (a := u))
  simp only [fail, add_mul, ← indicator_mul_left]
  refine ⟨hl.add hr, ?_⟩
  rw [integral_add hl hr, integral_indicator measurableSet_Iio, integral_indicator measurableSet_Ioi,
    integral_const_mul, integral_const_mul, ← integral_Iic_eq_integral_Iio,
    Partition.lower m hv, Partition.upper m hv]
  rfl

private theorem reject_nonneg (hv : 0 < v) (hl : 0 ≤ L) (hr : 0 ≤ R) :
    0 ≤ reject m v l u L R := by
  rw [reject, ← Partition.lower m hv, ← Partition.upper m hv]
  have h (x : ℝ) : 0 ≤ pdf m v x := by unfold pdf; positivity
  exact add_nonneg (mul_nonneg hl (integral_nonneg h)) (mul_nonneg hr (integral_nonneg h))

/-- The nominal success probability at a point equals an affine function
on s. Every continuation must accept the two actual markers. -/
def Kernel (l u a b L R : ℝ) (s : Set ℝ) (k : ℝ → Option (D (D ℝ))) : Prop :=
  ∀ (x : ℝ) (f : D ℝ → Option ℝ) (z y : ℝ), f .zero = some z → f (.dirac x) = some y →
    ((k x).bind fun d => integrate d f) =
      some (s.indicator (fun t => a*t+b) x * y + fail l u L R x * z)

private theorem bind_pair {α β : Type} (d : Option (D α)) (k : α → Option (D β)) (f : β → Option ℝ) :
    ((bindValue d (some k)).bind fun μ => integrate μ f) =
      (d.bind fun μ => integrate μ (fun x => (k x).bind fun q => integrate q f)) := by
  cases d with
  | none => rfl
  | some d => exact integrate_bind d k f

variable {p : ℝ → Option ℝ} {k : ℝ → Option (D (D ℝ))} {s : Set ℝ}

private theorem pairing (hv : 0 < v) (hs : s =ᶠ[MeasureTheory.ae volume] Icc l u)
    (hp : ∀ x, p x = some (pdf m v x)) (hk : Kernel l u a b L R s k)
    (f : D ℝ → Option ℝ) (z : ℝ) (g : ℝ → ℝ) (hz : f .zero = some z)
    (he : ∀ x, f (.dirac x) = some (g x)) (hm : Measurable g) (hb : ∃ C, ∀ x, ‖g x‖ ≤ C) :
    ((bindValue (weightValue (some p) lebesgueValue) (some k)).bind fun μ => integrate μ f) =
      some ((∫ x, score m v l u a b x * g x) + reject m v l u L R * z) := by
  have hi : Integrable (fun x => score m v l u a b x * g x) :=
    (integrable_score.bdd_mul hm.aestronglyMeasurable hb).congr
      (Filter.Eventually.of_forall fun _ => mul_comm _ _)
  obtain ⟨hj,hf⟩ := tails (m := m) (l := l) (u := u) (L := L) (R := R) hv
  let t := fun x => pdf m v x * (s.indicator (fun y => a*y+b) x * g x + fail l u L R x * z)
  have eq : t =ᶠ[MeasureTheory.ae volume] fun x =>
      score m v l u a b x * g x + fail l u L R x * pdf m v x * z := by
    filter_upwards [hs] with x h
    have hxmem : x ∈ s ↔ x ∈ Icc l u := iff_of_eq h
    by_cases hx : x ∈ Icc l u <;> simp [t,score,indicator,hxmem,hx] <;> ring
  rw [bind_pair, Convolution.weight_law hp]
  simp_rw [fun x => hk x f z (g x) hz (he x)]
  change partialIntegral volume (fun x => some (t x)) = _
  rw [Convolution.partial_of_integrable ((hi.add (hj.mul_const z)).congr eq.symm),
    integral_congr_ae eq, integral_add hi (hj.mul_const z), integral_mul_const, hf]

theorem observed (m v l u a b L R : ℝ) (s : Set ℝ) (hv : 0 < v) (h : l < u)
    (hl : 0 ≤ L) (hr : 0 ≤ R) (hn : ∀ x ∈ Icc l u, 0 ≤ a*x+b)
    (hpos : ∀ x ∈ Ioo l u, 0 < a*x+b)
    (hs : s =ᶠ[MeasureTheory.ae volume] Icc l u)
    (hp : ∀ x, p x = some (pdf m v x)) (hk : Kernel l u a b L R s k) :
    Observed (share m v l u a b L R) (bindValue (weightValue (some p) lebesgueValue) (some k))
      (law m v l u a b L R) := by
  let d := bindValue (weightValue (some p) lebesgueValue) (some k)
  let w := survive m v l u a b
  let e := reject m v l u L R
  have hw : 0 < w := survive_pos hv h hn hpos
  have he : 0 ≤ e := reject_nonneg hv hl hr
  have hz := add_pos_of_pos_of_nonneg hw he
  have mass : massValue d = some (w+e) := by
    have eq := pairing hv hs hp hk (fun _ => some 1) 1 (fun _ => 1) rfl (fun _ => rfl)
      measurable_const ⟨‖(1:ℝ)‖, fun _ => le_rfl⟩
    simpa only [mul_one, integral_score hv h] using eq
  have success : massValue (bindValue d (some some)) = some w := by
    unfold massValue
    rw [bind_pair]
    have eq := pairing hv hs hp hk (fun t => integrate t (fun _ => some 1)) 0 (fun _ => 1)
      rfl (fun _ => rfl) measurable_const ⟨‖(1:ℝ)‖, fun _ => le_rfl⟩
    simpa only [mul_one, integral_score hv h, mul_zero, add_zero] using eq
  refine ⟨⟨w+e,hz,mass,?_⟩,⟨w,hw,success⟩,w+e,w,mass,success,hw.le,le_add_of_nonneg_right he,?_⟩
  · intro f hf hb
    have hi : Integrable (fun x => score m v l u a b x * f (.dirac x)) :=
      (integrable_score.bdd_mul hf.aestronglyMeasurable hb).congr
        (Filter.Eventually.of_forall fun _ => mul_comm _ _)
    rw [integrate_scaleValue,
      pairing hv hs hp hk _ (f .zero) (fun x => f (.dirac x)) rfl (fun _ => rfl) hf hb,
      withFailure, integrate_addValue, bind_pair, law, integrate_scaleValue]
    change some ((w+e)⁻¹ * ((∫ x, score m v l u a b x * f (.dirac x)) + e * f .zero)) =
      Value.add (Value.mul (some (w+e)⁻¹)
        (partialIntegral volume (fun x => some (score m v l u a b x * f (.dirac x)))))
        (some ((w+e)⁻¹ * e * f .zero))
    rw [Convolution.partial_of_integrable hi, mul_add, ← mul_assoc _ e]
    rfl
  · rw [if_neg hz.ne']
    change (w+e)⁻¹ * e = _
    field_simp

#qsym_check_axioms observed

/-- Reindex a checked Gaussian continuation before observing it. Testing
all partial scores keeps failures, total mass and the success projection
in step with this affine change of variable. -/
theorem reindex (m v a b c w : ℝ) (hv : 0 < v) (ha : a ≠ 0)
    (hc : a*m+b = c) (hw : a^2*v = w) (hp : ∀ x, p x = some (pdf m v x))
    {r : ℝ} {d : Option (D ℝ)}
    (h : Observed r (bindValue (weightValue (some (fun y => some (pdf c w y))) lebesgueValue)
      (some (fun y => k ((y-b)/a)))) d) :
    Observed r (bindValue (weightValue (some p) lebesgueValue) (some k)) d := by
  let src := bindValue (weightValue (some p) lebesgueValue) (some k)
  let out := bindValue (weightValue (some (fun y => some (pdf c w y))) lebesgueValue)
    (some (fun y => k ((y-b)/a)))
  have eq (f : D ℝ → Option ℝ) :
      (src.bind fun μ => integrate μ f) = (out.bind fun μ => integrate μ f) := by
    unfold src out
    rw [bind_pair, bind_pair, Convolution.weight_law hp,
      Convolution.weight_law (p := pdf c w) (fun _ => rfl)]
    let t := fun x => (k x).bind fun μ => integrate μ f
    change Affine.expect m v t = Affine.expect c w (fun y => t ((y-b)/a))
    rw [← hc, ← hw, ← Affine.change_axis m b hv ha]
    simp only [add_sub_cancel_right, mul_div_cancel_left₀ _ ha]
  have mass : massValue src = massValue out := eq (fun _ => some 1)
  have success : massValue (bindValue src (some some)) =
      massValue (bindValue out (some some)) := by
    unfold massValue
    rw [bind_pair src, bind_pair out]
    exact eq (fun d => integrate d (fun _ => some 1))
  change Observed r src d
  obtain ⟨⟨z,hz,h₀,h₁⟩,h₂,h₃⟩ := h
  refine ⟨⟨z,hz,mass.trans h₀,?_⟩,?_,?_⟩
  · intro f hf hb
    refine Eq.trans ?_ (h₁ f hf hb)
    rw [integrate_scaleValue, integrate_scaleValue, eq]
  · rw [success]
    exact h₂
  · unfold FailureShare
    rw [mass, success]
    exact h₃

#qsym_check_axioms reindex

macro "qsym_gaussian_reindex " m:term:max v:term:max a:term:max b:term:max c:term:max w:term:max :
    tactic => `(tactic| (
  refine reindex $m $v $a $b $c $w (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  · intro x
    qsym_gauss_weight
))

macro "qsym_gaussian_trial " m:term:max v:term:max l:term:max u:term:max a:term:max b:term:max
    L:term:max R:term:max s:term:max : tactic => `(tactic| (
  refine observed $m $v $l $u $a $b $L $R ($s $l $u)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rcases hx with ⟨h₁,h₂⟩
    linarith
  · intro x hx
    rcases hx with ⟨h₁,h₂⟩
    linarith
  · first | exact Ioo_ae_eq_Icc | exact Ioc_ae_eq_Icc | exact Ico_ae_eq_Icc | exact Filter.EventuallyEq.rfl
  · intro x
    first | rfl | qsym_gauss_weight
  intro x f z y hz hy
  -- An inverse change of coordinate can leave the same affine expression
  -- in every test and weight of a finite law. Cancel it before splitting
  -- into cells, while the comparisons are still scalar expressions.
  norm_num [Functions.castQR, Functions.castZQ, Functions.castNZ, Function1.apply,
    Value.add, Value.mul]
  try ring_nf
  -- Compare first on each cell. This also exposes constants hidden
  -- in guarded masses before a finite weight or an inverse is reduced.
  by_cases hlo : $l ≤ x <;> by_cases hhi : x ≤ $u
  all_goals try (exfalso; linarith)
  all_goals norm_num [Functions.castQR, Functions.castZQ, Functions.castNZ, Function1.apply, Binding.conditionalValue,
    and_some, or_some, Value.not, Value.nonzero, Value.le, Value.lt, Value.mul, Value.add,
    zeroValue, bindValue, Distribution.bind, massValue, scaleValue, addValue, integrate, fail, indicator, hz, hy,
    Binding.definedValue, Binding.holdsValue, Binding.guardValue, Value.mask, Value.inv,
    weightValue, weight, hlo, hhi, Function.comp_apply, sub_eq_add_neg, add_assoc]
  all_goals try ring_nf
  all_goals try split_ifs
  all_goals norm_num [bindValue, Distribution.bind, massValue, integrate, scaleValue, addValue, Value.mul, Value.add, Function.comp_apply, hlo, hhi, hz, hy]
  all_goals try (first | ring1 | (left; ring1) | (right; ring1))
  all_goals try ring_nf
  all_goals try simp [integrate, hz, hy, hlo, hhi]
  all_goals try (exfalso; linarith)
  all_goals try simp only [not_and_or, not_le, not_lt] at *
  all_goals try casesm* _ ∧ _, _ ∨ _
  all_goals exfalso
  all_goals linarith
))

end QSym.Distribution.Gaussian.Trial
