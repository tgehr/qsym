import QSym.DistributionErrorGaussian
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! The error function at a line under a Gaussian, over the whole line.

For a negative curvature `q`, with `w = -q`,

`∫ erfc(k₀+k₁·x)·exp(e₀+e₁·x+q·x²) dx =
  √π·√w⁻¹·exp(e₀+e₁²/(4·w))·erfc((k₀+k₁·e₁/(2·w))/√(1+k₁²/w))`,

and the same with the function itself for its complement on both sides.
Unlike in front of its own Gaussian, the slope of the line and the curvature
need not belong together, and the product has no antiderivative in these
terms: this is the whole line only.

As a function of the constant `t` of the line both sides have the same
derivative. On the left it is taken under the integral, where the derivative
of the complement is a Gaussian below a constant, and the integrand becomes
the exponential of a quadratic, whose integral is known. Both sides tend to
zero as `t` grows: the left one since the complement does, below twice the
Gaussian. So they are equal. The function itself is one less its complement,
and the integral of the Gaussian alone is the constant in front.

The integrand is a bounded function times a Gaussian, so it is integrable
wherever it is defined, and the observation adds to others. -/

noncomputable section
namespace QSym.Distribution.StepSource
open MeasureTheory Set Filter Topology

/-- The complement at a line, times a Gaussian, is integrable. -/
private theorem erfc_line_integrable (t κ1 α β : ℝ) {q : ℝ} (hq : q < 0) :
    Integrable fun x : ℝ =>
      Functions.erfcR.value (t + κ1 * x) * Real.exp (α + β * x + q * x ^ 2) := by
  have hc : Continuous fun x : ℝ => Functions.erfcR.value (t + κ1 * x) :=
    (errValue_continuous true).comp (by fun_prop)
  exact (gaussian_integrable α β q hq).bdd_mul hc.aestronglyMeasurable
    ⟨2, fun x => by rw [Real.norm_eq_abs]; exact erfc_abs_le _⟩

/-- The square root in the argument, and its inverse squared. -/
private theorem line_root {w κ1 : ℝ} (hw : 0 < w) :
    0 < √(1 + w⁻¹ * (κ1 * κ1)) ∧
      (√(1 + w⁻¹ * (κ1 * κ1)))⁻¹ ^ 2 = w / (w + κ1 ^ 2) ∧
      √(Real.pi / (w + κ1 ^ 2)) = √Real.pi * (√w)⁻¹ * (√(1 + w⁻¹ * (κ1 * κ1)))⁻¹ := by
  have hW : 0 < w + κ1 ^ 2 := by positivity
  have h1 : 1 + w⁻¹ * (κ1 * κ1) = (w + κ1 ^ 2) / w := by field_simp; ring
  have hpos : 0 < 1 + w⁻¹ * (κ1 * κ1) := by rw [h1]; positivity
  have hs : 0 < √(1 + w⁻¹ * (κ1 * κ1)) := Real.sqrt_pos.2 hpos
  have hsq : √(1 + w⁻¹ * (κ1 * κ1)) ^ 2 = (w + κ1 ^ 2) / w := by
    rw [Real.sq_sqrt hpos.le, h1]
  refine ⟨hs, ?_, ?_⟩
  · rw [inv_pow, hsq, inv_div]
  · have hsw : 0 < √w := Real.sqrt_pos.2 hw
    have hsW : 0 < √(w + κ1 ^ 2) := Real.sqrt_pos.2 hW
    rw [h1, Real.sqrt_div Real.pi_pos.le, Real.sqrt_div hW.le]
    field_simp

/-- The complement of the error function at a line under a Gaussian, over
the whole line, as a function of the constant of the line. -/
private theorem erfc_line_integral (κ1 α β : ℝ) {q : ℝ} (hq : q < 0) (t : ℝ) :
    ∫ x, Functions.erfcR.value (t + κ1 * x) * Real.exp (α + β * x + q * x ^ 2) =
      √Real.pi * (√(-q))⁻¹ * Real.exp (α + (4 * -q)⁻¹ * (β * β)) *
        Functions.erfcR.value
          ((t + (2 * -q)⁻¹ * (κ1 * β)) * (√(1 + (-q)⁻¹ * (κ1 * κ1)))⁻¹) := by
  have hw : 0 < -q := by linarith
  obtain ⟨hs, hs2, hroot⟩ := line_root (κ1 := κ1) hw
  have hW : 0 < -q + κ1 ^ 2 := by positivity
  have hpi : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  set s := √(1 + (-q)⁻¹ * (κ1 * κ1)) with hsdef
  set c := (2 * -q)⁻¹ * (κ1 * β) with hcdef
  set C := √Real.pi * (√(-q))⁻¹ * Real.exp (α + (4 * -q)⁻¹ * (β * β)) with hCdef
  let g : ℝ → ℝ := fun x => Real.exp (α + β * x + q * x ^ 2)
  let F : ℝ → ℝ → ℝ := fun t x => Functions.erfcR.value (t + κ1 * x) * g x
  let F' : ℝ → ℝ → ℝ := fun t x => -(2 / √Real.pi * Real.exp (-(t + κ1 * x) ^ 2)) * g x
  let R : ℝ → ℝ := fun t => C * Functions.erfcR.value ((t + c) * s⁻¹)
  have hg : Integrable g := gaussian_integrable α β q hq
  have hgc : Continuous g := Real.continuous_exp.comp (by fun_prop)
  have hFc : ∀ t, Continuous (F t) := fun t =>
    ((errValue_continuous true).comp (by fun_prop)).mul hgc
  have hF'c : ∀ t, Continuous (F' t) := fun t => by
    show Continuous fun x => -(2 / √Real.pi * Real.exp (-(t + κ1 * x) ^ 2)) * g x
    exact ((continuous_const.mul (Real.continuous_exp.comp (by fun_prop))).neg).mul hgc
  -- The derivative of the left side, under the integral.
  have hleft : ∀ t, HasDerivAt (fun t => ∫ x, F t x) (∫ x, F' t x) t := by
    intro t
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (F := F) (F' := F')
      (x₀ := t) (bound := fun x => 2 / √Real.pi * g x) (ε := 1) one_pos
      (Eventually.of_forall fun u => (hFc u).aestronglyMeasurable)
      (erfc_line_integrable t κ1 α β hq) (hF'c t).aestronglyMeasurable
      (Eventually.of_forall fun x u _ => by
        show ‖-(2 / √Real.pi * Real.exp (-(u + κ1 * x) ^ 2)) * g x‖ ≤ 2 / √Real.pi * g x
        have hg0 : 0 < g x := Real.exp_pos _
        have h2 : 0 < 2 / √Real.pi := by positivity
        have he : Real.exp (-(u + κ1 * x) ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (u + κ1 * x)])
        rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by positivity), abs_of_pos hg0]
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right h2.le he) hg0.le)
      (hg.const_mul _)
      (Eventually.of_forall fun x u _ => by
        show HasDerivAt (fun u => Functions.erfcR.value (u + κ1 * x) * g x)
          (-(2 / √Real.pi * Real.exp (-(u + κ1 * x) ^ 2)) * g x) u
        exact ((erfc_hasDerivAt (u + κ1 * x)).comp_add_const u (κ1 * x)).mul_const (g x))
    exact h.2
  -- It is the integral of the exponential of a quadratic.
  have hvalue : ∀ t, ∫ x, F' t x =
      -(2 / √Real.pi) * (Real.exp (α - t ^ 2 - (β - 2 * t * κ1) ^ 2 / (4 * (q - κ1 ^ 2))) *
        √(Real.pi / -(q - κ1 ^ 2))) := by
    intro t
    have he : (fun x => F' t x) = fun x => -(2 / √Real.pi) *
        Real.exp (α - t ^ 2 + (β - 2 * t * κ1) * x + (q - κ1 ^ 2) * x ^ 2) := by
      funext x
      show -(2 / √Real.pi * Real.exp (-(t + κ1 * x) ^ 2)) *
        Real.exp (α + β * x + q * x ^ 2) = _
      rw [neg_mul, mul_assoc, ← Real.exp_add, neg_mul]
      congr 3
      ring
    rw [he, integral_const_mul,
      gaussian_integral _ _ _ (by nlinarith [sq_nonneg κ1] : q - κ1 ^ 2 < 0)]
  -- The derivative of the right side.
  have hright : ∀ t, HasDerivAt R
      (C * (-(2 / √Real.pi * Real.exp (-((t + c) * s⁻¹) ^ 2)) * s⁻¹)) t := by
    intro t
    have h1 : HasDerivAt (fun u : ℝ => (u + c) * s⁻¹) s⁻¹ t := by
      simpa using ((hasDerivAt_id t).add_const c).mul_const s⁻¹
    exact ((erfc_hasDerivAt ((t + c) * s⁻¹)).comp t h1).const_mul C
  -- The two derivatives are the same.
  have hsame : ∀ t, ∫ x, F' t x =
      C * (-(2 / √Real.pi * Real.exp (-((t + c) * s⁻¹) ^ 2)) * s⁻¹) := by
    intro t
    rw [hvalue t]
    have hneg : -(q - κ1 ^ 2) = -q + κ1 ^ 2 := by ring
    rw [hneg, hroot]
    have hexp : Real.exp (α - t ^ 2 - (β - 2 * t * κ1) ^ 2 / (4 * (q - κ1 ^ 2))) =
        Real.exp (α + (4 * -q)⁻¹ * (β * β)) * Real.exp (-((t + c) * s⁻¹) ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      rw [mul_pow, hs2, hcdef]
      have hq0 : q ≠ 0 := hq.ne
      have hW0 : -q + κ1 ^ 2 ≠ 0 := hW.ne'
      have hD0 : q - κ1 ^ 2 ≠ 0 := by intro h; apply hW0; linarith
      field_simp
      ring
    rw [hexp, hCdef]
    ring
  -- So the difference of the two sides is constant, and it tends to zero.
  have hdiff : ∀ t, HasDerivAt (fun t => (∫ x, F t x) - R t) 0 t := by
    intro t
    have h := (hleft t).sub (hright t)
    rwa [hsame t, sub_self] at h
  have hconst : ∀ t, (∫ x, F t x) - R t = (∫ x, F 0 x) - R 0 := fun t =>
    is_const_of_deriv_eq_zero (fun u => (hdiff u).differentiableAt) (fun u => (hdiff u).deriv) t 0
  have hFlim : Tendsto (fun t => ∫ x, F t x) atTop (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence (μ := volume) (l := atTop)
      (F := F) (f := fun _ => (0 : ℝ)) (fun x => 2 * g x)
      (Eventually.of_forall fun u => (hFc u).aestronglyMeasurable)
      (Eventually.of_forall fun u => Eventually.of_forall fun x => by
        show ‖Functions.erfcR.value (u + κ1 * x) * g x‖ ≤ 2 * g x
        have hg0 : 0 < g x := Real.exp_pos _
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hg0]
        exact mul_le_mul_of_nonneg_right (erfc_abs_le _) hg0.le)
      (hg.const_mul 2)
      (Eventually.of_forall fun x => by
        have h1 : Tendsto (fun u : ℝ => u + κ1 * x) atTop atTop :=
          tendsto_atTop_add_const_right atTop (κ1 * x) tendsto_id
        have h2 := (erfc_tendsto_atTop.comp h1).mul_const (g x)
        simpa using h2)
    simpa using h
  have hRlim : Tendsto R atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ => (u + c) * s⁻¹) atTop atTop :=
      (tendsto_atTop_add_const_right atTop c tendsto_id).atTop_mul_const (inv_pos.2 hs)
    have h2 := (erfc_tendsto_atTop.comp h1).const_mul C
    simpa using h2
  have hzero : (∫ x, F 0 x) - R 0 = 0 := by
    have h := (hFlim.sub hRlim).congr hconst
    simpa using tendsto_nhds_unique tendsto_const_nhds h
  have h := hconst t
  rw [hzero] at h
  exact sub_eq_zero.1 h

/-- The error function, or its complement, at a line under a Gaussian, over
the whole line. -/
theorem err_line_integral (complement : Bool) (κ0 κ1 α β : ℝ) {q : ℝ} (hq : q < 0) :
    ∫ x, errValue complement (κ0 + κ1 * x) * Real.exp (α + β * x + q * x ^ 2) =
      √Real.pi * (√(-q))⁻¹ * Real.exp (α + (4 * -q)⁻¹ * (β * β)) *
        errValue complement
          ((κ0 + (2 * -q)⁻¹ * (κ1 * β)) * (√(1 + (-q)⁻¹ * (κ1 * κ1)))⁻¹) := by
  cases complement
  · -- The function is one less its complement.
    have hw : 0 < -q := by linarith
    have hone : ∀ y, errValue false y = 1 - Functions.erfcR.value y := fun y => by
      show Functions.erfR.value y = 1 - (1 - Functions.erfR.value y)
      ring
    have he : (fun x : ℝ => errValue false (κ0 + κ1 * x) * Real.exp (α + β * x + q * x ^ 2)) =
        fun x => Real.exp (α + β * x + q * x ^ 2) -
          Functions.erfcR.value (κ0 + κ1 * x) * Real.exp (α + β * x + q * x ^ 2) := by
      funext x
      rw [hone]
      ring
    rw [he, integral_sub (gaussian_integrable α β q hq) (erfc_line_integrable κ0 κ1 α β hq),
      gaussian_integral α β q hq, erfc_line_integral κ1 α β hq κ0, hone]
    have hexp : α - β ^ 2 / (4 * q) = α + (4 * -q)⁻¹ * (β * β) := by
      have hq0 : q ≠ 0 := hq.ne
      field_simp
      ring
    rw [hexp, Real.sqrt_div Real.pi_pos.le]
    ring
  · exact erfc_line_integral κ1 α β hq κ0

/-- The checks of the rational literals: the curvature `q2` is negative,
`w` is its negation, and `γ`, `μ` and `ν` are `1/(4·w)`, `1/(2·w)` and
`1/w`. -/
def errLineCheck (q2 w γ μ ν : ℚ) : Bool :=
  decide (q2 < 0) && decide (w = -q2) && decide (γ * (4 * w) = 1) &&
    decide (μ * (2 * w) = 1) && decide (ν * w = 1)

/-- The value on the whole line, in the terms of the frontend:
`√π·√w⁻¹·exp(e₀+γ·(e₁·e₁))` times the function at
`(k₀+μ·(k₁·e₁))·√(o+ν·(k₁·k₁))⁻¹`, where `o` is the literal one. -/
noncomputable def errLine (complement : Bool) (k0 k1 e0 e1 pi w g m n o : Option ℝ) :
    Option ℝ :=
  Value.mul
    (Value.mul (Value.mul (Functions.sqrtR.apply pi) (Value.inv (Functions.sqrtR.apply w)))
      (Functions.expR.apply (Value.add e0 (Value.mul g (Value.mul e1 e1)))))
    (errApply complement (Value.mul (Value.add k0 (Value.mul m (Value.mul k1 e1)))
      (Value.inv (Functions.sqrtR.apply (Value.add o (Value.mul n (Value.mul k1 k1)))))))

private theorem errLine_missing (complement : Bool) {k0 k1 e0 e1 : Option ℝ}
    (pi w g m n o : Option ℝ) (h : k0 = none ∨ k1 = none ∨ e0 = none ∨ e1 = none) :
    errLine complement k0 k1 e0 e1 pi w g m n o = none := by
  rw [errLine]
  rcases h with rfl | rfl | rfl | rfl
  · rw [show Value.mul (Value.add none (Value.mul m (Value.mul k1 e1)))
        (Value.inv (Functions.sqrtR.apply (Value.add o (Value.mul n (Value.mul k1 k1))))) = none
        from rfl, errApply_none]
    cases Value.mul (Value.mul (Functions.sqrtR.apply pi) (Value.inv (Functions.sqrtR.apply w)))
      (Functions.expR.apply (Value.add e0 (Value.mul g (Value.mul e1 e1)))) <;> rfl
  · have h1 : Value.mul (Value.add k0 (Value.mul m (Value.mul none e1)))
        (Value.inv (Functions.sqrtR.apply (Value.add o (Value.mul n (Value.mul none none))))) =
        none := by
      cases k0 <;> cases m <;> rfl
    rw [h1, errApply_none]
    cases Value.mul (Value.mul (Functions.sqrtR.apply pi) (Value.inv (Functions.sqrtR.apply w)))
      (Functions.expR.apply (Value.add e0 (Value.mul g (Value.mul e1 e1)))) <;> rfl
  · have h1 : Functions.expR.apply (Value.add none (Value.mul g (Value.mul e1 e1))) = none := rfl
    rw [h1]
    cases Value.mul (Functions.sqrtR.apply pi) (Value.inv (Functions.sqrtR.apply w)) <;> rfl
  · have h1 : Functions.expR.apply (Value.add e0 (Value.mul g (Value.mul none none))) = none := by
      cases e0 <;> cases g <;> rfl
    rw [h1]
    cases Value.mul (Functions.sqrtR.apply pi) (Value.inv (Functions.sqrtR.apply w)) <;> rfl

/-- The value at real coefficients. -/
private theorem errLine_some (complement : Bool) {q2 w γ μ ν : ℚ}
    (hc : errLineCheck q2 w γ μ ν = true) (κ0 κ1 α β : ℝ) {pi wv g m n o : Option ℝ}
    (hpi : pi = some Functions.pi) (hw : wv = some (Numeric.denote (s := .real) w))
    (hg : g = some (Numeric.denote (s := .real) γ))
    (hm : m = some (Numeric.denote (s := .real) μ))
    (hn : n = some (Numeric.denote (s := .real) ν))
    (ho : o = some (Numeric.denote (s := .real) (1 : ℚ))) :
    (q2 : ℝ) < 0 ∧ errLine complement (some κ0) (some κ1) (some α) (some β) pi wv g m n o =
      some (∫ x, errValue complement (κ0 + κ1 * x) * Real.exp (α + β * x + q2 * x ^ 2)) := by
  simp only [errLineCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hq, hwq⟩, hγ⟩, hμ⟩, hν⟩ := hc
  have hqR : (q2 : ℝ) < 0 := by exact_mod_cast hq
  have hwR : (w : ℝ) = -(q2 : ℝ) := by exact_mod_cast hwq
  have hwpos : (0 : ℝ) < w := by rw [hwR]; linarith
  have hγR : (γ : ℝ) = (4 * -(q2 : ℝ))⁻¹ := by
    have h : (γ : ℝ) * (4 * (w : ℝ)) = 1 := by exact_mod_cast hγ
    rw [← hwR]
    field_simp
    linarith
  have hμR : (μ : ℝ) = (2 * -(q2 : ℝ))⁻¹ := by
    have h : (μ : ℝ) * (2 * (w : ℝ)) = 1 := by exact_mod_cast hμ
    rw [← hwR]
    field_simp
    linarith
  have hνR : (ν : ℝ) = (-(q2 : ℝ))⁻¹ := by
    have h : (ν : ℝ) * (w : ℝ) = 1 := by exact_mod_cast hν
    rw [← hwR]
    field_simp
    linarith
  refine ⟨hqR, ?_⟩
  rw [err_line_integral complement κ0 κ1 α β hqR]
  obtain ⟨hs, _, _⟩ := line_root (κ1 := κ1) (by linarith : (0 : ℝ) < -(q2 : ℝ))
  have hw0 : (0 : ℝ) ≤ -(q2 : ℝ) := by linarith
  have hsw : √(-(q2 : ℝ)) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  have hpos : (0 : ℝ) < 1 + (-(q2 : ℝ))⁻¹ * (κ1 * κ1) := by
    have : 0 ≤ (-(q2 : ℝ))⁻¹ * (κ1 * κ1) := mul_nonneg (inv_nonneg.2 hw0) (mul_self_nonneg κ1)
    linarith
  have hwv : wv = some (-(q2 : ℝ)) := by rw [hw]; simp [Numeric.denote, hwR]
  have hgv : g = some ((4 * -(q2 : ℝ))⁻¹) := by rw [hg]; simp [Numeric.denote, hγR]
  have hmv : m = some ((2 * -(q2 : ℝ))⁻¹) := by rw [hm]; simp [Numeric.denote, hμR]
  have hnv : n = some ((-(q2 : ℝ))⁻¹) := by rw [hn]; simp [Numeric.denote, hνR]
  have hov : o = some (1 : ℝ) := by rw [ho]; simp [Numeric.denote]
  have h1 : Functions.sqrtR.apply (some Functions.pi) = some √Real.pi := by
    simp [Function1.apply, Functions.sqrtR, Functions.pi, Real.pi_pos.le]
  have h2 : Value.inv (Functions.sqrtR.apply (some (-(q2 : ℝ)))) = some (√(-(q2 : ℝ)))⁻¹ := by
    have h : Functions.sqrtR.apply (some (-(q2 : ℝ))) = some √(-(q2 : ℝ)) := by
      simp only [Function1.apply, Functions.sqrtR, Option.some_bind, hw0, if_true]
    rw [h]
    simp only [Value.inv, Option.some_bind, hsw, if_false]
  have h3 : Value.inv (Functions.sqrtR.apply (some (1 + (-(q2 : ℝ))⁻¹ * (κ1 * κ1)))) =
      some (√(1 + (-(q2 : ℝ))⁻¹ * (κ1 * κ1)))⁻¹ := by
    have h : Functions.sqrtR.apply (some (1 + (-(q2 : ℝ))⁻¹ * (κ1 * κ1))) =
        some √(1 + (-(q2 : ℝ))⁻¹ * (κ1 * κ1)) := by
      simp only [Function1.apply, Functions.sqrtR, Option.some_bind, hpos.le, if_true]
    rw [h]
    simp only [Value.inv, Option.some_bind, hs.ne', if_false]
  have h4 : Functions.expR.apply (some (α + (4 * -(q2 : ℝ))⁻¹ * (β * β))) =
      some (Real.exp (α + (4 * -(q2 : ℝ))⁻¹ * (β * β))) := by
    simp [Function1.apply, Functions.expR]
  rw [errLine, hpi, hwv, hgv, hmv, hnv, hov]
  show Value.mul (Value.mul (Value.mul (Functions.sqrtR.apply (some Functions.pi))
      (Value.inv (Functions.sqrtR.apply (some (-(q2 : ℝ))))))
      (Functions.expR.apply (some (α + (4 * -(q2 : ℝ))⁻¹ * (β * β)))))
    (errApply complement (Value.mul (some (κ0 + (2 * -(q2 : ℝ))⁻¹ * (κ1 * β)))
      (Value.inv (Functions.sqrtR.apply (some (1 + (-(q2 : ℝ))⁻¹ * (κ1 * κ1))))))) = _
  rw [h1, h2, h3, h4]
  show Value.mul (some (√Real.pi * (√(-(q2 : ℝ)))⁻¹ * Real.exp (α + (4 * -(q2 : ℝ))⁻¹ * (β * β))))
    (errApply complement (some ((κ0 + (2 * -(q2 : ℝ))⁻¹ * (κ1 * β)) *
      (√(1 + (-(q2 : ℝ))⁻¹ * (κ1 * κ1)))⁻¹))) = _
  rw [errApply_some]
  rfl

/-- The whole line, as an observation that adds to others. -/
theorem error_line_piece (complement : Bool) {v : ℝ → Option ℝ}
    {S : Option (Option ℝ)} {φ E : ℝ → Option ℝ} {k0 k1 e0 e1 e2 : Option ℝ}
    (q2 w γ μ ν : ℚ) (hv : ErrShape (errApply complement) φ E v S true true)
    (hφ : Quadratic φ (some k0) (some k1) none) (hE : Quadratic E (some e0) (some e1) (some e2))
    (h2 : e2 = some (Numeric.denote (s := .real) q2))
    (hc : errLineCheck q2 w γ μ ν = true) {pi wv g m n o : Option ℝ}
    (hpi : pi = some Functions.pi) (hw : wv = some (Numeric.denote (s := .real) w))
    (hg : g = some (Numeric.denote (s := .real) γ))
    (hm : m = some (Numeric.denote (s := .real) μ))
    (hn : n = some (Numeric.denote (s := .real) ν))
    (ho : o = some (Numeric.denote (s := .real) (1 : ℚ))) :
    Piece v (scaleBy S (errLine complement k0 k1 e0 e1 pi wv g m n o)) := by
  have hvx : ∀ x, v x = scaleBy S (Value.mul (errApply complement (φ x))
      (Functions.expR.apply (E x))) := fun x => hv.equation x
  have hnone : scaleBy S none = none := by
    rcases S with _ | _ | s' <;> rfl
  by_cases hund : S = some none ∨ k0 = none ∨ k1 = none ∨ e0 = none ∨ e1 = none
  · refine Or.inr ⟨⟨0, ?_⟩, ?_⟩
    · rw [hvx]
      rcases hund with rfl | rfl | rfl | hm'
      · rfl
      · have : φ 0 = none := by rw [hφ.equation]; simp [coefValue, Value.add]
        rw [this, errApply_none]
        exact hnone
      · have : φ 0 = none := by
          rw [hφ.equation]; cases k0 <;> simp [coefValue, Value.add, Value.mul]
        rw [this, errApply_none]
        exact hnone
      · have : E 0 = none := hE.missing (hm'.elim Or.inl fun h => Or.inr (Or.inl h)) 0
        rw [this]
        cases errApply complement (φ 0) <;> exact hnone
    · rcases hund with rfl | hund
      · rfl
      · rw [errLine_missing complement pi wv g m n o hund]
        exact hnone
  simp only [not_or] at hund
  obtain ⟨hS, h0, h1, h3, h4⟩ := hund
  obtain ⟨κ0, rfl⟩ := Option.ne_none_iff_exists'.1 h0
  obtain ⟨κ1, rfl⟩ := Option.ne_none_iff_exists'.1 h1
  obtain ⟨α, rfl⟩ := Option.ne_none_iff_exists'.1 h3
  obtain ⟨β, rfl⟩ := Option.ne_none_iff_exists'.1 h4
  obtain ⟨hq2, hout⟩ := errLine_some complement hc κ0 κ1 α β hpi hw hg hm hn ho
  have hint : Integrable fun x : ℝ =>
      errValue complement (κ0 + κ1 * x) * Real.exp (α + β * x + q2 * x ^ 2) := by
    have hcont : Continuous fun x : ℝ => errValue complement (κ0 + κ1 * x) :=
      (errValue_continuous complement).comp (by fun_prop)
    exact (gaussian_integrable α β q2 hq2).bdd_mul hcont.aestronglyMeasurable
      ⟨2, fun x => by rw [Real.norm_eq_abs]; exact errValue_abs_le complement _⟩
  have hval : ∀ x, v x = scaleBy S (some (errValue complement (κ0 + κ1 * x) *
      Real.exp (α + β * x + q2 * x ^ 2))) := by
    intro x
    subst h2
    have hφx : φ x = some (κ0 + κ1 * x) := by
      rw [hφ.equation]
      simp [coefValue, Value.add, Value.mul]
    have hEx : E x = some (α + β * x + q2 * x ^ 2) := by
      rw [hE.equation]
      simp [coefValue, Value.add, Value.mul, Numeric.denote]
      ring
    rw [hvx, hφx, hEx, errApply_some]
    simp [Value.mul, Function1.apply, Functions.expR]
  rcases S with _ | _ | c
  · have he : (fun x => (v x).getD 0) = fun x : ℝ => errValue complement (κ0 + κ1 * x) *
        Real.exp (α + β * x + q2 * x ^ 2) := funext fun x => by rw [hval x]; rfl
    refine Or.inl ⟨fun x => ⟨_, hval x⟩, ?_, ?_⟩
    · rw [he]; exact hint
    · rw [he]; exact hout
  · exact absurd rfl hS
  · have he : (fun x => (v x).getD 0) = fun x : ℝ => c * (errValue complement (κ0 + κ1 * x) *
        Real.exp (α + β * x + q2 * x ^ 2)) := funext fun x => by rw [hval x]; rfl
    refine Or.inl ⟨fun x => ⟨_, hval x⟩, ?_, ?_⟩
    · rw [he]; exact hint.const_mul c
    · rw [he, integral_const_mul]
      show Value.mul (some c) _ = _
      rw [hout]
      rfl

end QSym.Distribution.StepSource

namespace QSym.Distribution.DensityProgram
open MeasureTheory

/-- The mass of such a weight on the whole line. -/
theorem presentation_mass_error_line (complement : Bool) {v : ℝ → Option ℝ}
    {S : Option (Option ℝ)} {φ E : ℝ → Option ℝ} {k0 k1 e0 e1 e2 : Option ℝ}
    (q2 w γ μ ν : ℚ)
    (hv : StepSource.ErrShape (StepSource.errApply complement) φ E v S true true)
    (hφ : StepSource.Quadratic φ (some k0) (some k1) none)
    (hE : StepSource.Quadratic E (some e0) (some e1) (some e2))
    (h2 : e2 = some (Numeric.denote (s := .real) q2))
    (hc : StepSource.errLineCheck q2 w γ μ ν = true) {pi wv g m n o : Option ℝ}
    (hpi : pi = some Functions.pi) (hw : wv = some (Numeric.denote (s := .real) w))
    (hg : g = some (Numeric.denote (s := .real) γ))
    (hm : m = some (Numeric.denote (s := .real) μ))
    (hn : n = some (Numeric.denote (s := .real) ν))
    (ho : o = some (Numeric.denote (s := .real) (1 : ℚ))) :
    massValue (DensityProgram.weight v .lebesgue).presentation =
      StepSource.scaleBy S (StepSource.errLine complement k0 k1 e0 e1 pi wv g m n o) := by
  rw [mass_weight]
  exact (StepSource.error_line_piece complement q2 w γ μ ν hv hφ hE h2 hc hpi hw hg hm hn
    ho).integral

end QSym.Distribution.DensityProgram
