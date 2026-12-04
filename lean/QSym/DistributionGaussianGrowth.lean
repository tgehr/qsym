import QSym.DistributionGaussianInterval

/-! Between two bounds, a polynomial times the exponential of a quadratic that
grows.

With a positive curvature the exponential of a quadratic is integrable
between two bounds and beyond no bound. Its antiderivative has no error
function: `exp(t²)` is the derivative of `erfi`, the error function at an
imaginary argument, `erfi(x) = 2/√π·∫₀ˣ exp(t²) dt`. The polynomial is a
constant `κ` up to a derivative, as for a quadratic that descends, and the
exponential of the quadratic is `exp(γ)` times `exp((√c₂·(x - w))²)` around
its vertex `w`. So `R·exp(Q)` plus half of `κ` times `exp(γ)·√(π/c₂)` times
`erfi(√c₂·(x - w))` is an antiderivative. -/

noncomputable section
namespace QSym.Distribution.StepSource
open MeasureTheory Set Filter Topology
open QSym.Limit

/-- The derivative of the error function at an imaginary argument. -/
theorem erfi_hasDerivAt (x : ℝ) :
    HasDerivAt Functions.erfiR.value (2 / √Real.pi * Real.exp (x ^ 2)) x := by
  have hc : Continuous fun t : ℝ => Real.exp (t ^ 2) := by fun_prop
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_mul (2 / √Real.pi)

theorem erfi_apply (y : ℝ) : Functions.erfiR.apply (some y) = some (Functions.erfiR.value y) := by
  simp [Function1.apply, Functions.erfiR]

/-- The exponent is this quadratic with positive leading coefficient. -/
def growingQuadratic (Q : List ℚ) (c0 c1 c2 : ℚ) : Bool :=
  decide (0 < c2) && polyZero (polyAdd Q (polyScale (-1) [c0, c1, c2]))

theorem growingQuadratic_eval {Q : List ℚ} {c0 c1 c2 : ℚ}
    (h : growingQuadratic Q c0 c1 c2 = true) (x : ℝ) :
    polyEval Q x = c0 + c1 * x + c2 * x ^ 2 := by
  simp only [growingQuadratic, Bool.and_eq_true, decide_eq_true_eq] at h
  have hz := polyEval_zero h.2 x
  rw [polyEval_add, polyEval_scale] at hz
  simp only [polyEval, Rat.cast_neg, Rat.cast_one, mul_zero, add_zero] at hz
  linarith

/-- The checks of the antiderivative with `erfi`: the exponent is a quadratic
that grows, the polynomial is `κ` up to a derivative, `γ` is the exponent at
its vertex `w`, `δ` the reciprocal of the curvature, `half` half the constant
and `offset` the vertex negated. -/
def erfiCheck (R P Q : List ℚ) (κ c0 c1 c2 γ δ w half offset : ℚ) : Bool :=
  growingQuadratic Q c0 c1 c2 && gaussPrimitive R P Q κ &&
    decide (γ * (4 * c2) = 4 * c0 * c2 - c1 ^ 2) && decide (δ * c2 = 1) &&
    decide (w * (2 * c2) = -c1) && decide (half * 2 = κ) && decide (offset = -w)

/-- What the checks say of the real functions: the exponential of the
quadratic around its vertex, the constant in front of `erfi`, and the
antiderivative of the rest. -/
private theorem erfi_facts {R P Q : List ℚ} {κ c0 c1 c2 γ δ w half offset : ℚ}
    (h : erfiCheck R P Q κ c0 c1 c2 γ δ w half offset = true) :
    (0 : ℝ) < c2 ∧ 0 ≤ Real.pi * (δ : ℝ) ∧
      (∀ t : ℝ, Real.exp γ * Real.exp ((√(c2 : ℝ) * (t - w)) ^ 2) = Real.exp (polyEval Q t)) ∧
      (half : ℝ) * √(Real.pi * δ) * (2 / √Real.pi * √(c2 : ℝ)) = κ ∧
      gaussPrimitive R P Q κ = true ∧ (offset : ℝ) = -w := by
  simp only [erfiCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hq, hp⟩, hγ⟩, hδ⟩, hw⟩, hh⟩, ho⟩ := h
  have hc2 : (0 : ℚ) < c2 := by
    simp only [growingQuadratic, Bool.and_eq_true, decide_eq_true_eq] at hq
    exact hq.1
  have hcR : (0 : ℝ) < ((c2 : ℚ) : ℝ) := by exact_mod_cast hc2
  have hc : ((c2 : ℚ) : ℝ) ≠ 0 := hcR.ne'
  have hγR : (γ : ℝ) * (4 * c2) = 4 * c0 * c2 - c1 ^ 2 := by exact_mod_cast hγ
  have hδR : (δ : ℝ) * c2 = 1 := by exact_mod_cast hδ
  have hwR : (w : ℝ) * (2 * c2) = -c1 := by exact_mod_cast hw
  have hhR : (half : ℝ) * 2 = κ := by exact_mod_cast hh
  have hoR : (offset : ℝ) = -w := by exact_mod_cast ho
  have hδpos : (0 : ℝ) < δ := by
    have h1 : (0 : ℝ) < δ * c2 := by rw [hδR]; exact one_pos
    exact (pos_iff_pos_of_mul_pos h1).2 hcR
  have hc1 : (c1 : ℝ) = -(w * (2 * c2)) := by linarith
  have hγ' : (γ : ℝ) = c0 - c2 * w ^ 2 := by
    apply mul_right_cancel₀ (show (4 * (c2 : ℝ)) ≠ 0 from mul_ne_zero four_ne_zero hc)
    rw [hγR, hc1]
    ring
  refine ⟨hcR, mul_nonneg Real.pi_pos.le hδpos.le, fun t => ?_, ?_, hp, hoR⟩
  · rw [← Real.exp_add, growingQuadratic_eval hq, mul_pow, Real.sq_sqrt hcR.le, hγ', hc1]
    congr 1
    ring
  · have hds : √(δ : ℝ) * √(c2 : ℝ) = 1 := by
      rw [← Real.sqrt_mul hδpos.le, hδR, Real.sqrt_one]
    have hne : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
    rw [Real.sqrt_mul Real.pi_pos.le]
    field_simp
    linear_combination (2 * (half : ℝ) * √Real.pi) * hds + √Real.pi * hhR

/-- The antiderivative between two bounds. -/
private theorem erfi_deriv {R P Q : List ℚ} {κ c0 c1 c2 γ δ w half offset : ℚ}
    (h : erfiCheck R P Q κ c0 c1 c2 γ δ w half offset = true) (x : ℝ) :
    HasDerivAt (fun t : ℝ => polyEval R t * Real.exp (polyEval Q t) +
        half * (Real.exp γ * √(Real.pi * δ)) * Functions.erfiR.value (√(c2 : ℝ) * (t + offset)))
      (polyEval P x * Real.exp (polyEval Q x)) x := by
  obtain ⟨_, _, hC, hB, hp, ho⟩ := erfi_facts h
  have hin : HasDerivAt (fun t : ℝ => √(c2 : ℝ) * (t + offset)) (√(c2 : ℝ) * 1) x :=
    ((hasDerivAt_id x).add_const (offset : ℝ)).const_mul _
  have h2 := ((erfi_hasDerivAt (√(c2 : ℝ) * (x + offset))).comp x hin).const_mul
    ((half : ℝ) * (Real.exp γ * √(Real.pi * δ)))
  refine ((gaussPrimitive_deriv hp x).add h2).congr_deriv ?_
  have hC' := hC x
  rw [show (x : ℝ) - w = x + offset by rw [ho]; ring] at hC'
  linear_combination (Real.exp γ * Real.exp ((√(c2 : ℝ) * (x + offset)) ^ 2)) * hB + (κ : ℝ) * hC'

/-- The antiderivative at a bound: `k·(exp(g)·√(π·d))·erfi(√s·(o + n))` after
the antiderivative of the rest. -/
noncomputable def erfiBetween (GR : Option ℝ → Option ℝ) (k g d pi s n o : Option ℝ) : Option ℝ :=
  Value.add (GR o) (Value.mul
    (Value.mul k (Value.mul (Functions.expR.apply g) (Functions.sqrtR.apply (Value.mul pi d))))
    (Functions.erfiR.apply (Value.mul (Functions.sqrtR.apply s) (Value.add o n))))

/-- The literals of such an antiderivative. -/
private theorem erfi_literals {R P Q : List ℚ} {κ c0 c1 c2 γ δ w half offset : ℚ}
    (h : erfiCheck R P Q κ c0 c1 c2 γ δ w half offset = true) {k g d pi s n : Option ℝ}
    (hk : k = some (Numeric.denote (s := .real) half))
    (hg : g = some (Numeric.denote (s := .real) γ)) (hd : d = some (Numeric.denote (s := .real) δ))
    (hpi : pi = some Functions.pi) (hs : s = some (Numeric.denote (s := .real) c2))
    (hn : n = some (Numeric.denote (s := .real) offset)) :
    Value.mul k (Value.mul (Functions.expR.apply g) (Functions.sqrtR.apply (Value.mul pi d))) =
        some ((half : ℝ) * (Real.exp γ * √(Real.pi * δ))) ∧
      Functions.sqrtR.apply s = some (√(c2 : ℝ)) ∧ n = some ((offset : ℚ) : ℝ) := by
  obtain ⟨hσ, hpos, _⟩ := erfi_facts h
  refine ⟨?_, ?_, ?_⟩
  · rw [hk, hg, hd, hpi]
    simp [Value.mul, Function1.apply, Functions.expR, Functions.sqrtR, Functions.pi,
      Numeric.denote, hpos]
  · rw [hs]
    simp [Function1.apply, Functions.sqrtR, Numeric.denote, hσ.le]
  · rw [hn]
    simp [Numeric.denote]

/-- Between two bounds, with the error function at an imaginary argument. -/
theorem IntervalTerms.erfi {a b m : Option ℝ} {v : ℝ → Option ℝ} {GR : Option ℝ → Option ℝ}
    {R P Q : List ℚ} (κ c0 c1 c2 γ δ w half offset : ℚ) (hv : EventualExp ⊤ v P Q)
    (hGR : EventualExp ⊤ (fun t => GR (some t)) R Q)
    (h : erfiCheck R P Q κ c0 c1 c2 γ δ w half offset = true) {k g d pi s n : Option ℝ}
    (hk : k = some (Numeric.denote (s := .real) half))
    (hg : g = some (Numeric.denote (s := .real) γ)) (hd : d = some (Numeric.denote (s := .real) δ))
    (hpi : pi = some Functions.pi) (hs : s = some (Numeric.denote (s := .real) c2))
    (hn : n = some (Numeric.denote (s := .real) offset)) :
    IntervalTerms a b m v (Value.add (erfiBetween GR k g d pi s n b)
      (Value.mul m (erfiBetween GR k g d pi s n a))) := by
  obtain ⟨hK, hS, hN⟩ := erfi_literals h hk hg hd hpi hs hn
  have hc : Continuous fun x : ℝ => polyEval P x * Real.exp (polyEval Q x) :=
    (polyEval_continuous P).mul (Real.continuous_exp.comp (polyEval_continuous Q))
  refine .primitive (G := erfiBetween GR k g d pi s n) (Filter.eventually_top.1 hv)
    (fun t => ?_) hc (erfi_deriv h)
  have hR : GR (some t) = _ := Filter.eventually_top.1 hGR t
  rw [erfiBetween, hR, hK, hS, hN]
  show Value.add (some _) (Value.mul (some _) (Functions.erfiR.apply (some _))) = _
  rw [erfi_apply]
  rfl

/-- The same under a scale that does not mention the axis. -/
theorem IntervalTerms.scaledErfi {a b m : Option ℝ} {v : ℝ → Option ℝ} {c : Option ℝ}
    {GR : Option ℝ → Option ℝ} {R P Q : List ℚ} (κ c0 c1 c2 γ δ w half offset : ℚ)
    (hv : EventualScaled ⊤ v c P Q) (hGR : EventualExp ⊤ (fun t => GR (some t)) R Q)
    (h : erfiCheck R P Q κ c0 c1 c2 γ δ w half offset = true) {k g d pi s n : Option ℝ}
    (hk : k = some (Numeric.denote (s := .real) half))
    (hg : g = some (Numeric.denote (s := .real) γ)) (hd : d = some (Numeric.denote (s := .real) δ))
    (hpi : pi = some Functions.pi) (hs : s = some (Numeric.denote (s := .real) c2))
    (hn : n = some (Numeric.denote (s := .real) offset)) :
    IntervalTerms a b m v (Value.mul c (Value.add (erfiBetween GR k g d pi s n b)
      (Value.mul m (erfiBetween GR k g d pi s n a)))) := by
  obtain ⟨hK, hS, hN⟩ := erfi_literals h hk hg hd hpi hs hn
  have hc : Continuous fun x : ℝ => polyEval P x * Real.exp (polyEval Q x) :=
    (polyEval_continuous P).mul (Real.continuous_exp.comp (polyEval_continuous Q))
  refine .scaledPrimitive (G := erfiBetween GR k g d pi s n) (Filter.eventually_top.1 hv)
    (fun t => ?_) hc (erfi_deriv h)
  have hR : GR (some t) = _ := Filter.eventually_top.1 hGR t
  rw [erfiBetween, hR, hK, hS, hN]
  show Value.add (some _) (Value.mul (some _) (Functions.erfiR.apply (some _))) = _
  rw [erfi_apply]
  rfl

end QSym.Distribution.StepSource
