import QSym.DistributionGaussianCurvature
import QSym.DistributionGaussianGrowth

/-! Between two bounds, a polynomial in front of the exponential of a
quadratic whose curvature is a term that does not mention the axis.

Between two bounds the integrand is integrable whatever the curvature is, and
its integral has three forms. Where the curvature is negative the
exponential of the quadratic has the error function around its vertex for an
antiderivative, and where it is positive `erfi`, the error function at an
imaginary argument: with `Q = c₀ + c₁·x + c₂·x²`,

    ∫ exp(Q) = 1/2·exp(c₀ - c₁²/(4·c₂))·√(π/(-c₂))·erf(√(-c₂)·(x + c₁/(2·c₂)))

and the same with `√(π/c₂)`, `erfi` and `√c₂`. Where the curvature is zero
the exponent is linear, and the integral is that of another value, the same
polynomial in front of the exponential of `c₀ + c₁·x`: it is a term with its
own evidence. The three stand under the masks of the sign.

A polynomial `P` in front is `κ + R' + Q'·R` wherever the curvature is not
zero, as beyond a single bound: `R·exp(Q)` at the bounds and `κ` times the
integral of the exponential. -/

noncomputable section
namespace QSym.Distribution.StepSource
open MeasureTheory Set Filter Topology

/-- The constant in front of `erfi`:
`k·(exp(c₀ + (g·c₂⁻¹)·(c₁·c₁))·√(π·c₂⁻¹))`. -/
noncomputable def growthConstant (c0 c1 c2 k g pi : Option ℝ) : Option ℝ :=
  Value.mul k (Value.mul
    (Functions.expR.apply
      (Value.add c0 (Value.mul (Value.mul g (Value.inv c2)) (Value.mul c1 c1))))
    (Functions.sqrtR.apply (Value.mul pi (Value.inv c2))))

/-- A bound less the vertex of the quadratic: `o + (h·c₂⁻¹)·c₁`. -/
noncomputable def vertexShift (c1 c2 h o : Option ℝ) : Option ℝ :=
  Value.add o (Value.mul (Value.mul h (Value.inv c2)) c1)

/-- The integral of the exponential of the quadratic between two bounds,
where the curvature is not zero, times twice `k`: the difference of the error
function under the mask of a negative curvature, plus the difference of
`erfi` under the mask of a positive one. -/
noncomputable def signGauss (c0 c1 c2 k g m h z pi a b : Option ℝ) : Option ℝ :=
  Value.add
    (Value.mask (Value.lt c2 z) (Value.mul (curvatureConstant c0 c1 c2 k g m pi)
      (Value.add
        (Functions.erfR.apply (Value.mul (Functions.sqrtR.apply (Value.mul m c2))
          (vertexShift c1 c2 h b)))
        (Value.mul m (Functions.erfR.apply (Value.mul (Functions.sqrtR.apply (Value.mul m c2))
          (vertexShift c1 c2 h a)))))))
    (Value.mask (Value.lt z c2) (Value.mul (growthConstant c0 c1 c2 k g pi)
      (Value.add
        (Functions.erfiR.apply (Value.mul (Functions.sqrtR.apply c2) (vertexShift c1 c2 h b)))
        (Value.mul m (Functions.erfiR.apply (Value.mul (Functions.sqrtR.apply c2)
          (vertexShift c1 c2 h a)))))))

/-- Twice an antiderivative of `exp(α + β·t + c·t²)` where the curvature is
not zero. -/
def gaussSign (α β c t : ℝ) : ℝ :=
  if c < 0 then
    Real.exp (α + -1 / 4 * c⁻¹ * (β * β)) * √(Real.pi * (-1 * c⁻¹)) *
      Functions.erfR.value (√(-1 * c) * (t + 1 / 2 * c⁻¹ * β))
  else
    Real.exp (α + -1 / 4 * c⁻¹ * (β * β)) * √(Real.pi * c⁻¹) *
      Functions.erfiR.value (√c * (t + 1 / 2 * c⁻¹ * β))

theorem gaussSign_hasDerivAt (α β : ℝ) {c : ℝ} (hc : c ≠ 0) (x : ℝ) :
    HasDerivAt (gaussSign α β c) (2 * Real.exp (α + β * x + c * x ^ 2)) x := by
  have hπ : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hcc : c * c⁻¹ = 1 := mul_inv_cancel₀ hc
  have key : ∀ A R p B s : ℝ, R * s = p → p * p⁻¹ = 1 →
      A * R * (2 * p⁻¹ * B * s) = 2 * (A * B) := fun A R p B s h1 h2 => by
    linear_combination (2 * p⁻¹ * A * B) * h1 + (2 * A * B) * h2
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · have hfun : gaussSign α β c = fun t =>
        Real.exp (α + -1 / 4 * c⁻¹ * (β * β)) * √(Real.pi * (-1 * c⁻¹)) *
          Functions.erfR.value (√(-1 * c) * (t + 1 / 2 * c⁻¹ * β)) := by
      funext t
      simp [gaussSign, hneg]
    rw [hfun]
    have hinv : c⁻¹ < 0 := inv_lt_zero.2 hneg
    have hnn : (0 : ℝ) ≤ -1 * c := by linarith
    have hs : √(-1 * c) * √(-1 * c) = -1 * c := Real.mul_self_sqrt hnn
    have hroot : √(Real.pi * (-1 * c⁻¹)) * √(-1 * c) = √Real.pi := by
      rw [← Real.sqrt_mul (mul_nonneg Real.pi_pos.le (by linarith))]
      congr 1
      linear_combination Real.pi * hcc
    have hexp : Real.exp (α + -1 / 4 * c⁻¹ * (β * β)) *
        Real.exp (-(√(-1 * c) * (x + 1 / 2 * c⁻¹ * β)) ^ 2) =
        Real.exp (α + β * x + c * x ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      rw [mul_pow, sq (√(-1 * c)), hs]
      linear_combination (β * x + 1 / 4 * c⁻¹ * β * β) * hcc
    have hu : HasDerivAt (fun t : ℝ => √(-1 * c) * (t + 1 / 2 * c⁻¹ * β)) (√(-1 * c)) x := by
      simpa using ((hasDerivAt_id x).add_const (1 / 2 * c⁻¹ * β)).const_mul (√(-1 * c))
    have he := (erf_hasDerivAt (√(-1 * c) * (x + 1 / 2 * c⁻¹ * β))).comp x hu
    refine (he.const_mul (Real.exp (α + -1 / 4 * c⁻¹ * (β * β)) *
      √(Real.pi * (-1 * c⁻¹)))).congr_deriv ?_
    rw [← hexp, div_eq_mul_inv]
    exact key _ _ _ _ _ hroot (mul_inv_cancel₀ hπ)
  · have hfun : gaussSign α β c = fun t =>
        Real.exp (α + -1 / 4 * c⁻¹ * (β * β)) * √(Real.pi * c⁻¹) *
          Functions.erfiR.value (√c * (t + 1 / 2 * c⁻¹ * β)) := by
      funext t
      simp [gaussSign, not_lt.2 hpos.le]
    rw [hfun]
    have hinv : 0 < c⁻¹ := inv_pos.2 hpos
    have hs : √c * √c = c := Real.mul_self_sqrt hpos.le
    have hroot : √(Real.pi * c⁻¹) * √c = √Real.pi := by
      rw [← Real.sqrt_mul (mul_nonneg Real.pi_pos.le hinv.le)]
      congr 1
      linear_combination Real.pi * hcc
    have hexp : Real.exp (α + -1 / 4 * c⁻¹ * (β * β)) *
        Real.exp ((√c * (x + 1 / 2 * c⁻¹ * β)) ^ 2) = Real.exp (α + β * x + c * x ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      rw [mul_pow, sq (√c), hs]
      linear_combination (β * x + 1 / 4 * c⁻¹ * β * β) * hcc
    have hu : HasDerivAt (fun t : ℝ => √c * (t + 1 / 2 * c⁻¹ * β)) (√c) x := by
      simpa using ((hasDerivAt_id x).add_const (1 / 2 * c⁻¹ * β)).const_mul (√c)
    have he := (erfi_hasDerivAt (√c * (x + 1 / 2 * c⁻¹ * β))).comp x hu
    refine (he.const_mul (Real.exp (α + -1 / 4 * c⁻¹ * (β * β)) *
      √(Real.pi * c⁻¹))).congr_deriv ?_
    rw [← hexp, div_eq_mul_inv]
    exact key _ _ _ _ _ hroot (mul_inv_cancel₀ hπ)

/-- The masked sum at real coefficients and bounds, with the literal minus
one of the frontend. -/
theorem signGauss_some {half : ℚ} (α β : ℝ) {c : ℝ} (hc : c ≠ 0) {k g h z pi : Option ℝ}
    (hk : k = some (Numeric.denote (s := .real) half))
    (hg : g = some (Numeric.denote (s := .real) (-1 / 4 : ℚ)))
    (hh : h = some (Numeric.denote (s := .real) (1 / 2 : ℚ)))
    (hz : z = some (Numeric.denote (s := .real) (0 : ℚ))) (hpi : pi = some Functions.pi)
    (l u : ℝ) :
    signGauss (some α) (some β) (some c) k g (some (-1 : ℝ)) h z pi (some l) (some u) =
      some ((half : ℝ) * (gaussSign α β c u - gaussSign α β c l)) := by
  have hH : h = some ((1 / 2 : ℝ)) := by rw [hh]; simp [Numeric.denote]
  have hZ : z = some (0 : ℝ) := by rw [hz]; simp [Numeric.denote]
  have hshift : ∀ t : ℝ, vertexShift (some β) (some c) h (some t) =
      some (t + 1 / 2 * c⁻¹ * β) := fun t => by
    rw [hH]
    simp [vertexShift, Value.add, Value.mul, Value.inv, hc]
  have hM : (some (-1 : ℝ)) = some (Numeric.denote (s := .real) (-1 : ℚ)) := by
    simp [Numeric.denote]
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · obtain ⟨hK, hRt⟩ := (curvatureConstant_values α β hc hk hg hM hpi).1 hneg
    have h1 : Value.lt (some c) (some (0 : ℝ)) = some true := by simp [Value.lt, hneg]
    have h2 : Value.lt (some (0 : ℝ)) (some c) = some false := by
      simp [Value.lt, not_lt.2 hneg.le]
    rw [signGauss, hK, hRt, hshift, hshift, hZ, h1, h2]
    simp only [Value.mask, Value.mul, Value.add, erf_apply, gaussSign, if_pos hneg,
      Option.some.injEq]
    ring
  · have hinv : 0 < c⁻¹ := inv_pos.2 hpos
    have hK : growthConstant (some α) (some β) (some c) k g pi =
        some ((half : ℝ) * (Real.exp (α + -1 / 4 * c⁻¹ * (β * β)) * √(Real.pi * c⁻¹))) := by
      rw [growthConstant, hk, hg, hpi]
      simp [Value.mul, Value.add, Value.inv, hc, Function1.apply, Functions.expR,
        Functions.sqrtR, Functions.pi, Numeric.denote, mul_nonneg Real.pi_pos.le hinv.le]
    have hRt : Functions.sqrtR.apply (some c) = some (√c) := by
      simp [Function1.apply, Functions.sqrtR, hpos.le]
    have h1 : Value.lt (some c) (some (0 : ℝ)) = some false := by
      simp [Value.lt, not_lt.2 hpos.le]
    have h2 : Value.lt (some (0 : ℝ)) (some c) = some true := by simp [Value.lt, hpos]
    rw [signGauss, hK, hRt, hshift, hshift, hZ, h1, h2]
    simp only [Value.mask, Value.mul, Value.add, erfi_apply, gaussSign,
      if_neg (not_lt.2 hpos.le), Option.some.injEq]
    ring

/-- It is undefined where a coefficient is and the curvature is not zero. -/
theorem signGauss_missing {c0 c1 : Option ℝ} {c : ℝ} (hc : c ≠ 0) (k g m h pi a b : Option ℝ)
    {z : Option ℝ} (hz : z = some (Numeric.denote (s := .real) (0 : ℚ)))
    (hm : c0 = none ∨ c1 = none) : signGauss c0 c1 (some c) k g m h z pi a b = none := by
  have hZ : z = some (0 : ℝ) := by rw [hz]; simp [Numeric.denote]
  have hmiss : c0 = none ∨ c1 = none ∨ (some c : Option ℝ) = none :=
    hm.elim Or.inl fun h1 => Or.inr (Or.inl h1)
  have hK : curvatureConstant c0 c1 (some c) k g m pi = none :=
    curvatureConstant_undefined k g m pi hmiss
  have hG : growthConstant c0 c1 (some c) k g pi = none := by
    have hexp : Functions.expR.apply
        (Value.add c0 (Value.mul (Value.mul g (Value.inv (some c))) (Value.mul c1 c1))) = none := by
      rcases hm with rfl | rfl
      · rfl
      · cases c0 <;> cases Value.mul g (Value.inv (some c)) <;> rfl
    rw [growthConstant, hexp]
    cases k <;> rfl
  rw [signGauss, hK, hG, hZ]
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · have h1 : Value.lt (some c) (some (0 : ℝ)) = some true := by simp [Value.lt, hneg]
    rw [h1]
    rfl
  · have h1 : Value.lt (some c) (some (0 : ℝ)) = some false := by
      simp [Value.lt, not_lt.2 hpos.le]
    have h2 : Value.lt (some (0 : ℝ)) (some c) = some true := by simp [Value.lt, hpos]
    rw [h1, h2]
    rfl

/-- Without a curvature the value is the other one, with the linear exponent. -/
theorem sign_flat {v v₀ : ℝ → Option ℝ} {S : Option (Option ℝ)} {P : List ℚ}
    {E E₀ : ℝ → Option ℝ} {c0 c1 : Option ℝ} (hv : Bell v S none P (some E))
    (hE : Quadratic E (some c0) (some c1) (some (some (0 : ℝ))))
    (hv₀ : Bell v₀ S none P (some E₀))
    (hE₀ : ∀ x, E₀ x = Value.add c0 (Value.mul c1 (some x))) : v = v₀ := by
  funext x
  have hEx : E x = E₀ x := by
    rw [hE.equation, hE₀]
    cases c0 <;> cases c1 <;> simp [coefValue, Value.add, Value.mul]
  have h1 : v x = scaleBy S (Value.mul (some (polyEval P x)) (Functions.expR.apply (E x))) :=
    hv.plain x
  have h2 : v₀ x = scaleBy S (Value.mul (some (polyEval P x)) (Functions.expR.apply (E₀ x))) :=
    hv₀.plain x
  rw [h1, h2, hEx]

/-- The exponent at real coefficients. -/
private theorem sign_exponent {E : ℝ → Option ℝ} {α β c : ℝ}
    (hE : Quadratic E (some (some α)) (some (some β)) (some (some c))) (x : ℝ) :
    E x = some (α + β * x + c * x ^ 2) := by
  rw [hE.equation]
  show some (α + (β * x + c * x ^ 2)) = _
  congr 1
  ring

/-- A constant in front: the masked sum under the scale, plus the integral
of the value without a curvature under the mask of a curvature that is zero. -/
theorem IntervalTerms.curvature {a b m : Option ℝ} {v v₀ : ℝ → Option ℝ}
    {S : Option (Option ℝ)} {P : List ℚ} {E E₀ : ℝ → Option ℝ} {c0 c1 c2 out₀ : Option ℝ}
    (κ half : ℚ) (hv : Bell v S none P (some E))
    (hE : Quadratic E (some c0) (some c1) (some c2))
    (hP : curvatureHalfCheck P κ half = true) (hv₀ : Bell v₀ S none P (some E₀))
    (hE₀ : ∀ x, E₀ x = Value.add c0 (Value.mul c1 (some x)))
    {k g h z pi : Option ℝ} (hk : k = some (Numeric.denote (s := .real) half))
    (hg : g = some (Numeric.denote (s := .real) (-1 / 4 : ℚ)))
    (hh : h = some (Numeric.denote (s := .real) (1 / 2 : ℚ)))
    (hz : z = some (Numeric.denote (s := .real) (0 : ℚ))) (hpi : pi = some Functions.pi)
    (hZ : IntervalTerms a b m v₀ out₀) :
    IntervalTerms a b m v (Value.add (scaleBy S (signGauss c0 c1 c2 k g m h z pi a b))
      (Value.mask (Value.not (Value.nonzero c2)) out₀)) := by
  simp only [curvatureHalfCheck, rateCheck, Bool.and_eq_true, decide_eq_true_eq] at hP
  obtain ⟨⟨hzero, _⟩, hhalf⟩ := hP
  have hPx : ∀ x : ℝ, polyEval P x = κ := fun x => by
    have h0 := polyEval_zero hzero x
    rw [polyEval_add, polyEval_scale] at h0
    simp only [polyEval] at h0
    push_cast at h0
    linarith
  have hhalfR : (half : ℝ) * 2 = κ := by exact_mod_cast hhalf
  have hvx : ∀ x, v x = scaleBy S (Value.mul (some (polyEval P x))
      (Functions.expR.apply (E x))) := fun x => hv.plain x
  have hnone : scaleBy S none = none := by
    rcases S with _ | _ | s <;> rfl
  rcases c2 with _ | c
  · refine .missing (fun x => ?_) (fun _ _ _ _ _ => ?_)
    · rw [hvx, hE.missing (Or.inr (Or.inr rfl)) x]
      exact hnone
    · cases scaleBy S (signGauss c0 c1 none k g m h z pi a b) <;> rfl
  by_cases hc : c = 0
  · subst hc
    have hflat : v = v₀ := sign_flat hv hE hv₀ hE₀
    have hZ0 : z = some (0 : ℝ) := by rw [hz]; simp [Numeric.denote]
    have hsg : signGauss c0 c1 (some 0) k g m h z pi a b = some 0 := by
      rw [signGauss, hZ0]
      simp [Value.lt, Value.mask, Value.add]
    have hnz : Value.mask (Value.not (Value.nonzero (some (0 : ℝ)))) out₀ = out₀ := by
      simp [Value.nonzero, Value.not, Value.mask]
    rw [hsg, hnz]
    rcases S with _ | _ | s
    · rw [hflat]
      have : Value.add (scaleBy none (some (0 : ℝ))) out₀ = out₀ := by
        cases out₀ <;> simp [scaleBy, Value.add]
      rw [this]
      exact hZ
    · exact .missing (fun x => by rw [hvx]; rfl) (fun _ _ _ _ _ => rfl)
    · rw [hflat]
      have : Value.add (scaleBy (some (some s)) (some (0 : ℝ))) out₀ = out₀ := by
        cases out₀ <;> simp [scaleBy, Value.add, Value.mul]
      rw [this]
      exact hZ
  · have hnz : Value.mask (Value.not (Value.nonzero (some c))) out₀ = some 0 := by
      simp [Value.nonzero, Value.not, Value.mask, hc]
    rw [hnz, Value.add_zero_right]
    have core : IntervalTerms a b m
        (fun x => Value.mul (some (polyEval P x)) (Functions.expR.apply (E x)))
        (signGauss c0 c1 (some c) k g m h z pi a b) := by
      by_cases hund : c0 = none ∨ c1 = none
      · rw [signGauss_missing hc k g m h pi a b hz hund]
        refine IntervalTerms.undefined fun x => ?_
        show Value.mul (some (polyEval P x)) (Functions.expR.apply (E x)) = none
        rw [hE.missing (hund.elim Or.inl fun h1 => Or.inr (Or.inl h1)) x]
        rfl
      · simp only [not_or] at hund
        obtain ⟨h0', h1'⟩ := hund
        obtain ⟨α, rfl⟩ := Option.ne_none_iff_exists'.1 h0'
        obtain ⟨β, rfl⟩ := Option.ne_none_iff_exists'.1 h1'
        refine .value (g := fun x => polyEval P x * Real.exp (α + β * x + c * x ^ 2))
          (fun x => ?_) ?_ (fun l r ha hb hm => ?_)
        · show Value.mul (some (polyEval P x)) (Functions.expR.apply (E x)) = _
          rw [sign_exponent hE]
          simp [Value.mul, Function1.apply, Functions.expR]
        · exact (polyEval_continuous P).mul (Real.continuous_exp.comp (by fun_prop))
        · subst ha hb hm
          have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => (half : ℝ) * gaussSign α β c t)
              (polyEval P x * Real.exp (α + β * x + c * x ^ 2)) x := fun x => by
            refine ((gaussSign_hasDerivAt α β hc x).const_mul (half : ℝ)).congr_deriv ?_
            rw [hPx, ← hhalfR]
            ring
          have hcont : Continuous fun x : ℝ => polyEval P x * Real.exp (α + β * x + c * x ^ 2) :=
            (polyEval_continuous P).mul (Real.continuous_exp.comp (by fun_prop))
          rw [signGauss_some α β hc hk hg hh hz hpi l r,
            intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
              (hcont.intervalIntegrable _ _)]
          congr 1
          ring
    have hv' : v = fun x => scaleBy S
        (Value.mul (some (polyEval P x)) (Functions.expR.apply (E x))) := funext hvx
    rw [hv']
    rcases S with _ | cS
    · exact core
    · exact .factor cS core

/-- A polynomial in front: where the curvature is not zero, `R·exp(Q)` at the
bounds and `κ` times the masked sum, under the scale; plus the integral of
the value without a curvature under the mask of a curvature that is zero.
`kb` and `ka` are `R` at the bounds and `kk` is `κ`. -/
theorem IntervalTerms.curvaturePolynomial {a b m : Option ℝ} {v v₀ : ℝ → Option ℝ}
    {S : Option (Option ℝ)} {P : List ℚ} {E E₀ : ℝ → Option ℝ} {c0 c1 c2 out₀ : Option ℝ}
    (central : Bool) (K : List (List ℚ)) (Rs : List (List (List ℚ)))
    (hv : Bell v S none P (some E)) (hE : Quadratic E (some c0) (some c1) (some c2))
    (hP : curvaturePolynomialCheck P K Rs = true)
    (hcen : central = true → c1 = some (Numeric.denote (s := .real) (0 : ℚ)))
    (hv₀ : Bell v₀ S none P (some E₀))
    (hE₀ : ∀ x, E₀ x = Value.add c0 (Value.mul c1 (some x)))
    {k g h u z pi kb ka kk : Option ℝ} {msb msa msk : List (Option ℝ)}
    (hmb : MomentTerms b (momentCoefs c1
      (restCoefs (Value.mul u (Value.inv c2)) (centralRest central Rs) 0) (centralRest central Rs))
      (centralRest central Rs).flatten msb) (hkb : Sums msb kb)
    (hma : MomentTerms a (momentCoefs c1
      (restCoefs (Value.mul u (Value.inv c2)) (centralRest central Rs) 0) (centralRest central Rs))
      (centralRest central Rs).flatten msa) (hka : Sums msa ka)
    (hmk : MomentTerms c1 (curvatureCoefs (Value.mul u (Value.inv c2)) K 0) K msk)
    (hkk : Sums msk kk)
    (hk : k = some (Numeric.denote (s := .real) (1 / 2 : ℚ)))
    (hg : g = some (Numeric.denote (s := .real) (-1 / 4 : ℚ)))
    (hh : h = some (Numeric.denote (s := .real) (1 / 2 : ℚ)))
    (hu : u = some (Numeric.denote (s := .real) (-1 / 2 : ℚ)))
    (hz : z = some (Numeric.denote (s := .real) (0 : ℚ))) (hpi : pi = some Functions.pi)
    (hZ : IntervalTerms a b m v₀ out₀) :
    IntervalTerms a b m v (Value.add
      (Value.mask (Value.nonzero c2) (scaleBy S (Value.add
        (Value.add (Value.mul kb (symErfExp c0 c1 c2 b))
          (Value.mul m (Value.mul ka (symErfExp c0 c1 c2 a))))
        (Value.mul kk (signGauss c0 c1 c2 k g m h z pi a b)))))
      (Value.mask (Value.not (Value.nonzero c2)) out₀)) := by
  simp only [curvaturePolynomialCheck, Bool.and_eq_true, Bool.not_eq_true'] at hP
  obtain ⟨_, hR⟩ := hP
  have hvx : ∀ x, v x = scaleBy S (Value.mul (some (polyEval P x))
      (Functions.expR.apply (E x))) := fun x => hv.plain x
  have hnone : scaleBy S none = none := by
    rcases S with _ | _ | s <;> rfl
  rcases c2 with _ | c
  · refine .missing (fun x => ?_) (fun _ _ _ _ _ => rfl)
    rw [hvx, hE.missing (Or.inr (Or.inr rfl)) x]
    exact hnone
  by_cases hc : c = 0
  · subst hc
    have hflat : v = v₀ := sign_flat hv hE hv₀ hE₀
    have hout : ∀ X : Option ℝ, Value.add (Value.mask (Value.nonzero (some (0 : ℝ))) X)
        (Value.mask (Value.not (Value.nonzero (some (0 : ℝ)))) out₀) = out₀ := fun X => by
      cases out₀ <;> simp [Value.nonzero, Value.not, Value.mask, Value.add]
    rw [hout, hflat]
    exact hZ
  · have hout : ∀ X : Option ℝ, Value.add (Value.mask (Value.nonzero (some c)) X)
        (Value.mask (Value.not (Value.nonzero (some c))) out₀) = X := fun X => by
      cases X <;> simp [Value.nonzero, Value.not, Value.mask, Value.add, hc]
    rw [hout]
    have core : IntervalTerms a b m
        (fun x => Value.mul (some (polyEval P x)) (Functions.expR.apply (E x)))
        (Value.add
          (Value.add (Value.mul kb (symErfExp c0 c1 (some c) b))
            (Value.mul m (Value.mul ka (symErfExp c0 c1 (some c) a))))
          (Value.mul kk (signGauss c0 c1 (some c) k g m h z pi a b))) := by
      by_cases hund : c0 = none ∨ c1 = none
      · refine .missing (fun x => ?_) (fun l r _ hb _ => ?_)
        · show Value.mul (some (polyEval P x)) (Functions.expR.apply (E x)) = none
          rw [hE.missing (hund.elim Or.inl fun h1 => Or.inr (Or.inl h1)) x]
          rfl
        · rw [quadraticExp_missing (o := b)
            (hund.elim Or.inl fun h1 => Or.inr (Or.inl h1))]
          cases kb <;> rfl
      · simp only [not_or] at hund
        obtain ⟨h0', h1'⟩ := hund
        obtain ⟨α, rfl⟩ := Option.ne_none_iff_exists'.1 h0'
        obtain ⟨β, rfl⟩ := Option.ne_none_iff_exists'.1 h1'
        have hcont : Continuous fun x : ℝ => polyEval P x * Real.exp (α + β * x + c * x ^ 2) :=
          (polyEval_continuous P).mul (Real.continuous_exp.comp (by fun_prop))
        refine .value (g := fun x => polyEval P x * Real.exp (α + β * x + c * x ^ 2))
          (fun x => ?_) hcont (fun l r ha hb hm => ?_)
        · show Value.mul (some (polyEval P x)) (Functions.expR.apply (E x)) = _
          rw [sign_exponent hE]
          simp [Value.mul, Function1.apply, Functions.expR]
        · subst ha hb hm
          have hη : -1 / (2 * c) * (2 * c) = -1 := by field_simp
          have hw : Value.mul u (Value.inv (some c)) = some (-1 / (2 * c)) := by
            rw [hu]
            simp [Value.mul, Value.inv, hc, Numeric.denote]
            field_simp
          have hkb' := central_sum central hcen hmb hkb r β (-1 / (2 * c)) rfl rfl hw
          have hka' := central_sum central hcen hma hka l β (-1 / (2 * c)) rfl rfl hw
          have hkk' := moments_sum hmk hkk β (-1 / (2 * c)) rfl hw
          have hderiv : ∀ x : ℝ, HasDerivAt
              (fun t : ℝ => -1 / (2 * c) * poly3Eval Rs t β (-1 / (2 * c)) *
                  Real.exp (α + β * t + c * t ^ 2) +
                poly2Eval K β (-1 / (2 * c)) * ((1 / 2 : ℝ) * gaussSign α β c t))
              (polyEval P x * Real.exp (α + β * x + c * x ^ 2)) x := fun x => by
            have h1 := curvatureRest_deriv hR α β hη x
            have h2 := ((gaussSign_hasDerivAt α β hc x).const_mul (1 / 2 : ℝ)).const_mul
              (poly2Eval K β (-1 / (2 * c)))
            refine (h1.add h2).congr_deriv ?_
            ring
          rw [hkb', hka', hkk', signGauss_some α β hc hk hg hh hz hpi l r, quadraticExp_some,
            quadraticExp_some,
            intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
              (hcont.intervalIntegrable _ _)]
          simp only [Value.mul, Value.add, Option.some.injEq]
          push_cast
          ring
    have hv' : v = fun x => scaleBy S
        (Value.mul (some (polyEval P x)) (Functions.expR.apply (E x))) := funext hvx
    rw [hv']
    rcases S with _ | cS
    · exact core
    · exact .factor cS core

end QSym.Distribution.StepSource
