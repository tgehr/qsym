import QSym.DistributionCauchy

/-! A positive quadratic raised to negative half-integral powers.
The primitive is expressed in terms of the bounded coordinate x/√(x²+a).
Masks for the cut and the value of any external factors stay strict. -/
noncomputable section
namespace QSym.Distribution.StepSource.QuadraticKernel
open Set Filter MeasureTheory
open scoped Topology

private def kernel (a : ℝ) (b : Bool) (x : ℝ) :=
  let q := x^2 + a
  a * √a / (q * √q) * if b then a / q else 1

private def mass (a : ℝ) (b : Bool) := (if b then 4/3 else 2) * √a

private def primitive (a : ℝ) (b : Bool) (x : ℝ) :=
  mass a b * (x / √(x^2+a) * (1/2 + if b then a/4 / (x^2+a) else 0))

private theorem derivative {a : ℝ} (ha : 0 < a) (b : Bool) (x : ℝ) :
    HasDerivAt (primitive a b) (kernel a b x) x := by
  have hp : 0 < x^2 + a := by positivity
  have hx := hasDerivAt_id' x
  have hq : HasDerivAt (fun t : ℝ => t^2 + a) (2*x) x := by
    simpa using (hx.pow 2).add_const a
  have hs := hq.sqrt hp.ne'
  have hsn := (Real.sqrt_pos.mpr hp).ne'
  have hu : HasDerivAt (fun t : ℝ => t / √(t^2+a)) (a / ((x^2+a)*√(x^2+a))) x := by
    convert hx.div hs hsn using 1
    field_simp
    linear_combination -2 * ((x^2+a)*√(x^2+a)) * (Real.sq_sqrt hp.le)
  cases b
  · convert ((hu.mul_const (1/2 + 0)).const_mul (mass a false)) using 1
    simp only [kernel, mass, Bool.false_eq_true, if_false]
    ring
  · have h := ((hasDerivAt_const x (a/4)).div hq hp.ne').const_add (1/2)
    convert ((hu.mul h).const_mul (mass a true)) using 1
    simp only [kernel, mass, if_true]
    field_simp
    ring

private theorem limits {a : ℝ} (ha : 0 < a) (b : Bool) :
    Tendsto (primitive a b) atBot (𝓝 (-(mass a b/2))) ∧
    Tendsto (primitive a b) atTop (𝓝 (mass a b/2)) := by
  have inf := tendsto_pow_atTop (α := ℝ) (by decide : (2 : ℕ) ≠ 0)
  have hz : Tendsto (fun x : ℝ => 1 + a / x^2) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := a)).div_atTop inf).const_add (1:ℝ)
  have hu : Tendsto (fun x : ℝ => x / √(x^2+a)) atTop (𝓝 1) := by
    have hs := hz.sqrt.inv₀ (by simp)
    simp only [Real.sqrt_one, inv_one] at hs
    refine hs.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [show 1 + a / x^2 = (x^2+a) / x^2 by field_simp, Real.sqrt_div (by positivity),
      Real.sqrt_sq hx.le, inv_div]
  have h : Tendsto (fun x : ℝ => if b then a/4 / (x^2+a) else 0) atTop (𝓝 0) := by
    cases b
    · exact tendsto_const_nhds
    · exact (tendsto_const_nhds (x := a/4)).div_atTop (inf.atTop_add (tendsto_const_nhds (x := a)))
  have ht : Tendsto (primitive a b) atTop (𝓝 (mass a b/2)) := by
    unfold primitive
    simpa [div_eq_mul_inv, one_div] using (hu.mul (h.const_add (1/2 : ℝ))).const_mul (mass a b)
  refine ⟨?_, ht⟩
  unfold primitive
  simpa [Function.comp_def, primitive, neg_div] using (ht.comp tendsto_neg_atBot_atTop).neg

private theorem bound {a : ℝ} (ha : 0 < a) (b : Bool) (x : ℝ) :
    0 ≤ kernel a b x ∧ kernel a b x * √(x^2+a) ≤ √a * (1 + x^2 / a)⁻¹ := by
  have hp : 0 < x^2+a := by positivity
  have h : (if b then a / (x^2+a) else 1) ≤ 1 := by
    split
    · exact (div_le_one hp).mpr (by linarith [sq_nonneg x])
    · exact le_rfl
  dsimp [kernel]
  constructor
  · split <;> positivity
  · refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)) ?_
    apply le_of_eq
    field_simp
    ring

private theorem finite {a : ℝ} (ha : 0 < a) (b : Bool) :
    Integrable (kernel a b) ∧ Integrable (fun x => kernel a b x * x) := by
  have hi : Integrable (fun x : ℝ => (1 + x^2 / a)⁻¹) := by
    have h := integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero (Real.sqrt_pos.mpr ha).ne')
    simpa [mul_pow, inv_pow, Real.sq_sqrt ha.le, div_eq_mul_inv, mul_comm] using h
  have hc : Continuous (kernel a b) := by unfold kernel; cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> fun_prop (disch := intros; positivity)
  constructor
  · refine hi.mono' hc.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    obtain ⟨nn, est⟩ := bound ha b x
    rw [Real.norm_eq_abs, abs_of_nonneg nn]
    exact le_of_mul_le_mul_right (le_trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg x))) nn)
      (by rwa [mul_comm (√a)] at est)) (Real.sqrt_pos.mpr ha)
  · refine (hi.const_mul (√a)).mono' (hc.mul continuous_id).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    obtain ⟨nn, est⟩ := bound ha b x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg nn]
    have h : |x| ≤ √(x^2+a) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right ha.le)
    exact le_trans (mul_le_mul_of_nonneg_left h nn) est

private theorem kernel_eq {a : ℝ} (ha : 0 < a) (b : Bool) (x : ℝ) :
    ((1 + a⁻¹*x^2) ^ (if b then (5/2:ℝ) else 3/2))⁻¹ = kernel a b x := by
  have hp : 0 < x^2+a := by positivity
  rw [show (1 + a⁻¹*x^2) = (x^2+a)/a by field_simp; ring]
  have hn : 0 < (x^2+a)/a := by positivity
  cases b
  · simp only [Bool.false_eq_true, if_false, kernel]
    rw [show (3/2:ℝ) = 1 + 1/2 by norm_num, Real.rpow_add hn,
      Real.rpow_one, ← Real.sqrt_eq_rpow, Real.sqrt_div hp.le]
    field_simp
  · simp only [if_true, kernel]
    rw [show (5/2:ℝ) = (↑(2:ℕ) : ℝ) + 1/2 by norm_num, Real.rpow_add hn,
      Real.rpow_natCast, ← Real.sqrt_eq_rpow, Real.sqrt_div hp.le]
    field_simp
    ring

structure Source (a : ℚ) (b m : Bool) (f : ℝ → Option ℝ) (c : Option ℝ) : Prop where
  pos : (0:ℝ) < a
  point : ∀ x, f x = Value.mul c (some (if m then kernel a b x * x else kernel a b x))

theorem bare (a : ℚ) (b : Bool) {f p} (src : PolynomialOn (fun _ => True) f p)
    (coeff : polyZero (polyAdd p (polyScale (-1) [1,2*0,a⁻¹])) = true)
    (ha : decide (0 < a) = true) {e one : Option ℝ}
    (he : e = some (Numeric.denote (s := .real) (if b then (5/2:ℚ) else 3/2)))
    (h1 : one = some (Numeric.denote (s := .real) (1:ℚ))) :
    Source a b false (fun x => Value.inv (Functions.powerR.apply (f x) e)) one := by
  have hp : 0 < (a:ℝ) := by exact_mod_cast of_decide_eq_true ha
  refine ⟨hp, fun x => ?_⟩
  have hf : f x = some (1 + (a:ℝ)⁻¹*x^2) := by
    simpa using quadratic_source 1 0 (a⁻¹) src coeff x
  have he' : e = some (if b then (5/2:ℝ) else 3/2) := by
    rw [he]; cases b <;> norm_num [Numeric.denote]
  have h1' : one = some 1 := by rw [h1]; simp [Numeric.denote]
  have hn : 0 < 1 + (a:ℝ)⁻¹*x^2 := by positivity
  rw [hf, he', h1', Value.mul_one_left, ← kernel_eq hp]
  simp [Function2.apply, Functions.powerR, hn, Value.inv, (Real.rpow_pos_of_pos hn _).ne']
  split <;> exact (Real.rpow_pos_of_pos hn _).ne'

variable {a : ℚ} {b m : Bool} {f : ℝ → Option ℝ} {c : Option ℝ}

theorem scaled (v : Option ℝ) (right : Bool) (h : Source a b m f c) :
    Source a b m (fun x => if right then Value.mul (f x) v else Value.mul v (f x)) (Value.mul c v) := by
  refine ⟨h.pos, fun x => ?_⟩
  rw [h.point]
  cases right <;> cases v <;> cases c <;> simp [Value.mul, mul_comm, mul_left_comm, mul_assoc]

theorem timesAxis (right : Bool) (h : Source a b false f c) :
    Source a b true (fun x => if right then Value.mul (f x) (some x) else Value.mul (some x) (f x)) c := by
  refine ⟨h.pos, fun x => ?_⟩
  rw [h.point]
  cases right <;> cases c <;> simp [Value.mul, mul_comm, mul_left_comm, mul_assoc]

structure Total (a : ℚ) (b : Bool) (f : ℝ → Option ℝ) (c z : Option ℝ) : Prop where
  src : Source a b false f c
  eq : z = some (mass a b)

theorem total (h : Source a b false f c) {rad k pi : Option ℝ}
    (hr : rad = some (Numeric.denote (s := .real) a))
    (hk : k = some (Numeric.denote (s := .real) (if b then (4/3:ℚ) else 2)))
    (hpi : pi = some Functions.pi) :
    Total a b f c (Value.mul k (if b then Functions.sqrtR.apply rad
      else Value.mul (Functions.sqrtR.apply (Value.mul rad pi)) (Value.inv (Functions.sqrtR.apply pi)))) := by
  refine ⟨h, ?_⟩
  have ha := h.pos
  have hp := Real.pi_pos
  have hp' := (Real.sqrt_pos.mpr hp).ne'
  rw [hr, hk, hpi]
  cases b <;> norm_num [Numeric.denote, Functions.pi, Value.inv, Functions.sqrtR, Function1.apply,
    hp.le, hp', ha.le, (mul_pos ha hp).le, Value.mul, Real.sqrt_mul ha.le, mass]

private theorem observed {g : ℝ → ℝ} (h : ∀ x, f x = Value.mul c (some (g x))) (i : Integrable g) :
    massValue (weightValue (some f) lebesgueValue) = Value.mul c (some (∫ x, g x)) := by
  rw [weighted_lebesgue_mass_bridge, Model.densityMassValue_eq]
  change partialIntegral volume f = _
  rw [funext h]
  cases c with
  | none => simp [Value.mul, partialIntegral, Value.Defined]
  | some v =>
    change partialIntegral volume (fun x => some (v*g x)) = _
    rw [partialIntegral_valid _ _ (fun x => ⟨v * g x, rfl⟩) (i.const_mul v)]
    exact congrArg some (integral_const_mul v g)

theorem whole {z} (h : Total a b f c z) :
    massValue (weightValue (some f) lebesgueValue) = Value.mul c z := by
  have ha := h.src.pos
  have hi := (finite ha b).1
  obtain ⟨l,r⟩ := limits ha b
  rw [observed (g := kernel a b) h.src.point hi, integral_of_hasDerivAt_of_tendsto (derivative ha b) hi l r, h.eq]
  ring_nf

theorem first (h : Source a b true f c) {z} (hz : z = some (Numeric.denote (s := .real) (0:ℚ))) :
    massValue (weightValue (some f) lebesgueValue) = Value.mul c z := by
  have hi := (finite h.pos b).2
  have hv := integral_neg_eq_self (fun x => kernel a b x * x) (μ := volume)
  have sym (x : ℝ) : kernel a b (-x) * -x = -(kernel a b x * x) := by simp [kernel]
  simp_rw [sym, integral_neg] at hv
  have zero : (∫ x, kernel a b x * x) = 0 := by linarith
  rw [observed (g := fun x => kernel a b x * x) h.point hi, zero, hz]
  simp [Numeric.denote]

theorem upper {z} (h : Total a b f c z) (u : Option ℝ) {rad half quarter : Option ℝ}
    (hr : rad = some (Numeric.denote (s := .real) a))
    (hh : half = some (Numeric.denote (s := .real) (1/2:ℚ)))
    (hq : quarter = some (Numeric.denote (s := .real) (a/4))) :
    let sq := Value.add (Value.mul u u) rad
    let adj := if b then Value.add half (Value.mul quarter (Value.inv sq)) else half
    massValue (weightValue (some fun x => Value.mask (Value.le (some x) u) (f x)) lebesgueValue) =
      Value.mul c (Value.mul z (Value.add (Value.mul (Value.mul u adj)
        (Value.inv (Functions.sqrtR.apply sq))) half)) := by
  dsimp only
  rw [weighted_lebesgue_mass_bridge, Model.densityMassValue_eq]
  apply upper_integral false u (v := f) ⟨fun _ => rfl⟩
  have ha := h.src.pos
  have hi := (finite ha b).1
  apply UpperTerms.scaledValue (g := kernel a b) h.src.point (fun _ => hi.integrableOn)
  · rintro rfl
    rw [h.eq]
    rfl
  · rintro x rfl
    have hp : 0 < x*x+(a:ℝ) := by nlinarith [sq_nonneg x]
    rw [integral_Iic_of_hasDerivAt_of_tendsto' (fun t _ => derivative ha b t)
      hi.integrableOn (limits ha b).1, h.eq, hr, hh, hq]
    cases b <;> norm_num [primitive, Numeric.denote, Function1.apply, Functions.sqrtR,
      hp.le, hp.ne', (Real.sqrt_pos.mpr hp).ne', Value.inv, Value.mul, Value.add, sq]
    all_goals ring

end QSym.Distribution.StepSource.QuadraticKernel
