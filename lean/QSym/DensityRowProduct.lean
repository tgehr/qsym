import QSym.DensityRows
import QSym.DistributionWeightedSquare

/-! Products observed on an exact fibre, including the constant inner map
at the origin. A missing fibre cannot be removed as a null exceptional set
when computing a strict partial integral. -/
noncomputable section
namespace QSym.Distribution.DensityRows
open MeasureTheory GraphFibre Convolution Set

private def chart (q : ℝ → ℝ) (x : ℝ) : D ℝ :=
  .density (fun u => some (q u)) (fun u => some (x*u))

private def kernel (p q : ℝ → ℝ) (x : ℝ) : D ℝ :=
  .scale (p x) (inLebesgueCoordinates (chart q x))

private theorem chart_nonzero (q : ℝ → ℝ) {x : ℝ} (hx : x ≠ 0) :
    inLebesgueCoordinates (chart q x) =
      .density (fun y => some (q (y/x) * |x|⁻¹)) some := by
  simpa only [add_zero, sub_zero] using affine_weighted_coordinates q x 0 hx

private theorem chart_zero (q : ℝ → ℝ) (h : q 0 ≠ 0) (y : ℝ) :
    densityAt (chart q 0) y = if y = 0 then none else some 0 := by
  classical
  have ne : (fun _ : ℝ => some (0 : ℝ)) ≠ some := by
    intro eq
    simpa using congrFun eq 1
  simp only [chart, zero_mul, densityAt, realFibre, ne, if_false, RealDensityFibre.density,
    chartDensity, Value.Defined, Option.some.injEq, exists_eq', implies_true, Option.getD_some,
    measurable_const, and_self, if_true]
  by_cases e : y = 0
  · have active : (0 : ℝ) ∈ {x | some (q x) ≠ some 0} := by simpa using h
    rw [if_pos e, fibreOn_of_critical active e.symm (by simp)]
    rfl
  · rw [if_neg e, fibreOn_of_notMem_image (by rintro ⟨_, _, h⟩; exact e h.symm)]
    simp [observe]

private theorem row (p q : ℝ → ℝ) (x y : ℝ) :
    densityAt (kernel p q x) y =
    Value.mul (some (p x)) (densityAt (inLebesgueCoordinates (chart q x)) y) := by
  unfold kernel inLebesgueCoordinates
  split <;> simp [densityAt, chart, realFibre, RealDensityFibre.scale, RealDensityFibre.density]

private theorem product {p q : ℝ → ℝ} {f : ℝ → Option ℝ} {g : ℝ → ℝ → Option ℝ}
    {k : ℝ → ℝ → Option (D ℝ)}
    (hp : ∀ x, f x = some (p x)) (hq : ∀ x u, g x u = some (q u))
    (hk : ∀ x u, k x u = some (.dirac (x*u))) :
    realBindValue (weightValue (some f) lebesgueValue)
      (some fun x => realBindValue (weightValue (some (g x)) lebesgueValue) (some (k x))) =
    some (.integral (kernel p q)) := by
  have he (x) : realBindValue (weightValue (some (g x)) lebesgueValue) (some (k x)) =
      some (inLebesgueCoordinates (chart q x)) := by
    rw [funext (hq x), funext (hk x)]
    exact realBind_weight_dirac q (fun u => x*u)
  rw [weight_law hp]
  simp_rw [he]
  change some (realIntegralRows (kernel p q)) = _
  congr 1
  apply realIntegralRows_of_unsupported (r := 1)
  · rw [kernel, chart_nonzero _ one_ne_zero]; simp [atomRow]
  · rw [kernel, chart_nonzero _ one_ne_zero]
    intro h
    cases h with
    | scale _ h => cases h

private theorem product_missing (p q : ℝ → ℝ) (h : q 0 ≠ 0) :
    densityAt (.integral (kernel p q)) 0 = none := by
  have hm : densityAt (kernel p q 0) 0 = none := by
    rw [row, coordinates_density, chart_zero q h]
    simp [Value.mul]
  simp only [densityAt, realFibre, RealDensityFibre.density, if_true]
  apply if_neg
  intro ok
  obtain ⟨_, eq⟩ := ok.1 0
  exact Option.noConfusion (hm.symm.trans eq)

def flip (neg : Bool) (x : ℝ) : ℝ := if neg then -x else x

def span (neg : Bool) (b : ℝ) : ℝ → ℝ :=
  if neg then Uniform.pdf (-b) 0 else Uniform.pdf 0 b

private theorem span_eq (neg : Bool) (b x : ℝ) : span neg b x = Uniform.pdf 0 b (flip neg x) := by
  cases neg
  · rfl
  · simp [span, flip, Uniform.pdf, Set.indicator, neg_le, le_neg, and_comm]

private theorem nonzero_row {a b : ℝ} (hb : 0 < b) (neg : Bool) (x y : ℝ)
    (hy : y ≠ 0) :
    densityAt (kernel (Uniform.pdf 0 a) (span neg b) x) y =
      some (Uniform.pdf 0 a x * (Uniform.pdf 0 b (flip neg y / x) * |x|⁻¹)) := by
  rw [row]
  by_cases hx : x = 0
  · subst x
    have h : span neg b 0 ≠ 0 := by
      rw [span_eq]; simp [Uniform.pdf, flip, hb.le, hb.ne']
    rw [coordinates_density, chart_zero _ h, if_neg hy]
    simp [Value.mul]
  · rw [chart_nonzero _ hx, densityAt_density, span_eq]
    cases neg <;> simp [flip, Value.mul, neg_div]

private theorem slice {a b z : ℝ} (hb : 0 < b) (hz : z ≠ 0) (x : ℝ) :
    Uniform.pdf 0 a x * (Uniform.pdf 0 b (z/x) * |x|⁻¹) =
      if 0 < z then (Icc (z/b) a).indicator (fun u => (a*b)⁻¹ * u⁻¹) x else 0 := by
  by_cases hx : 0 < x
  · have iff : z / x ≤ b ↔ z / b ≤ x := by
      rw [div_le_iff₀ hx, div_le_iff₀ hb, mul_comm]
    have nonneg : 0 ≤ z / x ↔ 0 < z := by
      rw [le_div_iff₀ hx, zero_mul]; exact ⟨fun h => h.lt_of_ne hz.symm, le_of_lt⟩
    simp only [Uniform.pdf, Set.indicator, mem_Icc, hx.le, true_and, nonneg, iff, sub_zero,
      abs_of_pos hx]
    split_ifs <;> first | ring1 | aesop
  · have low (h : 0 < z) : ¬ z/b ≤ x := not_le.mpr ((le_of_not_gt hx).trans_lt (div_pos h hb))
    have h : Uniform.pdf 0 a x * (Uniform.pdf 0 b (z/x) * |x|⁻¹) = 0 := by
      rcases (le_of_not_gt hx).eq_or_lt with rfl | h
      · simp
      · simp [Uniform.pdf, not_le_of_gt h]
    by_cases hz' : 0 < z
    · simp [h, hz', Set.indicator, low hz']
    · simp [h, hz']

private theorem integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (neg : Bool) {y : ℝ} (hy : y ≠ 0) :
    densityAt (.integral (kernel (Uniform.pdf 0 a) (span neg b))) y =
      some (if 0 < flip neg y ∧ flip neg y ≤ a*b then
        (a*b)⁻¹ * Real.log (a*b/flip neg y) else 0) := by
  have hz : flip neg y ≠ 0 := by cases neg <;> simp [flip, hy]
  change (RealDensityFibre.mk 0 (partialIntegral volume
    (fun x => densityAt (kernel (Uniform.pdf 0 a) (span neg b) x) y))).density = _
  rw [RealDensityFibre.density, if_pos rfl]
  simp_rw [nonzero_row hb neg _ _ hy]
  generalize flip neg y = z at hz ⊢
  simp_rw [slice hb hz]
  by_cases h : 0 < z ∧ z ≤ a*b
  · have lo := div_pos h.1 hb
    have hi := (div_le_iff₀ hb).mpr h.2
    have f : Integrable ((Icc (z/b) a).indicator (fun x => (a*b)⁻¹ * x⁻¹)) := by
      apply (integrable_indicator_iff measurableSet_Icc).mpr
      apply ContinuousOn.integrableOn_Icc
      exact continuousOn_const.mul (continuousOn_id.inv₀ (fun x hx => (lo.trans_le hx.1).ne'))
    simp only [if_pos h, if_pos h.1]
    rw [partial_of_integrable f, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hi, intervalIntegral.integral_const_mul, integral_inv_of_pos lo ha,
      div_div_eq_mul_div]
  · rw [if_neg h]
    have hzero : partialIntegral volume (fun _ : ℝ => some (0 : ℝ)) = some 0 := by
      rw [partial_of_integrable (integrable_zero _ _ _), integral_zero]
    by_cases pos : 0 < z
    · have empty : Icc (z/b) a = ∅ :=
        Icc_eq_empty_of_lt ((lt_div_iff₀ hb).mpr (lt_of_not_ge (fun e => h ⟨pos,e⟩)))
      simp only [if_pos pos, empty, Set.indicator_empty, Pi.zero_apply]; exact hzero
    · simp only [if_neg pos]; exact hzero

def productValue (a b : ℚ) (neg : Bool) (z : ℚ) : Option ℝ :=
  let u := if neg then -z else z
  if z = 0 then none else if 0 < u ∧ u < a*b then
    some (((a*b)⁻¹ : ℚ) * Real.log (↑(a*b/u) : ℝ))
  else some ((0 : ℚ) : ℝ)

private theorem product_eq (a b : ℚ) (neg : Bool) (z : ℚ) (ha : 0 < a) (hb : 0 < b) :
    densityAt (.integral (kernel (Uniform.pdf 0 a) (span neg b))) z = productValue a b neg z := by
  by_cases h : z = 0
  · subst z
    simp only [productValue, Rat.cast_zero, if_pos rfl]
    apply product_missing
    rw [span_eq]
    have h : (0 : ℝ) < b := by exact_mod_cast hb
    simp [flip, Uniform.pdf, h.le, h.ne']
  rw [integral (by exact_mod_cast ha) (by exact_mod_cast hb) _ (by exact_mod_cast h)]
  have hc : flip neg z = ((if neg then -z else z : ℚ) : ℝ) := by cases neg <;> simp [flip]
  simp only [hc, productValue, if_neg h]
  generalize (if neg then -z else z : ℚ) = u
  split_ifs with h₁ h₂ h₂
  · simp
  · have hle : 0 < u ∧ u ≤ a*b := by exact_mod_cast h₁
    have e := hle.2.eq_of_not_lt (fun l => h₂ ⟨hle.1,l⟩)
    have ne : (u : ℝ) ≠ 0 := by exact_mod_cast hle.1.ne'
    rw [← Rat.cast_mul, ← e, div_self ne]
    simp
  · exact (h₁ (by exact_mod_cast (show 0 < u ∧ u ≤ a*b from ⟨h₂.1, h₂.2.le⟩))).elim
  · simp

theorem productAt (a b : ℚ) (neg : Bool) (z : ℚ)
    (ha : decide (0 < a) = true) (hb : decide (0 < b) = true)
    {f : ℝ → Option ℝ} {g : ℝ → ℝ → Option ℝ} {k : ℝ → ℝ → Option (D ℝ)}
    (hp : ∀ x, f x = some (Uniform.pdf (box (0,a)).1 (box (0,a)).2 x))
    (hq : ∀ x u, g x u = some (Uniform.pdf (box (if neg then (-b,0) else (0,b))).1
      (box (if neg then (-b,0) else (0,b))).2 u))
    (hk : ∀ x u, k x u = some (.dirac (x*u)))
    {y out : Option ℝ} (hy : y = some (z:ℝ)) (ho : out = productValue a b neg z) :
    densityAtValue (realBindValue (weightValue (some f) lebesgueValue)
      (some fun x => realBindValue (weightValue (some (g x)) lebesgueValue) (some (k x)))) y = out := by
  have p : ∀ x, f x = some (Uniform.pdf 0 a x) := by simpa [box] using hp
  have q : ∀ x u, g x u = some (span neg b u) := by
    cases neg <;> simpa [box, span] using hq
  rw [product p q hk, hy, ho]
  exact product_eq a b neg z (of_decide_eq_true ha) (of_decide_eq_true hb)

theorem scaledLog (c d : ℚ) {x y : Option ℝ} (h : decide (0 < d) = true)
    (hx : x = some (c:ℝ)) (hy : y = some (d:ℝ)) :
    Value.mul x (Functions.logR.apply y) = some ((c:ℝ) * Real.log (d:ℝ)) := by
  have hp : (0 : ℝ) < d := by exact_mod_cast of_decide_eq_true h
  simp [Value.mul, Functions.logR, Function1.apply, hx, hy, hp]

def height (w : Segment) (x : ℚ) : ℚ :=
  if w.1 ≤ x ∧ x ≤ w.2 then (w.2-w.1)⁻¹ else 0

private theorem cast_height (w : Segment) (x : ℚ) :
    Uniform.pdf (box w).1 (box w).2 x = (height w x : ℝ) := by
  simp [Uniform.pdf, box, height, Set.indicator]
  split <;> simp

def squareValue (w : Segment) (z r : ℚ) : Option ℝ :=
  if z = 0 ∧ height w 0 ≠ 0 then none
  else some (((if 0 < z then (height w (-r) + height w r) * (2*r)⁻¹ else 0 : ℚ) : ℝ))

theorem squareAt (w : Segment) (z r : ℚ)
    (h : decide (0 < z → 0 ≤ r ∧ r ^ 2 = z) = true)
    {f : ℝ → Option ℝ} {k : ℝ → Option (D ℝ)}
    (hp : ∀ x, f x = some (Uniform.pdf (box w).1 (box w).2 x))
    (hk : ∀ x, k x = some (.dirac (x^2)))
    {y out : Option ℝ} (hy : y = some (z:ℝ)) (ho : out = squareValue w z r) :
    densityAtValue (realBindValue (weightValue (some f) lebesgueValue) (some k)) y = out := by
  rw [funext hp, funext hk, hy, ho]
  let q := Uniform.pdf (box w).1 (box w).2
  change densityAtValue (realBindValue (weightValue (some fun x => some (q x)) lebesgueValue)
    (some fun x => diracValue (some (square x)))) (some (z:ℝ)) = _
  rw [realBind_weight_dirac]
  change densityAt (inLebesgueCoordinates _) _ = _
  rw [coordinates_density, weighted_square_density]
  have h0 : q 0 = (height w 0 : ℝ) := by simpa using cast_height w 0
  simp only [squareValue, weightedSquareDensity, h0, Rat.cast_eq_zero, Rat.cast_pos]
  by_cases hz : 0 < z
  · obtain ⟨hr,he⟩ := of_decide_eq_true h hz
    have sqrt : Real.sqrt z = r := by
      rw [← he, Rat.cast_pow, Real.sqrt_sq (by exact_mod_cast hr : (0 : ℝ) ≤ r)]
    have hn : q (-r) = (height w (-r) : ℝ) := by simpa using cast_height w (-r)
    have hp : q r = (height w r : ℝ) := cast_height w r
    simp [hz, sqrt, hn, hp, jac]
  · simp [hz]

#qsym_check_axioms productAt
#qsym_check_axioms scaledLog
#qsym_check_axioms squareAt
end QSym.Distribution.DensityRows
