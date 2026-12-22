import QSym.UniformSpline

/-! A linear spline contributes one log term per knot after integration
against the reciprocal scale. The zero knot contributes only a linear term. -/
noncomputable section
namespace QSym.Distribution.Uniform.ProductAverage
open MeasureTheory Set

def hinge (k y : ℝ) := max (y-k) 0 * y⁻¹

private theorem hi {l r : ℝ} (hl : 0 < l) (_hr : l ≤ r) (k : ℝ) :
    IntegrableOn (hinge k) (Icc l r) := by
  apply ContinuousOn.integrableOn_Icc
  apply ContinuousOn.mul (by fun_prop)
  exact continuousOn_id.inv₀ (fun x hx => (hl.trans_le hx.1).ne')

theorem strip {l r k : ℝ} (hl : 0 < l) (hr : l ≤ r) (hk : k ≤ r) :
    (∫ y in Icc l r, hinge k y) =
      r - k * Real.log r - (max l k - k * Real.log (max l k)) := by
  let f (y : ℝ) := (y-k)*y⁻¹
  let a := max l k
  have ha : 0 < a := hl.trans_le (le_max_left _ _)
  have hb : a ≤ r := max_le hr hk
  have cut (y : ℝ) : (Icc l r).indicator (hinge k) y = (Icc a r).indicator f y := by
    by_cases h : k ≤ y
    · simp [indicator, a, hinge, f, max_le_iff, h, max_eq_left (sub_nonneg.mpr h)]
    · simp [indicator, a, hinge, f, max_le_iff, h, max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]
  have deriv (y : ℝ) (hy : y ∈ uIcc a r) :
      HasDerivAt (fun t => t-k*Real.log t) (f y) y := by
    rw [uIcc_of_le hb] at hy
    have hn := (ha.trans_le hy.1).ne'
    refine ((hasDerivAt_id' y).sub ((Real.hasDerivAt_log hn).const_mul k)).congr_deriv ?_
    unfold f
    field_simp
  have cont : ContinuousOn f (Icc a r) := by
    apply ContinuousOn.mul (by fun_prop)
    exact continuousOn_id.inv₀ (fun y hy => (ha.trans_le hy.1).ne')
  rw [← integral_indicator measurableSet_Icc]
  simp_rw [cut]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hb,
    intervalIntegral.integral_eq_sub_of_hasDerivAt deriv (cont.intervalIntegrable_of_Icc hb)]

/-- A finite, signed linear spline on (0,r]. The knots need not be
sorted or distinct. A constant offset is expressible using two knots ≤ 0. -/
def ramps : List (ℝ × ℝ) → ℝ → ℝ
  | [], _ => 0
  | (k,c) :: ks, y => c * max (y-k) 0 + ramps ks y

def area : List (ℝ × ℝ) → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | (k,c) :: ks, t, r => c * (r - k * Real.log r -
      (max t k - k * Real.log (max t k))) + area ks t r

private theorem linear {t r : ℝ} (ht : 0 < t) (h : t ≤ r)
    (ks : List (ℝ × ℝ)) (hk : ∀ w ∈ ks, w.1 ≤ r) :
    IntegrableOn (fun y => ramps ks y * y⁻¹) (Icc t r) ∧
    (∫ y in Icc t r, ramps ks y * y⁻¹) = area ks t r := by
  induction ks with
  | nil => simp [ramps, area]
  | cons w ks ih =>
    obtain ⟨k,c⟩ := w
    obtain ⟨hw,hks⟩ := List.forall_mem_cons.mp hk
    obtain ⟨hi',e⟩ := ih hks
    have split (y : ℝ) : ramps ((k,c)::ks) y * y⁻¹ = c * hinge k y + ramps ks y * y⁻¹ := by
      rw [ramps, add_mul, mul_assoc, hinge]
    simp_rw [split]
    have first := (hi ht h k).const_mul c
    refine ⟨first.add hi', ?_⟩
    rw [integral_add first hi', integral_const_mul, strip ht h hw, e, area]

/-- Any bounded positive-axis density agreeing with a linear spline
on its support [0,r] can be averaged by clipping its knot primitives. -/
theorem of_ramps {s r : ℝ} (hs : 0 < s) (ks : List (ℝ × ℝ)) (hk : ∀ w ∈ ks, w.1 ≤ r)
    {p : ℝ → ℝ} (inside : ∀ y, 0 < y → y ≤ r → p y = ramps ks y)
    (outside : ∀ y, r < y → p y = 0) (z : ℝ) (hz : z ≠ 0) :
    (∫ y, p y * pdf 0 (s*y) z) =
      if 0 ≤ z ∧ z ≤ s*r then s⁻¹ * area ks (z/s) r else 0 := by
  rcases lt_or_gt_of_ne hz with hn | hn
  · simp [pdf, indicator, not_le.mpr hn]
  let t := z/s
  have ht : 0 < t := div_pos hn hs
  have step (y : ℝ) : z ≤ s*y ↔ t ≤ y := by rw [mul_comm, ← div_le_iff₀ hs]
  let g (y : ℝ) := s⁻¹ * (ramps ks y * y⁻¹)
  have cut (y : ℝ) : p y * pdf 0 (s*y) z = (Icc t r).indicator g y := by
    by_cases hi : y ≤ r
    · by_cases lo : t ≤ y
      · simp only [pdf, indicator, mem_Icc, step, lo, hi, hn.le, and_self, if_true, sub_zero]
        rw [inside y (ht.trans_le lo) hi, mul_inv]
        unfold g
        ring
      · simp [pdf, indicator, step, lo]
    · simp [outside y (not_le.mp hi), indicator, hi]
  simp_rw [cut]
  rw [integral_indicator measurableSet_Icc]
  simp only [hn.le, true_and, step]
  by_cases h : t ≤ r
  · rw [if_pos h]
    unfold g
    rw [integral_const_mul, (linear ht h ks hk).2]
  · simp [Icc_eq_empty_of_lt (not_le.mp h), h]

#qsym_check_axioms of_ramps

def tent (p q y : ℝ) :=
  (p*q)⁻¹ * (max y 0 - max (y-p) 0 - max (y-q) 0 + max (y-(p+q)) 0)

theorem shape (a b c d p q : ℝ) (h : a+c = 0) (hp : b-a = p) (hq : d-c = q) :
    Spline.pdf [] (a,b) (c,d) = tent p q := by
  funext y
  simp [Spline.pdf, Spline.differences, Spline.diff, Spline.power, Nat.factorial, hp, hq]
  rw [show y-a-c = y by linarith, show y-a-d = y-q by linarith,
      show y-b-c = y-p by linarith, show y-b-d = y-(p+q) by linarith]
  unfold tent
  rw [mul_inv]
  ring

def density (s p q z : ℝ) : ℝ :=
  let t := z/s
  let r := p+q
  if 0 ≤ z ∧ z ≤ s*r then
    s⁻¹ * (p*q)⁻¹ * (-t + r * Real.log r -
      p * Real.log (max t p) - q * Real.log (max t q) + max t p + max t q - r)
  else 0

theorem zero {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (y : ℝ) (hy : y ≤ 0) :
    tent p q y = 0 := by
  simp [tent, max_eq_right hy, max_eq_right (show y-p ≤ 0 by linarith),
    max_eq_right (show y-q ≤ 0 by linarith), max_eq_right (show y-(p+q) ≤ 0 by linarith)]

theorem above {p q y : ℝ} (hp : 0 < p) (hq : 0 < q) (hy : p + q ≤ y) :
    tent p q y = 0 := by
  rw [tent, max_eq_left (show 0 ≤ y by linarith), max_eq_left (show 0 ≤ y-p by linarith),
    max_eq_left (show 0 ≤ y-q by linarith), max_eq_left (show 0 ≤ y-(p+q) by linarith)]
  ring

theorem product {s p q : ℝ} (hs : 0 < s) (hp : 0 < p) (hq : 0 < q)
    (z : ℝ) (hz : z ≠ 0) : (∫ y, tent p q y * pdf 0 (s*y) z) = density s p q z := by
  let c := (p*q)⁻¹
  let ks := [(0,c),(p,-c),(q,-c)]
  have knots : ∀ w ∈ ks, w.1 ≤ p+q := by
    intro w hw
    simp only [ks,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl <;> dsimp <;> linarith
  have inside (y : ℝ) (_ : 0 < y) (hy : y ≤ p+q) : tent p q y = ramps ks y := by
    simp only [tent, max_eq_right (sub_nonpos.mpr hy), ks, ramps, c, sub_zero]
    ring
  rw [of_ramps hs ks knots inside (fun _ h => above hp hq h.le) z hz]
  unfold density
  dsimp
  split
  · rename_i hz'
    simp only [ks, area, c, max_eq_left (div_nonneg hz'.1 hs.le)]
    ring
  · rfl

#qsym_check_axioms strip
#qsym_check_axioms shape
#qsym_check_axioms product
end QSym.Distribution.Uniform.ProductAverage
