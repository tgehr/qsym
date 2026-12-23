import QSym.DistributionRatio
import QSym.DistributionIntegral
import QSym.DistributionAffine
import QSym.GaussianPartition
import QSym.DistributionErrorGaussian
import QSym.DistributionErfCoordinate
import QSym.ImageDensity

/-! Recover a Gaussian density restricted to a closed interval. An ordinary
observation changes the mass. A source already scaled by the inverse of
this mass needs no further normalization. -/
noncomputable section
namespace QSym.Distribution.Gaussian.IntervalLaw
open MeasureTheory Set

def area (m v l u : ℝ) := Partition.cdf m v u - Partition.cdf m v l
def slice (m v l u : ℝ) : Option (D ℝ) := some (Partition.restricted m v (Icc l u))
def law (m v l u : ℝ) := scaleValue (some (area m v l u)⁻¹) (slice m v l u)

theorem positive (m v l u : ℝ) (hv : 0 < v) (hl : l < u) : 0 < area m v l u := by
  have h := GraphFibre.Coordinates.Grid.erf_strictMono
    (div_lt_div_of_pos_right (sub_lt_sub_right hl m) (Real.sqrt_pos.2 (show 0 < 2*v by positivity)))
  unfold area Partition.cdf primitive
  linarith

theorem mass (m v l u : ℝ) (hv : 0 < v) (hl : l < u) :
    massValue (slice m v l u) = some (area m v l u) := by
  change partialIntegral volume (fun x => some ((Icc l u).indicator (pdf m v) x * 1)) = _
  simp only [mul_one]
  rw [Convolution.partial_of_integrable ((integrable m hv).indicator measurableSet_Icc),
    integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc, Partition.between m hv hl.le]
  rfl

theorem unit (m v l u : ℝ) (hv : 0 < v) (hl : l < u) : massValue (law m v l u) = some 1 := by
  unfold law massValue
  rw [integrate_scaleValue, show ((slice m v l u).bind fun d => integrate d (fun _ => some 1)) =
    some (area m v l u) from mass m v l u hv hl]
  simp [Value.mul, (positive m v l u hv hl).ne']

variable {p : ℝ → Option ℝ} {k : ℝ → Option (D ℝ)}

theorem kept (m v l u : ℝ)
    (hp : ∀ x, p x = some (pdf m v x))
    (hk : ∀ x, k x = some (if x ∈ Icc l u then .dirac x else .zero)) :
    TotalEq (GraphFibre.realBindValue (weightValue (some p) lebesgueValue) (some k)) (slice m v l u) := by
  intro f
  rw [Convolution.weight_law hp, Convolution.applyLaw]
  change _ = partialIntegral volume (fun x => some ((Icc l u).indicator (pdf m v) x * f x))
  apply congrArg (partialIntegral volume)
  funext x
  rw [hk x]
  by_cases h : x ∈ Icc l u <;> simp [h,indicator,integrate,Value.mul]

theorem observed (m v l u : ℝ) (hv : 0 < v) (hl : l < u)
    (hp : ∀ x, p x = some (pdf m v x))
    (hk : ∀ x, k x = some (if x ∈ Icc l u then .dirac x else .zero)) :
    BoundedNormalized (GraphFibre.realBindValue (weightValue (some p) lebesgueValue) (some k))
      (law m v l u) := by
  have he := kept m v l u hp hk
  refine ⟨_, positive m v l u hv hl,he.mass.trans (mass m v l u hv hl),?_⟩
  intro f hf hb
  rw [law, integrate_scaleValue, integrate_scaleValue, he f]

theorem checked (m v l u : ℝ) {c : Option ℝ}
    (hc : c = some (area m v l u)⁻¹)
    (hp : ∀ x, p x = some (pdf m v x))
    (hk : ∀ x, k x = some (if x ∈ Icc l u then .dirac x else .zero)) :
    MarkedBoundedEq (scaleValue c
      (bindValue (GraphFibre.realBindValue (weightValue (some p) lebesgueValue) (some k))
        (some fun x => some (.dirac (.dirac x)))))
      (withFailure (law m v l u) 0) := by
  intro f hf hb
  rw [hc,Marks.with_failure_zero,law, integrate_scaleValue,integrate_scaleValue, ← kept m v l u hp hk]
  cases GraphFibre.realBindValue (weightValue (some p) lebesgueValue) (some k) with
  | none => rfl
  | some d =>
    exact congrArg (Value.mul _) (integrate_bind d (fun x => some (Presentation.dirac (Presentation.dirac x))) (fun x => some (f x)))

#qsym_check_axioms checked
#qsym_check_axioms observed
#qsym_check_axioms unit

macro "qsym_gaussian_window " l:term:max u:term:max : tactic =>
  `(tactic| (
    · intro x
      qsym_gauss_weight
    · intro x
      by_cases a : ($l : ℝ) ≤ x <;> by_cases b : x ≤ ($u : ℝ) <;>
        norm_num [Binding.conditionalValue, Value.le, Value.and, zeroValue, Set.mem_Icc, a, b]
      all_goals try split_ifs
      all_goals intros
      all_goals first | rfl | exfalso; linarith))

macro "qsym_gaussian_condition " m:term:max v:term:max l:term:max u:term:max : tactic =>
  `(tactic| (
    refine observed $m $v $l $u (by norm_num) (by norm_num) ?_ ?_
    qsym_gaussian_window $l $u))

macro "qsym_gaussian_restrict " m:term:max v:term:max l:term:max u:term:max : tactic =>
  `(tactic| (
    refine kept $m $v $l $u ?_ ?_
    qsym_gaussian_window $l $u))

private theorem erf_zero : Functions.erfR.value 0 = 0 := by
  have h := StepSource.erf_neg 0
  rw [neg_zero] at h
  linarith

macro "qsym_gaussian_sample " m:term:max v:term:max l:term:max u:term:max : tactic =>
  `(tactic| (
    refine checked $m $v $l $u ?_ ?_ ?_
    · have hz := positive $m $v $l $u (by norm_num) (by norm_num)
      unfold area Partition.cdf primitive at hz
      norm_num [StepSource.erf_neg, erf_zero] at hz
      norm_num [area, Partition.cdf, primitive, Value.inv, Value.mul, StepSource.erf_apply, StepSource.erf_neg, erf_zero]
      all_goals try split_ifs
      all_goals try ring_nf
      all_goals try simp only [and_true]
      all_goals intros
      all_goals first | exact hz.ne' | rfl | linarith | exfalso; linarith
    qsym_gaussian_window $l $u))


/-- A change of variable for a weighted point kernel. The hypothesis
relates *the product* of the source and continuation weights to the image
density. In particular, an interval test may be on either side of a bind. -/
theorem image {q : ℝ → ℝ} (a b c : ℝ) (ha : a ≠ 0) (hc : c ≠ 0)
    (hw : ∀ x (f : ℝ → ℝ), Value.mul (p x)
      ((k x).bind fun d => integrate d (fun t => some (f t))) =
      some (|a| * (c * (q (a*x+b) * f (a*x+b))))) :
    TotalEq (GraphFibre.realBindValue (weightValue (some p) lebesgueValue) (some k))
      (scaleValue (some c) (Convolution.law q)) := by
  intro f
  rw [GraphFibre.realBind_total, integrate_scaleValue]
  rw [show weightValue (some p) lebesgueValue = some (.density p some) by
    simp [weightValue, lebesgueValue, densityValue, weight, Value.mul_one_left]]
  change (bind (.density p some) k).bind (fun d => integrate d (fun t => some (f t))) =
    Value.mul (some c) (partialIntegral volume (fun x => some (q x * f x)))
  rw [integrate_bind, ← StepSource.partialIntegral_const_mul hc]
  apply GraphFibre.affine_integral a b ha
  intro x
  simp only [Option.some_bind, hw]
  simp [Value.mul, ← mul_assoc, abs_ne_zero.mpr ha]

/-- The source scale survives an unnormalized observation. -/
theorem imageSlice (m v l u a b c : ℝ) (ha : a ≠ 0) (hc : c ≠ 0)
    (hw : ∀ x (f : ℝ → ℝ), Value.mul (p x)
      ((k x).bind fun d => integrate d (fun t => some (f t))) =
      some (|a| * (c * ((Icc l u).indicator (pdf m v) (a*x+b) * f (a*x+b))))) :
    TotalEq (GraphFibre.realBindValue (weightValue (some p) lebesgueValue) (some k))
      (scaleValue (some c) (slice m v l u)) :=
  image a b c ha hc hw

theorem imageLaw (m v l u a b c : ℝ) (hv : 0 < v) (hl : l < u) (ha : a ≠ 0) (hc : 0 < c)
    (hw : ∀ x (f : ℝ → ℝ), Value.mul (p x)
      ((k x).bind fun d => integrate d (fun t => some (f t))) =
      some (|a| * (c * ((Icc l u).indicator (pdf m v) (a*x+b) * f (a*x+b))))) :
    BoundedNormalized (GraphFibre.realBindValue (weightValue (some p) lebesgueValue) (some k))
      (law m v l u) := by
  have he := imageSlice m v l u a b c ha hc.ne' hw
  refine ⟨c * area m v l u, mul_pos hc (positive m v l u hv hl), he.mass.trans ?_, ?_⟩
  · unfold massValue
    rw [integrate_scaleValue]
    change Value.mul (some c) (massValue (slice m v l u)) = _
    rw [mass m v l u hv hl]
    rfl
  intro f _ _
  rw [law, integrate_scaleValue, integrate_scaleValue, he f, integrate_scaleValue]
  cases (slice m v l u).bind (fun d => integrate d (fun x => some (f x))) <;>
    simp [Value.mul, mul_inv, ← mul_assoc, hc.ne', mul_right_comm c⁻¹ _ c]

#qsym_check_axioms imageLaw
#qsym_check_axioms imageSlice

macro "qsym_gaussian_image_weight" : tactic => `(tactic| (
  intro x f
  norm_num [pdf, Functions.castQR, Functions.castNZ, Functions.castZQ, Functions.sqrtR,
    Functions.expR, Functions.pi, Function1.apply, Value.inv, Value.mul, mask_some, Value.le,
    and_some, Binding.conditionalValue, zeroValue, Bool.cond_eq_ite, scaleValue, integrate,
    Set.indicator, Set.mem_Icc, Real.pi_pos.le, Real.pi_pos.ne']
  all_goals split_ifs
  all_goals norm_num [integrate, Value.mul, scaleValue]
  all_goals try ring_nf
  all_goals first
    | (exfalso
       try simp only [not_and_or] at *
       casesm* _ ∨ _, _ ∧ _ <;> linarith)
    | (try simp (disch := positivity) only [abs_of_nonneg, abs_neg]
       first
       | ring1
       | (field_simp
          try simp (disch := positivity) only [Real.sq_sqrt]
          all_goals first | ring1 | (left; ring1)))
))

macro "qsym_gaussian_image_law " m:term:max v:term:max l:term:max u:term:max
    a:term:max b:term:max c:term:max : tactic => `(tactic| (
  qsym_gauss_eval
  refine imageLaw $m $v $l $u $a $b $c (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  qsym_gaussian_image_weight
))

macro "qsym_gaussian_image_slice " m:term:max v:term:max l:term:max u:term:max
    a:term:max b:term:max c:term:max : tactic => `(tactic| (
  qsym_gauss_eval
  refine imageSlice $m $v $l $u $a $b $c (by norm_num) (by norm_num) ?_
  qsym_gaussian_image_weight
))


open Classical in
/-- The printed Gaussian density keeps the evidence guard and incorporates
the normalizing square root into both endpoint weights. -/
def guardedDensity (m v l u x : ℝ) : ℝ :=
  if primitive m v u ≠ primitive m v l ∧ (x ≤ u ∧ l ≤ x) then
    (-√(2*v*Real.pi) * primitive m v l + √(2*v*Real.pi) * primitive m v u)⁻¹ *
      Real.exp (-(2*v)⁻¹ * (x-m)^2)
  else 0

theorem guardedDensity_eq (m v l u x : ℝ) (hv : 0 < v) (hl : l < u) :
    guardedDensity m v l u x = (area m v l u)⁻¹ * (Icc l u).indicator (pdf m v) x := by
  have hp := positive m v l u hv hl
  have ha : area m v l u = primitive m v u - primitive m v l := by
    unfold area Partition.cdf
    ring
  have hne : primitive m v u ≠ primitive m v l := sub_ne_zero.mp (ha ▸ hp.ne')
  rw [guardedDensity, ha]
  by_cases h : x ≤ u ∧ l ≤ x
  · rw [if_pos ⟨hne,h⟩, Set.indicator_of_mem (show x ∈ Icc l u from ⟨h.2,h.1⟩), pdf, show 2 * Real.pi * v = 2 * v * Real.pi by ring,
      show -√(2*v*Real.pi) * primitive m v l + √(2*v*Real.pi) * primitive m v u =
        (primitive m v u - primitive m v l) * √(2*v*Real.pi) by ring, mul_inv, mul_assoc]
  · have hnot : x ∉ Icc l u := fun hx => h ⟨hx.2,hx.1⟩
    simp [h,hnot]

#qsym_check_axioms guardedDensity_eq
end QSym.Distribution.Gaussian.IntervalLaw
