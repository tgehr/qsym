import QSym.GaussianJointReport

/-! Strict component moments before and after conditioning on successful
execution. Integrate the conditional draw first at every input, including
its point row. The remaining correction is the centered Gaussian integral
on the accepted half-line. -/
noncomputable section
namespace QSym.Distribution.Gaussian.JointTriple
open MeasureTheory Set ConditionalVariance

def drift (n v s t : ℝ) :=
  if 0 < s then v*pdf n v (-t/s) else -(v*pdf n v (-t/s))

def average (m n v a b c s t : ℝ) : V :=
  let y := n + drift n v s t / (1 - error n v s t)
  ![m, y, a*m+b*y+c]

private theorem centered (n : ℝ) {v : ℝ} (hv : 0 < v) :
    Integrable (fun x => pdf n v x * (x-n)) ∧ (∫ x, pdf n v x * (x-n)) = 0 := by
  have h : partialIntegral volume (fun x => some (pdf n v x * (x-n))) = some 0 := by
    simpa only [sub_eq_add_neg, add_neg_cancel] using shift_mean n hv (-n)
  have hi : Integrable (fun x => pdf n v x * (x-n)) :=
    ((partialIntegral_defined_iff _ _).mp ⟨0,h⟩).2
  rw [Convolution.partial_of_integrable hi] at h
  exact ⟨hi,Option.some.inj h⟩

theorem upperCentered (n : ℝ) {v : ℝ} (hv : 0 < v) (k : ℝ) :
    (∫ x in Ioi k, pdf n v x * (x-n)) = v*pdf n v k := by
  have derivative (x : ℝ) :
      HasDerivAt (fun x => -v*pdf n v x) (pdf n v x*(x-n)) x := by
    have h := ((((hasDerivAt_id' x).sub_const n).pow 2).const_mul (-(2*v)⁻¹)).exp
    convert (h.const_mul (√(2 * Real.pi * v))⁻¹).const_mul (-v) using 1
    unfold pdf
    field_simp
    ring
  have hi := (centered n hv).1.integrableOn (s := Ioi k)
  have lim := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (fun x _ => derivative x) hi
    ((integrable n hv).const_mul (-v)).integrableOn
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => derivative x) hi lim]
  ring

private theorem accepted (n v s t : ℝ) (hv : 0 < v) (hs : s ≠ 0) :
    (∫ y in {y | 0 ≤ s*y+t}, pdf n v y * (y-n)) = drift n v s t ∧
    (∫ y in {y | 0 ≤ s*y+t}, pdf n v y) = 1 - error n v s t ∧
    0 < 1 - error n v s t := by
  have pos (x : ℝ) : 0 < pdf n v x := by unfold pdf; positivity
  have support : Function.support (pdf n v) = univ := eq_univ_of_forall fun x => (pos x).ne'
  rcases lt_or_gt_of_ne hs with h|h
  · have same : {y | 0 ≤ s*y+t} = Iic (-t/s) := by
      ext y
      rw [mem_setOf, mem_Iic, le_div_iff_of_neg h, mul_comm]
      constructor <;> intro <;> linarith
    rw [same, drift, error, if_neg (not_lt.mpr h.le), if_neg (not_lt.mpr h.le),
      sub_sub_cancel, ← Partition.lower n hv]
    refine ⟨?_,rfl,?_⟩
    · have he := integral_add_compl (measurableSet_Iic (a := -t/s)) (centered n hv).1
      rw [compl_Iic,upperCentered n hv,(centered n hv).2] at he
      linarith
    rw [integral_pos_iff_support_of_nonneg (fun x => (pos x).le)
      (integrable n hv).integrableOn, support, Measure.restrict_apply_univ,Real.volume_Iic]
    simp
  · have same : {y | 0 ≤ s*y+t} = Ici (-t/s) := by
      ext y
      rw [mem_setOf, mem_Ici, div_le_iff₀ h, mul_comm]
      constructor <;> intro <;> linarith
    rw [same, drift, error, if_pos h, if_pos h, integral_Ici_eq_integral_Ioi,
      integral_Ici_eq_integral_Ioi, ← Partition.upper n hv]
    refine ⟨upperCentered n hv _,rfl,?_⟩
    rw [integral_pos_iff_support_of_nonneg (fun x => (pos x).le)
      (integrable n hv).integrableOn, support, Measure.restrict_apply_univ,Real.volume_Ioi]
    simp

theorem truncated (n v s t p q : ℝ) (hv : 0 < v) (hs : s ≠ 0) :
    Affine.expect n v (fun y => some (if 0 ≤ s*y+t then p*y+q else 0)) =
      some ((1-error n v s t)*(p*n+q) + p*drift n v s t) := by
  have hm : MeasurableSet {y : ℝ | 0 ≤ s*y+t} := measurableSet_le measurable_const (by fun_prop)
  have hi := (integrable n hv).const_mul (p*n+q)
  have hj := (centered n hv).1.const_mul p
  let f (y : ℝ) := (p*n+q)*pdf n v y + p*(pdf n v y*(y-n))
  have he (y : ℝ) : pdf n v y * (if 0 ≤ s*y+t then p*y+q else 0) =
      {y : ℝ | 0 ≤ s*y+t}.indicator f y := by
    by_cases h : 0 ≤ s*y+t <;> simp [indicator,h,f]
    ring
  have hf : Integrable f := hi.add hj
  obtain ⟨ht, hp, _⟩ := accepted n v s t hv hs
  change partialIntegral volume (fun y => some (pdf n v y * (if 0 ≤ s*y+t then p*y+q else 0))) = _
  simp_rw [he]
  rw [Convolution.partial_of_integrable (hf.indicator hm),integral_indicator hm]
  unfold f
  rw [integral_add hi.integrableOn hj.integrableOn, integral_const_mul, integral_const_mul,
    ht,hp,mul_comm (p*n+q)]

private theorem linear (m u a b : ℝ) (hu : 0 < u) :
    Affine.expect m u (fun x => some (a*x+b)) = some (a*m+b) := by
  by_cases ha : a = 0
  · simp [ha,Affine.constant m hu]
  exact (Affine.change_axis m b hu ha some).trans (first_moment _ (by positivity))

private theorem rowScore (x y μ w p q r : ℝ) :
    integrate (row x y μ w) (fun d => integrate d (fun z => some (p*z 0 + q*z 1 + r*z 2))) =
      some (if 0 ≤ w then p*x+q*y+r*μ else 0) := by
  rcases lt_trichotomy w 0 with h|h|h
  · rw [row, if_neg (not_lt.mpr h.le), if_neg h.ne, if_neg (not_le.mpr h)]
    rfl
  · subst w
    rw [row, if_neg (lt_irrefl _), if_pos rfl, if_pos le_rfl]
    rfl
  rw [row, if_pos h, if_pos h.le]
  change Affine.expect μ w (fun z => some (p*x+q*y+r*z)) = _
  simp_rw [add_comm (p*x+q*y)]
  exact linear μ w r _ h

theorem affineScore (m u n v a b c s t p q r : ℝ)
    (hu : 0 < u) (hv : 0 < v) (hs : s ≠ 0) :
    RawIntegral (bindValue (model m u n v a b c s t) (some some))
      (fun z => p*z 0 + q*z 1 + r*z 2)
      ((1 - error n v s t)*(p*m+q*n+r*(a*m+b*n+c)) + (q+r*b)*drift n v s t) := by
  change obs (bindValue _ _) _ = _
  rw [ConditionalVariance.bind]
  change Affine.expect m u (fun x => Affine.expect n v (fun y =>
    integrate (row x y (a*x+b*y+c) (s*y+t)) (fun d =>
      integrate d (fun z => some (p*z 0 + q*z 1 + r*z 2))))) = _
  simp_rw [rowScore, show ∀ x y, p*x+q*y+r*(a*x+b*y+c) =
    (q+r*b)*y+((p+r*a)*x+r*c) by intros; ring,
    fun x => truncated n v s t (q+r*b) ((p+r*a)*x+r*c) hv hs]
  let z := 1 - error n v s t
  let d := drift n v s t
  have e (x : ℝ) : z*((q+r*b)*n+((p+r*a)*x+r*c)) + (q+r*b)*d =
      (z*(p+r*a))*x + (z*((q+r*b)*n+r*c) + (q+r*b)*d) := by ring
  change Affine.expect m u (fun x => some (z*((q+r*b)*n+((p+r*a)*x+r*c)) + (q+r*b)*d)) = _
  simp_rw [e]
  rw [linear _ _ _ _ hu]
  congr 1
  unfold z d
  ring

theorem raw (m u n v a b c s t : ℝ) (hu : 0 < u) (hv : 0 < v) (hs : s ≠ 0) (i : Fin 3) :
    RawIntegral (bindValue (model m u n v a b c s t) (some some))
      (fun z => z i) ((1 - error n v s t) * average m n v a b c s t i) := by
  have hz := (accepted n v s t hv hs).2.2.ne'
  fin_cases i
  · simpa [average] using affineScore m u n v a b c s t 1 0 0 hu hv hs
  · have h := affineScore m u n v a b c s t 0 1 0 hu hv hs
    simp [average] at h ⊢
    rw [show (1 - error n v s t) * (n + drift n v s t / (1 - error n v s t)) =
      (1 - error n v s t)*n + drift n v s t by field_simp; ring]
    exact h
  · have h := affineScore m u n v a b c s t 0 0 1 hu hv hs
    simp [average] at h ⊢
    rw [show (1 - error n v s t) * (a*m+b*(n + drift n v s t / (1 - error n v s t))+c) =
      (1 - error n v s t)*(a*m+b*n+c) + b*drift n v s t by field_simp; ring]
    exact h

theorem expected (m u n v a b c s t : ℝ) (hu : 0 < u) (hv : 0 < v) (hs : s ≠ 0) (i : Fin 3) :
    ConditionalMean (bindValue (model m u n v a b c s t) (some some))
      (fun z => z i) (average m n v a b c s t i) :=
  ⟨_, (accepted n v s t hv hs).2.2, successMass m u n v a b c s t hu hv hs,
    raw m u n v a b c s t hu hv hs i⟩

#qsym_check_axioms expected
#qsym_check_axioms raw
end QSym.Distribution.Gaussian.JointTriple
