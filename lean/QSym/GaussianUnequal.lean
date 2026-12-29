import QSym.GaussianTests

/-! Resolve a sum and its independent contrast for centered Gaussians
with arbitrary positive variances. The contrast subtracts the second
coordinate multiplied by the ratio of the two variances. -/
noncomputable section
namespace QSym.Distribution.Gaussian.Student
open MeasureTheory Real Ratio

private theorem combine {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x n : ℝ) :
    pdf 0 s x * pdf 0 t (n-x) = pdf 0 (s+t) n *
      ((s+t)/t * pdf 0 ((s+t)*s/t) ((s+t)/t*x-s/t*n)) := by
  have h : pdf 0 t (n-x) = pdf n t x := by
    unfold pdf
    rw [sub_zero, show n-x = -(x-n) by ring, neg_sq]
  have hp : 0 < (s+t)/t := by positivity
  rw [h, product 0 n hs ht, Affine.scaled_pdf _ (-(s/t*n))
    (by positivity : 0 < s*t/(s+t)) hp.ne',
    abs_of_pos hp, show (s+t)/t*((t*0+s*n)/(s+t)) + -(s/t*n) = 0 by field_simp; ring,
    show ((s+t)/t)^2 * (s*t/(s+t)) = (s+t)*s/t by field_simp; ring,
    ← sub_eq_add_neg]

private theorem axis {a : ℝ} (ha : 0 < a) (g : ℝ → ℝ) (z : ℝ) :
    (∫ x, a * g (a*x-z)) = ∫ n, g n := by
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun t => g (t-z)) a,
    smul_eq_mul, abs_of_pos (inv_pos.mpr ha), ← mul_assoc,
    mul_inv_cancel₀ ha.ne', one_mul, integral_sub_right_eq_self g z]

/-- The sum and the contrast have zero covariance, hence are independent.
The joint test need not factor into separate tests on the coordinates. -/
theorem contrast {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (f : ℝ → ℝ → ℝ)
    {C : ℝ} (hf : Good (Function.uncurry f) C) :
    avg s (fun x => avg t (fun y => f (x+y) (x-s/t*y))) =
      avg (s+t) (fun n => avg ((s+t)*s/t) (f n)) := by
  let w (x n : ℝ) := pdf 0 s x * pdf 0 t (n-x)
  let d (x n : ℝ) := (s+t)/t*x-s/t*n
  have mw : Measurable (Function.uncurry w) := by unfold w Function.uncurry pdf; fun_prop
  have ip := integrable 0 hs
  have iq := integrable 0 ht
  have iw : Integrable (Function.uncurry w) (volume.prod volume) := by
    refine (integrable_prod_iff mw.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · exact Filter.Eventually.of_forall fun x => (iq.comp_sub_right x).const_mul (pdf 0 s x)
    · refine (ip.norm.mul_const (∫ n, ‖pdf 0 t n‖)).congr (Filter.Eventually.of_forall fun x => ?_)
      simp only [Function.uncurry, w, norm_mul, integral_const_mul]
      rw [integral_sub_right_eq_self (fun n => ‖pdf 0 t n‖) x]
  let g (x n : ℝ) := w x n * f n (d x n)
  have score := hf.comp (g := fun p : ℝ × ℝ => (p.2,d p.1 p.2)) (by unfold d; fun_prop)
  have ig : Integrable (Function.uncurry g) (volume.prod volume) :=
    (iw.bdd_mul score.meas.aestronglyMeasurable ⟨C,score.bound⟩).congr
      (Filter.Eventually.of_forall fun _ => mul_comm _ _)
  have row (x : ℝ) :
      pdf 0 s x * (∫ y, pdf 0 t y * f (x+y) (x-s/t*y)) = ∫ n, g x n := by
    have e (y : ℝ) : d x (x+y) = x-s/t*y := by unfold d; field_simp; ring
    rw [← integral_add_left_eq_self (g x) x]
    simp only [g, w, add_sub_cancel_left, e, mul_assoc, integral_const_mul]
  have col (n : ℝ) :
      (∫ x, g x n) = pdf 0 (s+t) n * ∫ z, pdf 0 ((s+t)*s/t) z * f n z := by
    simp only [g, w, d, combine hs ht, mul_assoc, integral_const_mul (pdf 0 (s+t) n)]
    rw [axis (by positivity : 0 < (s+t)/t) (fun z => pdf 0 ((s+t)*s/t) z * f n z)]
  have eq := integral_integral_swap (f := g) ig
  simp_rw [← row, col] at eq
  exact eq

/-- Cancel a positive variance scale in an arbitrary score. -/
theorem standard {v a : ℝ} (hv : 0 < v) (ha : 0 < a) (f : ℝ → ℝ) :
    avg (a*v) (fun x => f (x/√a)) = avg v f := by
  have hp := sqrt_pos.mpr ha
  have e (x : ℝ) : pdf 0 v x = √a * pdf 0 (a*v) (√a*x) := by
    simpa only [mul_zero, add_zero, sq_sqrt ha.le, abs_of_pos hp] using
      Affine.scaled_pdf 0 0 hv hp.ne' x
  unfold avg
  rw [← axis hp (fun x => pdf 0 (a*v) x * f (x/√a)) 0]
  simp only [sub_zero, mul_div_cancel_left₀ _ hp.ne', e, mul_assoc]

#qsym_check_axioms contrast
#qsym_check_axioms standard
end QSym.Distribution.Gaussian.Student
