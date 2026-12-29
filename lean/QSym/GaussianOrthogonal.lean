import QSym.GaussianAffine

/-! The sum and the difference of two independent centered Gaussians of
equal variance. The substitution first keeps the difference fixed, then
completes the square and rescales the remaining coordinate. -/
noncomputable section
namespace QSym.Distribution.Gaussian.Ratio
open Real MeasureTheory

private theorem combine {v : ℝ} (hv : 0 < v) (x z : ℝ) :
    pdf 0 (v/2) x * pdf 0 (v/2) (x-z) = pdf 0 v z * (2 * pdf 0 v (2*x-z)) := by
  have hp : 0 < v/2 := by positivity
  have h : pdf 0 (v/2) (x-z) = pdf z (v/2) x := by simp [pdf]
  rw [h, product 0 z hp hp, show v/2+v/2 = v by ring,
    show (v/2*0 + v/2*z)/v = z/2 by field_simp; ring,
    show v/2*(v/2)/v = v/4 by field_simp; ring]
  rw [Affine.scaled_pdf (z/2) (-z) (by positivity : 0 < v/4) (by norm_num : (2:ℝ) ≠ 0),
    abs_of_pos zero_lt_two, show 2*(z/2) + -z = 0 by ring, show 2^2*(v/4) = v by ring,
    ← sub_eq_add_neg]

private theorem scale (g : ℝ → ℝ) (z : ℝ) :
    (∫ x, 2 * g (2*x-z)) = ∫ n, g n := by
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun t => g (t-z)) 2,
    smul_eq_mul, abs_of_pos (by positivity : 0 < (2:ℝ)⁻¹),
    ← mul_assoc, mul_inv_cancel₀ (by norm_num : (2:ℝ) ≠ 0), one_mul,
    integral_sub_right_eq_self g z]

theorem orthogonal {v : ℝ} (hv : 0 < v) (f : ℝ → ℝ → ℝ)
    (hm : Measurable (Function.uncurry f)) {C : ℝ} (hb : ∀ x y, ‖f x y‖ ≤ C) :
    (∫ x, pdf 0 (v/2) x * ∫ y, pdf 0 (v/2) y * f (x+y) (x-y)) =
      ∫ z, pdf 0 v z * ∫ n, pdf 0 v n * f n z := by
  let p := pdf 0 (v/2)
  have ip : Integrable p := integrable 0 (by positivity)
  have mp : Measurable p := by unfold p pdf; fun_prop
  let w (x z : ℝ) := p x * p (x-z)
  have mw : Measurable (Function.uncurry w) :=
    (mp.comp measurable_fst).mul (mp.comp (measurable_fst.sub measurable_snd))
  have iw : Integrable (Function.uncurry w) (volume.prod volume) := by
    refine (integrable_prod_iff mw.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · exact Filter.Eventually.of_forall fun x => (ip.comp_sub_left x).const_mul (p x)
    · refine (ip.norm.mul_const (∫ z, ‖p z‖)).congr (Filter.Eventually.of_forall fun x => ?_)
      simp only [Function.uncurry, w, norm_mul, integral_const_mul]
      rw [integral_sub_left_eq_self (fun z => ‖p z‖) volume x]
  let g (x z : ℝ) := w x z * f (2*x-z) z
  have mf : Measurable (fun a : ℝ × ℝ => f (2*a.1-a.2) a.2) :=
    hm.comp (show Measurable (fun a : ℝ × ℝ => (2*a.1-a.2,a.2)) by fun_prop)
  have ig : Integrable (Function.uncurry g) (volume.prod volume) :=
    (iw.bdd_mul mf.aestronglyMeasurable ⟨C,fun _ => hb _ _⟩).congr
      (Filter.Eventually.of_forall fun _ => mul_comm _ _)
  have row (x : ℝ) : p x * (∫ y, p y * f (x+y) (x-y)) = ∫ z, g x z := by
    rw [← integral_sub_left_eq_self (g x) volume x]
    simp only [g, w, sub_sub_cancel, show ∀ y, 2*x-(x-y) = x+y by intro; ring,
      mul_assoc, integral_const_mul]
  have col (z : ℝ) : (∫ x, g x z) = pdf 0 v z * ∫ n, pdf 0 v n * f n z := by
    simp only [g, w, p, combine hv, mul_assoc, integral_const_mul (pdf 0 v z)]
    rw [scale (fun n => pdf 0 v n * f n z)]
  have eq := integral_integral_swap (f := g) ig
  simp_rw [← row, col] at eq
  exact eq

#qsym_check_axioms orthogonal
end QSym.Distribution.Gaussian.Ratio
