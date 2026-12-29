import QSym.GaussianUnequal
import QSym.GaussianOrthogonal
import QSym.GaussianStudentDefs

/-! Independent mean and residual sum of squares for three centered draws.
The first rotation separates x−y. The second separates x+y−2z from x+y+z.
After standardization the two contrasts are isotropic. -/
noncomputable section
namespace QSym.Distribution.Gaussian.Student
open MeasureTheory Real Ratio

private theorem square_div (x : ℝ) {a : ℝ} (ha : 0 < a) :
    x^2 / a = (x/√a)^2 := by rw [div_pow,sq_sqrt ha.le]

/-- Rotate a sum with double variance and an independent third observation.
The first contrast b remains fixed. -/
private theorem second {v : ℝ} (hv : 0 < v) (F : ℝ → ℝ → ℝ)
    {C : ℝ} (hf : Good (Function.uncurry F) C) (b : ℝ) :
    avg (2*v) (fun a => avg v (fun z => F ((a+z)/√3) (b^2/2+(a-2*z)^2/6))) =
      avg v (fun t => avg v (fun n => F n ((b/√2)^2+t^2))) := by
  let score (n d : ℝ) := F (n/√3) (b^2/2+d^2/6)
  have hs : Good (Function.uncurry score) C :=
    hf.comp (g := fun p : ℝ × ℝ => (p.1/√3,b^2/2+p.2^2/6)) (by fun_prop)
  have h := contrast (by positivity : 0 < 2*v) hv score hs
  rw [show 2*v/v = 2 by field_simp, show 2*v+v = 3*v by ring,
    show 3*v*(2*v)/v = 6*v by field_simp; ring] at h
  refine h.trans ?_
  let g (n t : ℝ) := F n ((b/√2)^2+t^2)
  have hg : Good (Function.uncurry g) C :=
    hf.comp (g := fun p : ℝ × ℝ => (p.1,(b/√2)^2+p.2^2)) (by fun_prop)
  refine Eq.trans ?_ (swap hv g hg)
  rw [← standard hv (by norm_num : (0:ℝ) < 3) (fun n => avg v (g n))]
  apply congrArg (avg (3*v))
  funext n
  rw [← standard hv (by norm_num : (0:ℝ) < 6) (g (n/√3))]
  simp only [score,g,square_div b zero_lt_two,square_div _ (by norm_num : (0:ℝ) < 6)]

theorem push {v : ℝ} (hv : 0 < v) (F : ℝ → ℝ → ℝ)
    (hm : Measurable (Function.uncurry F)) {C : ℝ} (hb : ∀ n q, ‖F n q‖ ≤ C) :
    (∫ x, pdf 0 v x * ∫ y, pdf 0 v y * ∫ z, pdf 0 v z *
      F ((x+y+z)/√3) (residual x y z)) =
      ∫ q, radial v q * ∫ n, pdf 0 v n * F n q := by
  have test : Good (Function.uncurry F) C := ⟨hm, fun p => hb p.1 p.2⟩
  let rows (a b : ℝ) := avg v fun z => F ((a+z)/√3) (b^2/2+(a-2*z)^2/6)
  have bound : Good (Function.uncurry rows) C :=
    (test.comp (g := fun p : (ℝ × ℝ) × ℝ =>
      ((p.1.1+p.2)/√3,p.1.2^2/2+(p.1.1-2*p.2)^2/6)) (by fun_prop)).avg hv
  have first := orthogonal (by positivity : 0 < 2*v) rows bound.meas (fun n d => bound.bound (n,d))
  rw [show 2*v/2 = v by ring] at first
  refine first.trans ?_
  let score (q : ℝ) := avg v fun n => F n q
  have basic : Good score C :=
    (test.comp (g := fun p : ℝ × ℝ => (p.2,p.1)) (by fun_prop)).avg hv
  have ip := integrable 0 hv
  have hi := Radius.test (ip.mul_prod ip)
    (show Measurable (fun p : ℝ × ℝ => p.1^2+p.2^2) by fun_prop) basic.meas ⟨C,basic.bound⟩
  have hr := Radius.polar hv score
  rw [Measure.volume_eq_prod, integral_prod _ hi, ← radial_eq] at hr
  simp only [mul_assoc, integral_const_mul] at hr
  refine Eq.trans ?_ hr
  refine Eq.trans ?_ (standard hv zero_lt_two (fun b => avg v fun t => score (b^2+t^2)))
  exact congrArg (avg (2*v)) (funext fun b => second hv F test b)

#qsym_check_axioms push
end QSym.Distribution.Gaussian.Student
