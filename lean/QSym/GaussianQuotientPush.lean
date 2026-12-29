import QSym.GaussianOrthogonal
import QSym.GaussianRadialThree
import QSym.GaussianTests

/-! Retain the sum coordinate as an independent Gaussian score. Integrate
the orthogonal difference and two independent coordinates through their
squared radius. The terminal test may use both coordinates jointly. -/
noncomputable section
namespace QSym.Distribution.Gaussian.Ratio
open MeasureTheory

private theorem move_inner {v : ℝ} (hv : 0 < v) (g : ℝ → ℝ → ℝ → ℝ)
    {C : ℝ} (hg : Good (fun p : (ℝ × ℝ) × ℝ => g p.1.1 p.1.2 p.2) C) :
    avg v (fun x => avg v (fun y => avg v (g x y))) =
      avg v (fun y => avg v (fun z => avg v (fun x => g x y z))) := by
  have outer : Good (Function.uncurry (fun x y => avg v (g x y))) C := hg.avg hv
  have inner (y : ℝ) : Good (Function.uncurry (fun x z => g x y z)) C :=
    hg.comp (g := fun p : ℝ × ℝ => ((p.1,y),p.2)) (by fun_prop)
  refine (swap hv (fun x y => avg v (g x y)) outer).trans ?_
  exact congrArg (avg v) (funext fun y => swap hv (fun x z => g x y z) (inner y))

theorem push {v : ℝ} (hv : 0 < v) (F : ℝ → ℝ → ℝ)
    (hm : Measurable (Function.uncurry F)) {C : ℝ} (hb : ∀ n q, ‖F n q‖ ≤ C) :
    (∫ x, pdf 0 (v/2) x * ∫ y, pdf 0 (v/2) y * ∫ z, pdf 0 v z * ∫ w, pdf 0 v w *
      F (x+y) ((x-y)^2+z^2+w^2)) =
      ∫ q, chi v q * ∫ n, pdf 0 v n * F n q := by
  have test : Good (Function.uncurry F) C := ⟨hm, fun p => hb p.1 p.2⟩
  let g (d n z w : ℝ) := F n (d^2+z^2+w^2)
  let rows (n d : ℝ) := avg v (fun z => avg v (g d n z))
  have joint : Good
      (fun p : ((ℝ × ℝ) × ℝ) × ℝ => g p.1.1.2 p.1.1.1 p.1.2 p.2) C :=
    test.comp (g := fun p : ((ℝ × ℝ) × ℝ) × ℝ =>
      (p.1.1.1,p.1.1.2^2 + p.1.2^2 + p.2^2)) (by fun_prop)
  have bound : Good (Function.uncurry rows) C := (joint.avg hv).avg hv
  refine (orthogonal hv rows bound.meas (fun n d => bound.bound (n,d))).trans ?_
  let score (q : ℝ) := avg v (fun n => F n q)
  have basic : Good score C :=
    (test.comp (g := fun p : ℝ × ℝ => (p.2,p.1)) (by fun_prop)).avg hv
  refine Eq.trans ?_ (radialThree hv score basic.meas basic.bound)
  apply congrArg (avg v)
  funext d
  have hd : Good (fun p : (ℝ × ℝ) × ℝ => g d p.1.1 p.1.2 p.2) C :=
    joint.comp (g := fun p : (ℝ × ℝ) × ℝ => (((p.1.1,d),p.1.2),p.2)) (by fun_prop)
  exact move_inner hv (g d) hd

#qsym_check_axioms push
end QSym.Distribution.Gaussian.Ratio
