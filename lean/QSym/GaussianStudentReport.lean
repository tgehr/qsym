import QSym.GaussianObservation
import QSym.GaussianStudentImage
import QSym.GaussianStudentPush
import QSym.GaussianStudentTerminal

/-! Observation of the studentized mean of three independent centered
Gaussian draws. Their common positive variance cancels. -/
noncomputable section
namespace QSym.Distribution.Gaussian.Student
open MeasureTheory Real Ratio

def model (v : ℝ) : Option (D (D ℝ)) :=
  bindValue (Convolution.law (pdf 0 v)) (some fun x =>
    bindValue (Convolution.law (pdf 0 v)) (some fun y =>
      bindValue (Convolution.law (pdf 0 v)) (some fun z =>
        some (.dirac (marker ((x+y+z)/√3) (residual x y z))))))

variable {v : ℝ}

theorem support (v : ℝ) : SampleTrace.Supported (model v) := by
  unfold model
  iterate 3 refine SampleTrace.Supported.bind _ (fun _ => ?_)
  exact SampleTrace.Supported.point _ _

private theorem evaluate {C : ℝ} (hv : 0 < v) (f : D ℝ → ℝ)
    (hg : Good (fun p : ℝ × ℝ => f (marker p.1 p.2)) C) :
    RawIntegral (model v) f (avg v (fun x => avg v (fun y =>
      avg v (fun z => f (marker ((x+y+z)/√3) (residual x y z)))))) := by
  have joint := hg.comp (g := fun p : (ℝ × ℝ) × ℝ =>
    ((p.1.1+p.1.2+p.2)/√3, residual p.1.1 p.1.2 p.2)) (by unfold residual; fun_prop)
  refine step hv ((joint.avg hv).avg hv) (fun x => ?_)
  refine step hv ((joint.avg hv).section_at x) (fun y => ?_)
  exact step hv (joint.section_at (x,y)) (fun _ => rfl)

theorem mass (hv : 0 < v) : massValue (model v) = some 1 := by
  have h := evaluate (C:=1) hv (fun _ => 1) ⟨measurable_const, fun _ => by simp⟩
  simp only [avg, mul_one, integral 0 hv] at h
  exact h

theorem law (hv : 0 < v) :
    MarkedBoundedEq (model v) (withFailure (Convolution.law density) 0) := by
  refine observe (v:=v) (w:=radial v) (fun n q => √2*n/√q)
    (by unfold Function.uncurry; fun_prop) (by simp [radial])
    density_integrable ?_ (image hv)
  intro f C hg
  refine (evaluate hv f hg).trans ?_
  unfold avg
  exact congrArg some (push hv (fun n q => f (marker n q)) hg.meas
    (fun n q => hg.bound (n,q)))

theorem report {d : Option (D (D ℝ))} (h : SampleTrace.Same d (model v)) (hv : 0 < v) :
    MarkedBoundedEq d (withFailure (Convolution.law density) 0) :=
  transport h (law hv)

#qsym_check_axioms mass
#qsym_check_axioms report
end QSym.Distribution.Gaussian.Student
