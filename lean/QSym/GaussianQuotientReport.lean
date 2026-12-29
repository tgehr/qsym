import QSym.GaussianQuotientClosed
import QSym.GaussianQuotientPush
import QSym.GaussianObservation

/-! Keep the failure marker at a zero denominator throughout the source
trace. It disappears only after pushing the bounded test to the radial
coordinate, whose density vanishes at zero. -/
noncomputable section
namespace QSym.Distribution.Gaussian.Ratio
open MeasureTheory

def marker (c n q : ℝ) : D ℝ := checked (fun x y => c*x/y) n q

def model (s v c : ℝ) : Option (D (D ℝ)) :=
  bindValue (Convolution.law (pdf 0 s)) (some fun x =>
    bindValue (Convolution.law (pdf 0 s)) (some fun y =>
      bindValue (Convolution.law (pdf 0 v)) (some fun z =>
        bindValue (Convolution.law (pdf 0 v)) (some fun w =>
          some (.dirac (marker c (x+y) ((x-y)^2+z^2+w^2)))))))

theorem terminal (c a b : ℝ) {n q : Option ℝ} (hn : n = some (c*a)) (hq : q = some b) :
    diracValue (Binding.conditionalValue (Value.nonzero q)
      (diracValue (Value.mul n (Value.inv q))) zeroValue) = some (.dirac (marker c a b)) := by
  rw [hn, hq]
  by_cases h : b = 0 <;>
    simp [h, Value.nonzero, Binding.conditionalValue, Value.mul, Value.inv, diracValue,
      zeroValue, marker, checked, div_eq_mul_inv]

private theorem evaluate {v c C : ℝ} (hv : 0 < v) (f : D ℝ → ℝ)
    (hg : Good (fun p : ℝ × ℝ => f (marker c p.1 p.2)) C) :
    RawIntegral (model (v/2) v c) f (avg (v/2) (fun x => avg (v/2) (fun y =>
      avg v (fun z => avg v (fun w => f (marker c (x+y) ((x-y)^2+z^2+w^2))))))) := by
  have hh := half_pos hv
  have joint := hg.comp (g := fun p : ((ℝ × ℝ) × ℝ) × ℝ =>
    (p.1.1.1 + p.1.1.2, (p.1.1.1 - p.1.1.2)^2 + p.1.2^2 + p.2^2)) (by fun_prop)
  refine step hh (((joint.avg hv).avg hv).avg hh) (fun x => ?_)
  refine step hh (((joint.avg hv).avg hv).section_at x) (fun y => ?_)
  refine step hv ((joint.avg hv).section_at (x,y)) (fun z => ?_)
  exact step hv (joint.section_at ((x,y),z)) (fun _ => rfl)

variable {s v c : ℝ}

theorem support (s v c : ℝ) : SampleTrace.Supported (model s v c) := by
  unfold model
  iterate 4 refine SampleTrace.Supported.bind _ (fun _ => ?_)
  exact SampleTrace.Supported.point _ _

theorem mass (hs : s = v/2) (hv : 0 < v) : massValue (model s v c) = some 1 := by
  subst s
  have h := evaluate (c:=c) (C:=1) hv (fun _ => 1) ⟨measurable_const, fun _ => by simp⟩
  simp only [avg, mul_one, integral 0 hv, integral 0 (half_pos hv)] at h
  exact h

theorem law (hs : s = v/2) (hv : 0 < v) (hc : c ≠ 0) :
    MarkedBoundedEq (model s v c) (withFailure (Convolution.law (density v c)) 0) := by
  subst s
  rw [← funext (closed hv hc)]
  refine observe (v:=v) (w:=chi v) (fun n q => c*n/q)
    (by unfold Function.uncurry; fun_prop) (by simp [chi])
    (mixture_integrable hv hc) ?_ (image hv hc)
  intro f C hg
  refine (evaluate hv f hg).trans ?_
  unfold avg
  exact congrArg some (push hv (fun n q => f (marker c n q)) hg.meas
    (fun n q => hg.bound (n,q)))

theorem report {d : Option (D (D ℝ))} (h : SampleTrace.Same d (model s v c))
    (hs : s = v/2) (hv : 0 < v) (hc : c ≠ 0) :
    MarkedBoundedEq d (withFailure (Convolution.law (density v c)) 0) :=
  transport h (law hs hv hc)

#qsym_check_axioms terminal
#qsym_check_axioms mass
#qsym_check_axioms report
end QSym.Distribution.Gaussian.Ratio
