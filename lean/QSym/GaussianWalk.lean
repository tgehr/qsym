import QSym.GaussianMoment
import QSym.CountedSpline

/-! The law of `n` rounds, each of which moves a number `x` to `a·x+b` and by a
normal draw with the variance `w`, and of an end that does the same with `c`,
`d` and `v`. -/
noncomputable section
namespace QSym.Distribution.Gaussian.Walk
open Uniform.Spline

def center (n : ℕ) (s a b c d : ℝ) : ℝ := c*(a^n*s + drift n a*b) + d
def variance (n : ℕ) (a w c v : ℝ) : ℝ := c^2*drift n (a^2)*w + v

open scoped Classical in
def law (n : ℕ) (s a b w c d v : ℝ) : Option (D ℝ) :=
  let μ := center n s a b c d
  let u := variance n a w c v
  if u = 0 then some (.dirac μ) else Convolution.law (pdf μ u)

theorem nonneg (n : ℕ) (a c : ℝ) {w v : ℝ} (hw : 0 ≤ w) (hv : 0 ≤ v) :
    0 ≤ variance n a w c v := by
  have h : 0 ≤ drift n (a^2) := by
    induction n with
    | zero => simp [drift]
    | succ n ih => rw [drift_succ]; positivity
  unfold variance
  positivity

theorem mass {n : ℕ} {s a b w c d v : ℝ} (hw : 0 ≤ w) (hv : 0 ≤ v) :
    massValue (law n s a b w c d v) = some 1 := by
  unfold law
  dsimp only
  split
  · rfl
  · exact mass_one _ (lt_of_le_of_ne (nonneg n a c hw hv) (Ne.symm (by assumption)))

theorem Represents.unit {t m v} (h : Represents t id m v) : massValue t = some 1 := by
  simpa only [zero_mul,zero_add,massValue] using h.2 0 1

#qsym_check_axioms mass
end QSym.Distribution.Gaussian.Walk
