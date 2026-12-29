import QSym.GaussianStudentDefs
import QSym.KnownValue

/-! Checked standardization of three Gaussian coordinates. Keep the
zero-variance marker even on the diagonal where all observations agree.
The guard establishing a strictly positive radicand is reached only
after the explicit nonzero test. -/
noncomputable section
namespace QSym.Distribution.Gaussian.Student
open Real

def marker (n q : ℝ) : D ℝ := if q = 0 then .zero else .dirac (√2*n/√q)

/-- Only the successful branch requires evaluation of the terminal
expression. At zero residual its denominator is allowed to be undefined. -/
theorem terminalUsing (x y z : ℝ) {l t d result : Option ℝ}
    (hl : l = some (-(3/2)*residual x y z)) (ht : t = some 0)
    (hd : d = some (3/2*residual x y z))
    (ok : 0 < residual x y z →
      result = some (√2 * ((x+y+z)/√3) / √(residual x y z))) :
    Binding.conditionalValue (Value.le l t)
      (Binding.conditionalValue (Value.nonzero d)
        (Binding.guardValue (Value.lt l t) (diracValue (diracValue result)))
        (diracValue zeroValue))
      (diracValue zeroValue) =
        some (.dirac (marker ((x+y+z)/√3) (residual x y z))) := by
  rw [hl, ht, hd]
  have hq : 0 ≤ residual x y z := by unfold residual; positivity
  generalize residual x y z = q at hq ok ⊢
  rcases hq.eq_or_lt with h | h
  · subst q
    simp [Value.nonzero, Value.le, Binding.conditionalValue, diracValue, zeroValue, marker]
  have hl' : -(3/2)*q < 0 := by nlinarith
  have hn : 3/2*q ≠ 0 := by positivity
  rw [ok h]
  simp [Value.nonzero, Value.le, Value.lt, Binding.conditionalValue, Binding.guardValue,
    diracValue, zeroValue, marker, h.ne', h, h.le, hl', hl'.le, hn]

private theorem standard (u q : ℝ) (hq : 0 < q) :
    (2*u) * (√(6*q))⁻¹ = √2 * (u/√3) / √q := by
  have h2 := sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)
  have h3 := sqrt_pos.mpr (by norm_num : (0:ℝ) < 3)
  have hs := sqrt_pos.mpr hq
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 6), show (6:ℝ) = 2*3 by norm_num,
    sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  field_simp
  ring_nf
  rw [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

private theorem inverseRadical {q : ℝ} {r : Option ℝ} (hr : r = some (6*q))
    (hq : 0 < q) : Value.inv (Functions.sqrtR.apply r) = some (√(6*q))⁻¹ := by
  have h : 0 < 6*q := by positivity
  exact Known.inv (Known.apply Functions.sqrtR hr h.le) (sqrt_pos.mpr h).ne'

theorem terminal (x y z : ℝ) {l t d m s r : Option ℝ}
    (hl : l = some (-(3/2)*residual x y z)) (ht : t = some 0)
    (hd : d = some (3/2*residual x y z))
    (hm : m = some ((x+y+z)/3)) (hs : s = some 6)
    (hr : r = some (6*residual x y z)) :
    Binding.conditionalValue (Value.le l t)
      (Binding.conditionalValue (Value.nonzero d)
        (Binding.guardValue (Value.lt l t)
          (diracValue (diracValue
            (Value.mul m (Value.mul s (Value.inv (Functions.sqrtR.apply r)))))))
        (diracValue zeroValue))
      (diracValue zeroValue) =
        some (.dirac (marker ((x+y+z)/√3) (residual x y z))) := by
  refine terminalUsing x y z hl ht hd fun hq => ?_
  refine (Known.mul hm (Known.mul hs (inverseRadical hr hq))).trans (congrArg some ?_)
  rw [← standard _ _ hq]
  ring

theorem terminalDirect (x y z : ℝ) {l t d m r : Option ℝ}
    (hl : l = some (-(3/2)*residual x y z)) (ht : t = some 0)
    (hd : d = some (3/2*residual x y z))
    (hm : m = some (2*(x+y+z)))
    (hr : r = some (6*residual x y z)) :
    Binding.conditionalValue (Value.le l t)
      (Binding.conditionalValue (Value.nonzero d)
        (Binding.guardValue (Value.lt l t)
          (diracValue (diracValue (Value.mul m (Value.inv (Functions.sqrtR.apply r))))))
        (diracValue zeroValue))
      (diracValue zeroValue) =
        some (.dirac (marker ((x+y+z)/√3) (residual x y z))) := by
  refine terminalUsing x y z hl ht hd fun hq => ?_
  exact (Known.mul hm (inverseRadical hr hq)).trans (congrArg some (standard _ _ hq))

#qsym_check_axioms terminalUsing
#qsym_check_axioms terminal
#qsym_check_axioms terminalDirect
end QSym.Distribution.Gaussian.Student
