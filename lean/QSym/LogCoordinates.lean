import QSym.LogSumCDF
import QSym.KnownValue

/-! Connect the evaluated expression to the two transported coordinates.
The endpoint equalities and the pointwise computation are supplied by
the caller. They do not depend on the form of the density or its CDF. -/
noncomputable section
namespace QSym.Distribution.LogConvolution
open SlidingLog GraphFibre Convolution

theorem edges {u v a b : ℝ} (lt : a < b)
    (ends : (u = a ∧ v = b) ∨ (v = a ∧ u = b)) :
    a = min u v ∧ b = max u v := by
  rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨(min_eq_left lt.le).symm, (max_eq_right lt.le).symm⟩
  · exact ⟨(min_eq_right lt.le).symm, (max_eq_left lt.le).symm⟩

theorem linearAxis (l h m k a b : ℝ) {p : ℝ → Option ℝ}
    (lh : l < h) (nz : m ≠ 0) (ab : a < b)
    (ends : (m*l+k = a ∧ m*h+k = b) ∨ (m*h+k = a ∧ m*l+k = b))
    (hp : ∀ x, p x = some (Uniform.pdf l h x)) :
    Coordinate (weightValue (some p) lebesgueValue) (fun x => m*x+k) (Uniform.pdf a b) := by
  rw [weight_law hp]
  exact ⟨linear m k lh nz (edges ab ends).1 (edges ab ends).2, Uniform.mass_one ab⟩

#qsym_check_axioms linearAxis

theorem axis (l h m k a b : ℝ) {p : ℝ → Option ℝ}
    (lh : l < h) (nz : m ≠ 0) (ab : a < b)
    (ends : (m*l+k = a ∧ m*h+k = b) ∨ (m*h+k = a ∧ m*l+k = b))
    (hp : ∀ x, p x = some (Uniform.pdf l h x)) :
    Coordinate (weightValue (some p) lebesgueValue) (fun x => Real.exp (m*x+k))
      (shifted a b) :=
  coordinate l h m k lh nz (edges ab ends).1 (edges ab ends).2 hp

theorem swapped {x y : Option ℝ} {a b : ℝ} (hx : x = some a) (hy : y = some b) :
    Value.add y x = some (a+b) :=
  (Known.add hy hx).trans (congrArg some (add_comm b a))

theorem positiveLog {x : Option ℝ} {a : ℝ} (hx : x = some a) (ha : 0 < a) :
    diracValue (diracValue (Functions.logR.apply x)) = safe a := by
  subst x
  simp [safe, Functions.logR, Function1.apply, diracValue, ha]

theorem guardedLog {x : Option ℝ} {a : ℝ} (hx : x = some a) :
    Binding.conditionalValue (Value.lt (some ((0:ℤ) : ℝ)) x)
      (diracValue (diracValue (Functions.logR.apply x))) (diracValue zeroValue) = safe a := by
  subst x
  by_cases h : 0 < a <;>
    simp [safe, Binding.conditionalValue, Value.lt, Functions.logR, Function1.apply,
      diracValue, zeroValue, h]

theorem checkedLog (x : ℝ) :
    Binding.conditionalValue (Value.not (Value.nonzero (massValue (some (.dirac x)))))
      (diracValue zeroValue)
      (bindValue (some (.dirac x)) (some fun y =>
        Binding.conditionalValue (Value.lt (some ((0:ℤ) : ℝ)) (some y))
          (diracValue (diracValue (Functions.logR.apply (some y)))) (diracValue zeroValue))) =
      safe x := by
  simp only [guardedLog rfl]
  simp [Binding.conditionalValue, Value.nonzero, Value.not, massValue, integrate, bindValue, bind]

theorem area {p : Option (D ℝ)} {a b c d z t : ℝ} (ab : a < b) (cd : c < d)
    (h : RawIntegral p (fun x => if x ≤ t then 1 else 0)
      (∫ x, shifted a b x * cumulative c d (z-x))) :
    RawIntegral p (fun x => if x ≤ t then 1 else 0) (cumulativeSum a b c d z) :=
  (overlap ab cd z) ▸ h

theorem unit {a b c d : ℝ} (ab : a < b) (cd : c < d) :
    massValue (law (pdf a b c d)) = some 1 :=
  (pairLaw ab cd).mass.symm.trans (sum_mass_one (unitRay ab) (unitRay cd))

#qsym_check_axioms axis
#qsym_check_axioms swapped
#qsym_check_axioms positiveLog
#qsym_check_axioms guardedLog
#qsym_check_axioms checkedLog
#qsym_check_axioms area
#qsym_check_axioms unit
end QSym.Distribution.LogConvolution
