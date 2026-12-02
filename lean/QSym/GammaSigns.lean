import QSym.RefinementBase

/-!
The sign of the Gamma function, as the rules state it: it has no zeros, so
where it is defined it is not zero. The statement is that of the fact
`real_gamma_nonzero`, as the rule compiler writes it.
-/

namespace QSym.Value

/-- The Gamma function has no zeros: where it is defined it is not zero. -/
theorem refines_gamma_nonzero (v_x : Option (Ty.denote .real)) :
    Refines (nonzero (Functions.gammaR.apply v_x)) (some true) := by
  classical
  intro v hv
  cases v_x with
  | none => simp [Function1.apply, nonzero] at hv
  | some x =>
    by_cases hd : ∀ n : ℕ, x ≠ -(n : ℝ)
    · have he : Functions.gammaR.apply (some x) = some (Real.Gamma x) := by
        simp [Function1.apply, Functions.gammaR, hd]
      rw [he] at hv
      simp only [nonzero, Option.map_some', Option.some.injEq] at hv
      rw [← hv]
      simp [Real.Gamma_ne_zero hd]
    · have he : Functions.gammaR.apply (some x) = none := by
        simp [Function1.apply, Functions.gammaR, hd]
      rw [he] at hv
      simp [nonzero] at hv

end QSym.Value
