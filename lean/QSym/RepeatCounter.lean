import QSym.Functions
import QSym.AxiomCheck

namespace QSym

/-- The initial counter of a natural repeat is widened, clipped to the
nonnegative reals and rounded down. The entire operation preserves a
partial natural argument, including the missing value. -/
noncomputable def repeatCounter (n : Option ℕ) : Option ℕ :=
  Functions.floorN.apply (Functions.maxR.apply (some ((0:ℤ):ℝ))
    (Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply n))))

theorem repeatCounter_eq : @id (Option ℕ) = repeatCounter := by
  funext n
  cases n with
  | none => rfl
  | some n =>
    simp [repeatCounter, Function1.apply, Function2.apply, Functions.floorN, Functions.maxR,
      Functions.castNZ, Functions.castZQ, Functions.castQR]

#qsym_check_axioms repeatCounter_eq

end QSym
