import QSym.SummationDecreasingTail

/-! Reciprocal tails with an offset supplied by the caller. -/
noncomputable section
namespace QSym.Summation

def parameterPairRow (a c : Option ℚ) (n : ℕ) : Option ℚ :=
  let i := Functions.castZQ.apply (Functions.castNZ.apply (some n))
  let inverse := fun k => Functions.invQ.apply (Functions.addQ.apply i k)
  Functions.mulQ.apply (Functions.mulQ.apply c (inverse a))
    (inverse (Functions.addQ.apply a (some 1)))

private theorem parameter_pair_value (f : ℕ → Option ℝ) (a c : Option ℚ)
    (pos : Functions.ltQ.apply (some 0) a = some true)
    (check : ∀ n, realMatch (f n) (Functions.castQR.apply (parameterPairRow a c n)) = some true) :
    ∃ v : ℚ, Functions.mulQ.apply c (Functions.invQ.apply a) = some v ∧
      value norm (some f) = some (v : ℝ) := by
  cases a with
  | none => simp [Function2.apply] at pos
  | some a =>
    have ha : 0 < a := by simpa [Functions.ltQ, Function2.apply] using pos
    cases c with
    | none =>
      have bad := check 0
      cases e : f 0 <;>
        simp [e, realMatch, parameterPairRow, Function1.apply, Function2.apply, Value.add, Value.mul,
          Value.nonzero, Value.not] at bad
    | some c =>
      refine ⟨c * a⁻¹, ?_, ?_⟩
      · simp [Functions.mulQ, Functions.invQ, Function1.apply, Function2.apply, ha.ne']
      · apply match_rational_pair _ _ a (a+1) c (c * a⁻¹) ha rfl rfl rfl
        intro n
        simpa [parameterPairRow, rationalPairRow, Functions.addQ, Function2.apply] using check n

theorem match_parameter_pair (f : ℕ → Option ℝ) (a c : Option ℚ)
    (pos : Functions.ltQ.apply (some 0) a = some true)
    (check : ∀ n, realMatch (f n) (Functions.castQR.apply (parameterPairRow a c n)) = some true) :
    value norm (some f) = Functions.castQR.apply (Functions.mulQ.apply c (Functions.invQ.apply a)) := by
  obtain ⟨v, out, sum⟩ := parameter_pair_value f a c pos check
  rw [sum, out]
  simp [Functions.castQR, Function1.apply]

theorem match_parameter_pair_Q (f : ℕ → Option ℚ) (a c : Option ℚ)
    (pos : Functions.ltQ.apply (some 0) a = some true)
    (check : ∀ n, realMatch (Functions.castQR.apply (f n))
      (Functions.castQR.apply (parameterPairRow a c n)) = some true) :
    value norm (some f) = Functions.mulQ.apply c (Functions.invQ.apply a) := by
  obtain ⟨v, out, sum⟩ := parameter_pair_value _ a c pos check
  exact (value_rat_of_cast f v sum).trans out.symm

end QSym.Summation
