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

/-- If the offset is zero, the first reciprocal is missing. A missing
coefficient is also strict, including when the other factors are zero. -/
private theorem parameterPairHole (a c : Option ℚ) (row : parameterPairRow a c 0 = none)
    (out : Functions.mulQ.apply c (Functions.invQ.apply a) = none) :
    value norm (some (parameterPairRow a c)) = Functions.mulQ.apply c (Functions.invQ.apply a) ∧
    value norm (some (fun n => Functions.castQR.apply (parameterPairRow a c n))) =
      Functions.castQR.apply (Functions.mulQ.apply c (Functions.invQ.apply a)) := by
  rw [out, undefined_term norm _ 0 row,
    undefined_term norm _ 0 (show Functions.castQR.apply (parameterPairRow a c 0) = none by
      simp [row, Function1.apply])]
  exact ⟨rfl, rfl⟩

theorem partial_parameter_values (a c : Option ℚ) (nonneg : ∀ q, a = some q → 0 ≤ q) :
    value norm (some (parameterPairRow a c)) = Functions.mulQ.apply c (Functions.invQ.apply a) ∧
    value norm (some (fun n => Functions.castQR.apply (parameterPairRow a c n))) =
      Functions.castQR.apply (Functions.mulQ.apply c (Functions.invQ.apply a)) := by
  cases a with
  | none =>
    apply parameterPairHole
    all_goals cases c <;> simp [parameterPairRow, Function1.apply, Function2.apply]
  | some a =>
    cases c with
    | none => apply parameterPairHole <;> rfl
    | some c =>
      by_cases hz : a = 0
      · subst a
        apply parameterPairHole <;> simp [parameterPairRow, Functions.castNZ, Functions.castZQ,
          Functions.addQ, Functions.invQ, Function1.apply, Function2.apply]
      · have pos : 0 < a := lt_of_le_of_ne (nonneg a rfl) (Ne.symm hz)
        have test : Functions.ltQ.apply (some 0) (some a) = some true := by
          simp [Functions.ltQ, Function2.apply, pos]
        have row (n : ℕ) : parameterPairRow (some a) (some c) n =
            some (c * ((n : ℚ)+a)⁻¹ * ((n : ℚ)+(a+1))⁻¹) := by
          simpa [parameterPairRow, rationalPairRow, Functions.addQ, Function2.apply] using
            rationalPairRow_some a (a+1) c n pos (by linarith)
        have check (n : ℕ) : realMatch (Functions.castQR.apply (parameterPairRow (some a) (some c) n))
            (Functions.castQR.apply (parameterPairRow (some a) (some c) n)) = some true := by
          rw [row]
          simp [realMatch, Functions.castQR, Function1.apply, Value.add, Value.mul, Value.nonzero, Value.not]
        exact ⟨match_parameter_pair_Q _ _ _ test check, match_parameter_pair _ _ _ test check⟩

private theorem nonnegative_of_leQ (a : Option ℚ) (bound : Functions.leQ.apply (some 0) a = some true)
    (q : ℚ) (hq : a = some q) : 0 ≤ q := by
  subst a
  simpa [Functions.leQ, Function2.apply] using bound

theorem partial_parameter_pair (f : ℕ → Option ℝ) (a c : Option ℚ)
    (bound : Functions.leQ.apply (some 0) a = some true)
    (row : ∀ n, f n = Functions.castQR.apply (parameterPairRow a c n)) :
    value norm (some f) = Functions.castQR.apply (Functions.mulQ.apply c (Functions.invQ.apply a)) := by
  rw [funext row]
  exact (partial_parameter_values a c (nonnegative_of_leQ a bound)).2

theorem partial_parameter_pair_Q (f : ℕ → Option ℚ) (a c : Option ℚ)
    (bound : Functions.leQ.apply (some 0) a = some true)
    (row : ∀ n, f n = parameterPairRow a c n) :
    value norm (some f) = Functions.mulQ.apply c (Functions.invQ.apply a) := by
  rw [funext row]
  exact (partial_parameter_values a c (nonnegative_of_leQ a bound)).1

end QSym.Summation
