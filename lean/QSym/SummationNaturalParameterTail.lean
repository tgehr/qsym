import QSym.SummationParameterTail

/-! Natural addition before coercion in a reciprocal series. -/
noncomputable section
namespace QSym.Summation

theorem unit_mulQ (c x : Option ℚ) (hc : c = some 1) : Functions.mulQ.apply c x = x := by
  cases x <;> simp [hc, Functions.mulQ, Function2.apply]

abbrev rationalIndex (i : Option ℕ) := Functions.castZQ.apply (Functions.castNZ.apply i)

def naturalParameterRow (offsetFirst : Bool) (k : Option ℕ) (c : Option ℚ) (n : ℕ) : Option ℚ :=
  let x := if offsetFirst then Functions.addN.apply k (some n) else Functions.addN.apply (some n) k
  Functions.mulQ.apply (Functions.mulQ.apply c (Functions.invQ.apply (rationalIndex x)))
    (Functions.invQ.apply (rationalIndex (Functions.addN.apply x (some 1))))

theorem naturalParameterRow_eq (offsetFirst : Bool) (k : Option ℕ) (c : Option ℚ) (n : ℕ) :
    naturalParameterRow offsetFirst k c n = parameterPairRow (rationalIndex k) c n := by
  let x := if offsetFirst then Functions.addN.apply k (some n) else Functions.addN.apply (some n) k
  have base : rationalIndex x = Functions.addQ.apply (rationalIndex (some n)) (rationalIndex k) := by
    cases k <;> cases offsetFirst <;>
      simp [x, rationalIndex, Functions.castNZ, Functions.castZQ, Functions.addN, Functions.addQ,
        Function1.apply, Function2.apply, _root_.add_comm]
  have succ : rationalIndex (Functions.addN.apply x (some 1)) =
      Functions.addQ.apply (rationalIndex (some n)) (Functions.addQ.apply (rationalIndex k) (some 1)) := by
    cases k <;> cases offsetFirst <;>
      simp [x, rationalIndex, Functions.castNZ, Functions.castZQ, Functions.addN, Functions.addQ,
        Function1.apply, Function2.apply, _root_.add_assoc, _root_.add_left_comm, _root_.add_comm]
  exact congrArg₂ Functions.mulQ.apply (congrArg (Functions.mulQ.apply c) (congrArg Functions.invQ.apply base))
    (congrArg Functions.invQ.apply succ)

private theorem rationalIndex_nonnegative (k : Option ℕ) (q : ℚ) (h : rationalIndex k = some q) : 0 ≤ q := by
  cases k with
  | none => simp [rationalIndex, Function1.apply] at h
  | some n =>
    simp [rationalIndex, Functions.castNZ, Functions.castZQ, Function1.apply] at h
    exact h ▸ Nat.cast_nonneg n

theorem natural_parameter_pair (f : ℕ → Option ℝ) (offsetFirst : Bool) (k : Option ℕ) (c : Option ℚ)
    (row : ∀ n, f n = Functions.castQR.apply (naturalParameterRow offsetFirst k c n)) :
    value norm (some f) = Functions.castQR.apply (Functions.mulQ.apply c (Functions.invQ.apply (rationalIndex k))) := by
  have e (n : ℕ) := (row n).trans (congrArg _ (naturalParameterRow_eq offsetFirst k c n))
  rw [funext e]
  exact (partial_parameter_values (rationalIndex k) c (rationalIndex_nonnegative k)).2

theorem natural_parameter_pair_Q (f : ℕ → Option ℚ) (offsetFirst : Bool) (k : Option ℕ) (c : Option ℚ)
    (row : ∀ n, f n = naturalParameterRow offsetFirst k c n) :
    value norm (some f) = Functions.mulQ.apply c (Functions.invQ.apply (rationalIndex k)) := by
  rw [funext (fun n => (row n).trans (naturalParameterRow_eq offsetFirst k c n))]
  exact (partial_parameter_values (rationalIndex k) c (rationalIndex_nonnegative k)).1

end QSym.Summation
