import QSym.SummationLinearity

/-! A factor that does not read the index of a series of shifted powers, as
`∑ c·q^(i+k)`, comes out of it as out of a series of powers: the terms of the
series are present exactly where its first term is. -/

noncomputable section
namespace QSym.SummationLinearity
open Summation

/-- A factor that does not read the index comes out of a series whose terms are
present exactly where its first term is. -/
theorem factor_series {K : Type} [NormedField K] (left : Bool) (c : Option K) (power : ℕ → Option K)
    (hp : ∀ n, (power n).isSome = (power 0).isSome) :
    value norm (some (fun n => if left then Value.mul c (power n) else Value.mul (power n) c)) =
      (power 0).bind (fun _ => Value.mask (Value.nonzero c) (Value.mul c (value norm (some power)))) := by
  apply factor_present (power 0) c (g := power)
  · cases left
    · exact Factored.right c power
    · exact Factored.left c power
  · exact hp

theorem factor_shiftR (left : Bool) (c r : Option ℝ) (k : Option ℕ) :
    value norm (some (fun n : ℕ => if left then Value.mul c (Functions.powRN.apply r (Functions.addN.apply (some n) k))
      else Value.mul (Functions.powRN.apply r (Functions.addN.apply (some n) k)) c)) =
    (Functions.powRN.apply r (Functions.addN.apply (some 0) k)).bind (fun _ => Value.mask (Value.nonzero c) (Value.mul c
      (value norm (some (fun n : ℕ => Functions.powRN.apply r (Functions.addN.apply (some n) k)))))) :=
  factor_series left c (fun n => Functions.powRN.apply r (Functions.addN.apply (some n) k)) (fun n => by
    cases r <;> cases k <;> simp [Functions.powRN, Functions.addN, Function2.apply])

theorem factor_shiftC (left : Bool) (c r : Option ℂ) (k : Option ℕ) :
    value norm (some (fun n : ℕ => if left then Value.mul c (Functions.powCN.apply r (Functions.addN.apply (some n) k))
      else Value.mul (Functions.powCN.apply r (Functions.addN.apply (some n) k)) c)) =
    (Functions.powCN.apply r (Functions.addN.apply (some 0) k)).bind (fun _ => Value.mask (Value.nonzero c) (Value.mul c
      (value norm (some (fun n : ℕ => Functions.powCN.apply r (Functions.addN.apply (some n) k)))))) :=
  factor_series left c (fun n => Functions.powCN.apply r (Functions.addN.apply (some n) k)) (fun n => by
    cases r <;> cases k <;> simp [Functions.powCN, Functions.addN, Function2.apply])

theorem factor_shiftQR (left : Bool) (c : Option ℝ) (q : Option ℚ) (k : Option ℕ) :
    let power := fun i : ℕ => Functions.castQR.apply (Functions.powQN.apply q (Functions.addN.apply (some i) k))
    value norm (some (fun i => if left then Value.mul c (power i) else Value.mul (power i) c)) =
      (power 0).bind (fun _ => Value.mask (Value.nonzero c) (Value.mul c (value norm (some power)))) :=
  factor_series left c _ (fun n => by
    cases q <;> cases k <;> simp [Functions.castQR, Functions.powQN, Functions.addN, Function2.apply, Function1.apply])

end QSym.SummationLinearity
