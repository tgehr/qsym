import QSym.MaskFunctions

namespace QSym

/-- Two strict factors whose product refines one, around a mask of the
product of the other with the first, can be removed on the certified domain
of their product where the inner factor is defined everywhere, as its own
certificate of definedness says: the mask keeps its test. -/
theorem Value.mul_mask_pair_one (a b x one : Option ℝ) (q p : Option Bool) (outerLeft innerLeft : Bool)
    (hb : Domain.Correct b (some true))
    (hd : Domain.Correct (Value.mul a b) p) (h : Value.Refines (Value.mul a b) one)
    (h1 : one = some 1) :
    (let t := Value.mask q (if innerLeft then Value.mul b x else Value.mul x b)
     if outerLeft then Value.mul a t else Value.mul t a) =
      (if p == some true then Value.mask q x else none) := by
  subst one
  rw [hd]
  obtain ⟨v, rfl⟩ : ∃ v, b = some v := by
    cases b with
    | none => simp [Domain.Correct] at hb
    | some v => exact ⟨v, rfl⟩
  cases a with
  | none =>
    cases q with
    | none => cases outerLeft <;> cases innerLeft <;> simp [Value.mul, Value.mask]
    | some c => cases c <;> cases outerLeft <;> cases innerLeft <;> simp [Value.mul, Value.mask]
  | some u =>
    have hu : u * v = 1 := by
      have := Option.some.inj (h (u * v) (by simp [Value.mul]))
      exact this.symm
    have hv : v * u = 1 := by rw [mul_comm]; exact hu
    cases q with
    | none => cases outerLeft <;> cases innerLeft <;> simp [Value.mul, Value.mask]
    | some c =>
      cases c with
      | false => cases outerLeft <;> cases innerLeft <;> simp [Value.mul, Value.mask]
      | true =>
        cases x with
        | none => cases outerLeft <;> cases innerLeft <;> simp [Value.mul, Value.mask]
        | some w =>
          have close : ∀ t : ℝ, t = w * (u * v) → t = w := fun t ht => by rw [ht, hu, mul_one]
          cases outerLeft <;> cases innerLeft <;>
            simp [Value.mul, Value.mask] <;>
            (apply close; ring)

end QSym
