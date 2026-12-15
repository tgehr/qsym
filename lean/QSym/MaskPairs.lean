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

/-- Two strict factors around an opaque term are their product beside it, on
the certified domain of that product, which any value that the product refines
may stand for. -/
theorem Value.mul_pair_combine (a b x c : Option ℝ) (p : Option Bool) (outerLeft innerLeft : Bool)
    (hd : Domain.Correct (Value.mul a b) p) (h : Value.Refines (Value.mul a b) c) :
    (let t := if innerLeft then Value.mul b x else Value.mul x b
     if outerLeft then Value.mul a t else Value.mul t a) =
      (if p == some true then Value.mul x c else none) := by
  rw [hd]
  cases a with
  | none => cases outerLeft <;> cases innerLeft <;> simp [Value.mul]
  | some u =>
    cases b with
    | none => cases outerLeft <;> cases innerLeft <;> simp [Value.mul]
    | some v =>
      have hc : c = some (u * v) := h (u * v) (by simp [Value.mul])
      subst hc
      cases x with
      | none => cases outerLeft <;> cases innerLeft <;> simp [Value.mul]
      | some w =>
        cases outerLeft <;> cases innerLeft <;> simp [Value.mul] <;> ring

/-- The same where a mask encloses the inner product, whose other factor is
defined everywhere, as its own certificate of definedness says: the mask keeps
its test. -/
theorem Value.mul_mask_pair_combine (a b x c : Option ℝ) (q p : Option Bool) (outerLeft innerLeft : Bool)
    (hb : Domain.Correct b (some true))
    (hd : Domain.Correct (Value.mul a b) p) (h : Value.Refines (Value.mul a b) c) :
    (let t := Value.mask q (if innerLeft then Value.mul b x else Value.mul x b)
     if outerLeft then Value.mul a t else Value.mul t a) =
      (if p == some true then Value.mask q (Value.mul x c) else none) := by
  rw [hd]
  obtain ⟨v, rfl⟩ : ∃ v, b = some v := by
    cases b with
    | none => simp [Domain.Correct] at hb
    | some v => exact ⟨v, rfl⟩
  cases a with
  | none =>
    cases q with
    | none => cases outerLeft <;> cases innerLeft <;> simp [Value.mul, Value.mask]
    | some k => cases k <;> cases outerLeft <;> cases innerLeft <;> simp [Value.mul, Value.mask]
  | some u =>
    have hc : c = some (u * v) := h (u * v) (by simp [Value.mul])
    subst hc
    cases q with
    | none => cases outerLeft <;> cases innerLeft <;> simp [Value.mul, Value.mask]
    | some k =>
      cases k with
      | false => cases outerLeft <;> cases innerLeft <;> simp [Value.mul, Value.mask]
      | true =>
        cases x with
        | none => cases outerLeft <;> cases innerLeft <;> simp [Value.mul, Value.mask]
        | some w => cases outerLeft <;> cases innerLeft <;> simp [Value.mul, Value.mask] <;> ring

/-- A total factor can be moved inside an Iverson bracket. A partial
factor could be missing at a point outside the bracket. -/
theorem Value.mul_mask_total (p : Option Bool) (w a b : Option ℝ) (left : Bool)
    (hw : w = Value.mask p a) (hb : Domain.Correct b (some true)) :
    (if left then Value.mul w b else Value.mul b w) =
      Value.mask p (if left then Value.mul a b else Value.mul b a) := by
  subst w
  cases b with
  | none => simp [Domain.Correct] at hb
  | some v =>
    rcases p with _ | _ | _ <;> cases left <;> cases a <;> simp [Value.mul, Value.mask]

end QSym
