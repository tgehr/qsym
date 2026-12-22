import QSym.MaskFunctions

/-! A product of a value with a sum of two, where the product of the value with
one summand reads as a value of its own on its domain: the product with the
other summand plus that value, under that domain. The pointwise normal form so
splits `n⁻¹·(2·P+n²-n)` into `n⁻¹·(2·P)` and `n-1` where `n ≠ 0`. -/
namespace QSym

theorem Value.mul_add_split (a v u c : Option ℝ) (p : Option Bool) (outerLeft innerLeft : Bool)
    (hd : Domain.Correct (Value.mul a v) p) (h : Value.Refines (Value.mul a v) c) :
    (let s := if innerLeft then Value.add v u else Value.add u v
     if outerLeft then Value.mul a s else Value.mul s a) =
      (if p == some true then
        (let w := if outerLeft then Value.mul a u else Value.mul u a
         if innerLeft then Value.add c w else Value.add w c) else none) := by
  rw [hd]
  cases a with
  | none => cases outerLeft <;> cases innerLeft <;> simp [Value.mul, Value.add]
  | some x =>
    cases v with
    | none => cases outerLeft <;> cases innerLeft <;> simp [Value.mul, Value.add]
    | some y =>
      have hc : c = some (x * y) := h (x * y) (by simp [Value.mul])
      subst hc
      cases u with
      | none => cases outerLeft <;> cases innerLeft <;> simp [Value.mul, Value.add]
      | some z => cases outerLeft <;> cases innerLeft <;> simp [Value.mul, Value.add] <;> ring

end QSym
