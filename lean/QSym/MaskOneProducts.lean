import QSym.Binding

/-! A product of a mask of one by a value: the mask of the value where the value
is defined, as an indicator times a value that may be undefined reads; and the
embeddings of the naturals, integers and rationals map a mask of one to the mask
of one. -/

namespace QSym.Binding

theorem mul_mask_one_left {α : Type} [MulZeroOneClass α] (c : Option Bool) (x : Option α) :
    Value.mul (Value.mask c (some 1)) x = guardValue (definedValue x) (Value.mask c x) := by
  cases c with
  | none => cases x <;> rfl
  | some b => cases b <;> cases x <;> simp [Value.mul, Value.mask, guardValue, definedValue]

theorem mul_mask_one_right {α : Type} [MulZeroOneClass α] (c : Option Bool) (x : Option α) :
    Value.mul x (Value.mask c (some 1)) = guardValue (definedValue x) (Value.mask c x) := by
  cases c with
  | none => cases x <;> rfl
  | some b => cases b <;> cases x <;> simp [Value.mul, Value.mask, guardValue, definedValue]

theorem cast_mask_one_NZ (c : Option Bool) :
    Functions.castNZ.apply (Value.mask c (some (1 : ℕ))) = Value.mask c (some (1 : ℤ)) := by
  cases c with
  | none => rfl
  | some b => cases b <;> simp [Function1.apply, Functions.castNZ, Value.mask]

theorem cast_mask_one_ZQ (c : Option Bool) :
    Functions.castZQ.apply (Value.mask c (some (1 : ℤ))) = Value.mask c (some (1 : ℚ)) := by
  cases c with
  | none => rfl
  | some b => cases b <;> simp [Function1.apply, Functions.castZQ, Value.mask]

theorem cast_mask_one_QR (c : Option Bool) :
    Functions.castQR.apply (Value.mask c (some (1 : ℚ))) = Value.mask c (some (1 : ℝ)) := by
  cases c with
  | none => rfl
  | some b => cases b <;> simp [Function1.apply, Functions.castQR, Value.mask]

end QSym.Binding
