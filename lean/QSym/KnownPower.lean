import QSym.CylinderLaw

/-! Functions that exponential functions, logarithms and roots give: powers with
real exponents, cube roots, logarithms to other bases and the length of a pair.
Also the sign of a number. -/
namespace QSym.Known
variable {x y : Option ℝ} {a b : ℝ}

theorem power_above (hx : x = some a) (h : 0 < a) : Functions.powerR.apply x y = Functions.expR.apply (Value.mul y (Functions.logR.apply x)) := by
  subst hx
  cases y with
  | none => rfl
  | some b => simp [Function2.apply, Function1.apply, Functions.powerR, Functions.expR, Functions.logR, Value.mul, h, Real.rpow_def_of_pos h, mul_comm]
theorem power_zero (hx : x = some a) (h : a = 0) (hy : y = some b) (hb : 0 < b) : Functions.powerR.apply x y = some 0 := by
  subst hx h hy
  simp [Function2.apply, Functions.powerR, hb.le, Real.zero_rpow hb.ne']
theorem power_least (hx : x = some a) (h : 0 ≤ a) (hy : y = some b) (hb : 0 < b) : Functions.powerR.apply x y = some (if decide (0 < a) = true then Real.exp (b * Real.log a) else 0) := by
  rcases h.eq_or_lt with h | h
  · rw [power_zero hx h.symm hy hb, if_neg (by rw [← h]; simp)]
  · rw [power_above hx h, hx, hy]
    simp [Function1.apply, Functions.expR, Functions.logR, Value.mul, h]
/-- A negative number has no power whose exponent is not whole. -/
theorem power_below (hx : x = some a) (h : a < 0) (hy : y = some b) (hb : (⌊b⌋ : ℝ) ≠ b) : Functions.powerR.apply x y = none := by
  subst hx hy
  have : ¬ ∃ n : ℤ, b = n := fun ⟨n, e⟩ => hb (by rw [e, Int.floor_intCast])
  simp [Function2.apply, Functions.powerR, not_lt.2 h.le, h.ne, h, this]

theorem exp2 : Functions.exp2R.apply x = Functions.expR.apply (Value.mul x (Functions.logR.apply (some 2))) := by
  cases x with
  | none => rfl
  | some a => simp [Function1.apply, Functions.exp2R, Functions.expR, Functions.logR, Value.mul, Real.rpow_def_of_pos (zero_lt_two (α := ℝ)), mul_comm]
private theorem based {c : ℝ} (hc : 1 < c) : Value.mul (Functions.logR.apply x) (Value.inv (Functions.logR.apply (some c))) = (Functions.logR.apply x).map (· / Real.log c) := by
  have h : Functions.logR.apply (some c) = some (Real.log c) := by simp [Function1.apply, Functions.logR, zero_lt_one.trans hc]
  rw [h]
  cases Functions.logR.apply x with
  | none => rfl
  | some a => simp [Value.inv, Value.mul, (Real.log_pos hc).ne', div_eq_mul_inv]
theorem log2 : Functions.log2R.apply x = Value.mul (Functions.logR.apply x) (Value.inv (Functions.logR.apply (some 2))) := by
  rw [based one_lt_two]
  cases x with
  | none => rfl
  | some a => by_cases h : 0 < a <;> simp [Function1.apply, Functions.log2R, Functions.logR, h]
theorem log10 : Functions.log10R.apply x = Value.mul (Functions.logR.apply x) (Value.inv (Functions.logR.apply (some 10))) := by
  rw [based (by norm_num)]
  cases x with
  | none => rfl
  | some a => by_cases h : 0 < a <;> simp [Function1.apply, Functions.log10R, Functions.logR, h]
theorem hypot : Functions.hypotR.apply x y = Functions.sqrtR.apply (Value.add (Value.mul x x) (Value.mul y y)) := by
  cases x with
  | none => rfl
  | some a => cases y with
    | none => rfl
    | some b => simp [Function2.apply, Function1.apply, Functions.hypotR, Functions.sqrtR, Value.add, Value.mul, sq, add_nonneg (mul_self_nonneg a) (mul_self_nonneg b)]

private theorem third {a : ℝ} (h : 0 < a) : a ^ (3⁻¹ : ℝ) = Real.exp (Real.log a / 3) := by rw [Real.rpow_def_of_pos h, div_eq_mul_inv]
theorem cbrt_above (hx : x = some a) (h : 0 < a) : Functions.cbrtR.apply x = Functions.expR.apply (Value.mul (Functions.logR.apply x) (some (1/3))) := by
  subst hx
  simp [Function1.apply, Functions.cbrtR, Functions.expR, Functions.logR, Value.mul, h, not_lt.2 h.le, Real.rpow_def_of_pos h]
theorem cbrt_below (hx : x = some a) (h : a < 0) :
    Functions.cbrtR.apply x = Value.mul (some (-1)) (Functions.expR.apply (Value.mul (Functions.logR.apply (Value.mul (some (-1)) x)) (some (1/3)))) := by
  subst hx
  simp [Function1.apply, Functions.cbrtR, Functions.expR, Functions.logR, Value.mul, h, Real.rpow_def_of_pos (neg_pos.2 h)]
theorem cbrt_zero (hx : x = some a) (h : a = 0) : Functions.cbrtR.apply x = some 0 := by
  subst hx h
  simp [Function1.apply, Functions.cbrtR]
theorem cbrt_pieces (hx : x = some a) : Functions.cbrtR.apply x =
    some ((if decide (0 < a) = true then Real.exp (Real.log a / ((3 : ℕ) : ℝ)) else 0) + (if decide (a < 0) = true then -Real.exp (Real.log (-a) / ((3 : ℕ) : ℝ)) else 0)) := by
  subst hx
  rcases lt_trichotomy a 0 with h | h | h
  · simp [Function1.apply, Functions.cbrtR, h, not_lt.2 h.le, third (neg_pos.2 h)]
  · subst h; simp [Function1.apply, Functions.cbrtR]
  · simp [Function1.apply, Functions.cbrtR, h, not_lt.2 h.le, third h]
theorem cbrt_least (hx : x = some a) (h : decide (0 < a) = false) : Functions.cbrtR.apply x = some (if decide (a < 0) = true then -Real.exp (Real.log (-a) / ((3 : ℕ) : ℝ)) else 0) := by
  rw [cbrt_pieces hx, h, if_neg Bool.false_ne_true, zero_add]
theorem cbrt_none (hx : x = some a) (h : decide (0 < a) = false) (h' : decide (a < 0) = false) : Functions.cbrtR.apply x = some 0 := by
  rw [cbrt_least hx h, h', if_neg Bool.false_ne_true]

/-! The sign of a number. -/

theorem sign_above (hx : x = some a) (h : 0 < a) : Reads Int.cast (Functions.signR.apply x) 1 := by
  subst hx
  exact ⟨1, by simp [Function1.apply, Functions.signR, h, not_lt.2 h.le], Int.cast_one⟩
theorem sign_below (hx : x = some a) (h : a < 0) : Reads Int.cast (Functions.signR.apply x) (-1) := by
  subst hx
  exact ⟨-1, by simp [Function1.apply, Functions.signR, h], by simp⟩
theorem sign_zero (hx : x = some a) (h : a = 0) : Reads Int.cast (Functions.signR.apply x) 0 := by
  subst hx h
  exact ⟨0, by simp [Function1.apply, Functions.signR], Int.cast_zero⟩
theorem sign_pieces (hx : x = some a) : Reads Int.cast (Functions.signR.apply x) ((if decide (0 < a) = true then 1 else 0) + (if decide (a < 0) = true then -1 else 0)) := by
  rcases lt_trichotomy a 0 with h | h | h
  · simpa [h, not_lt.2 h.le] using sign_below hx h
  · simpa [h] using sign_zero hx h
  · simpa [h, not_lt.2 h.le] using sign_above hx h
theorem sign_least (hx : x = some a) (h : decide (0 < a) = false) : Reads Int.cast (Functions.signR.apply x) (if decide (a < 0) = true then -1 else 0) := by
  have := sign_pieces hx
  rwa [h, if_neg Bool.false_ne_true, zero_add] at this
theorem sign_none (hx : x = some a) (h : decide (0 < a) = false) (h' : decide (a < 0) = false) : Reads Int.cast (Functions.signR.apply x) 0 := by
  have := sign_least hx h
  rwa [h', if_neg Bool.false_ne_true] at this
end QSym.Known
