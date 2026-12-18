import QSym.RefinementBase

namespace QSym.NaturalFloor

theorem exact {x : ℝ} {n : ℕ} (hl : (n : ℝ)≤x) (hu : x<(n : ℝ)+1) :
    Nat.floor x=n :=
  (Nat.floor_eq_iff ((Nat.cast_nonneg n).trans hl)).mpr ⟨hl,hu⟩

theorem through_int (x : Option ℝ) :
    Functions.floorN.apply (Functions.castQR.apply (Functions.castZQ.apply (Functions.floorR.apply x))) =
      Functions.floorN.apply x := by
  cases x with
  | none => rfl
  | some x =>
    simp [Function1.apply, Functions.floorN, Functions.floorR, Functions.castQR, Functions.castZQ,
      ← Int.floor_toNat]

theorem ratio {x : ℝ} {n d : ℕ} (hd : d ≠ 0) (h : x * (d:ℝ) = n) :
    Nat.floor x = n/d := by
  rw [(eq_div_iff (by exact_mod_cast hd)).mpr h, Nat.floor_div_eq_div]

/-- The scalar engine checks the identity on the original field expression,
    without trusting the proposal that produced the numerator and denominator. -/
theorem refines_ratio (x : Option ℝ) (n d : Option ℕ)
    (hx : Value.Refines (Value.not (Value.nonzero (Value.add
      (Value.mul x (Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply d))))
      (Value.mul (some (((-1) : Int) : ℝ))
        (Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply n))))))) (some true))
    (hd : Value.Refines (Functions.nonzeroZ.apply (Functions.castNZ.apply d)) (some true))
    (hn : Value.Defined n) (hdef : Value.Defined d) :
    Value.Refines (Functions.floorN.apply x) (Functions.divN.apply n d) := by
  cases x <;> cases n <;> cases d
  all_goals
    simp_all [Value.Refines, Value.Defined, Function1.apply, Function2.apply, Functions.floorN,
      Functions.divN, Functions.castQR, Functions.castZQ, Functions.castNZ, Functions.nonzeroZ,
      Value.not, Value.nonzero, Value.add, Value.mul, show Nat.div = (· / ·) by rfl]
  apply Eq.symm
  apply ratio hd
  exact eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg] using hx)

end QSym.NaturalFloor
