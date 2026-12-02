import QSym.Functions

/-!
The square root of a nonnegative literal and the logarithm of a positive one
are defined, and they are not zero at a positive literal, and at one other
than one. Identities of fractions, and the constants of recurrences, take them
as opaque atoms; certificates take no tactics, so the sign of the literal is
decided.
-/

namespace QSym.Value

theorem sqrt_defined_int (z : ℤ) (hz : 0 ≤ z) : Defined (Functions.sqrtR.apply (some (z : ℝ))) :=
  (Function1.defined _ _).mpr ⟨_, rfl, Int.cast_nonneg.mpr hz⟩

theorem sqrt_defined_rat (q : ℚ) (hq : 0 ≤ q) : Defined (Functions.sqrtR.apply (some (q : ℝ))) :=
  (Function1.defined _ _).mpr ⟨_, rfl, Rat.cast_nonneg.mpr hq⟩

theorem log_defined_int (z : ℤ) (hz : 0 < z) : Defined (Functions.logR.apply (some (z : ℝ))) :=
  (Function1.defined _ _).mpr ⟨_, rfl, Int.cast_pos.mpr hz⟩

theorem log_defined_rat (q : ℚ) (hq : 0 < q) : Defined (Functions.logR.apply (some (q : ℝ))) :=
  (Function1.defined _ _).mpr ⟨_, rfl, Rat.cast_pos.mpr hq⟩

theorem sqrt_ne_zero_int (z : ℤ) (hz : 0 < z) : Real.sqrt (z : ℝ) ≠ 0 :=
  Real.sqrt_ne_zero'.mpr (Int.cast_pos.mpr hz)

theorem sqrt_ne_zero_rat (q : ℚ) (hq : 0 < q) : Real.sqrt (q : ℝ) ≠ 0 :=
  Real.sqrt_ne_zero'.mpr (Rat.cast_pos.mpr hq)

theorem log_ne_zero_int (z : ℤ) (hz : 0 < z) (h1 : z ≠ 1) : Real.log (z : ℝ) ≠ 0 :=
  Real.log_ne_zero_of_pos_of_ne_one (Int.cast_pos.mpr hz) (fun h => h1 (Int.cast_eq_one.mp h))

theorem log_ne_zero_rat (q : ℚ) (hq : 0 < q) (h1 : q ≠ 1) : Real.log (q : ℝ) ≠ 0 :=
  Real.log_ne_zero_of_pos_of_ne_one (Rat.cast_pos.mpr hq) (fun h => h1 (Rat.cast_inj.mp (h.trans Rat.cast_one.symm)))

end QSym.Value
