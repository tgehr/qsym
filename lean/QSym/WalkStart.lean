import QSym.WalkAligned

/-! Alignment of natural ranges with an arbitrary positive stride. -/
namespace QSym.WalkRange

/-- The difference is signed even when both bounds are natural. -/
def residue (a b s : Nat) : Nat := (((a : Int) - b) % s).toNat

theorem residueLift (a b s : Nat) (hs : 0 < s) :
    residue a b s = residue (a + b * (s-1)) 0 s := by
  have h : ((a + b * (s - 1) : Nat) : Int) = (a - (b : Int)) + b * (s : Int) := by
    rw [Int.ofNat_add, Int.ofNat_mul, Int.ofNat_sub hs, Int.mul_sub, Int.ofNat_one, Int.mul_one]
    omega
  unfold residue
  rw [h, Int.ofNat_zero, Int.sub_zero, Int.add_mul_emod_self_right]
#qsym_check_axioms residueLift

theorem congrResidue {a b s x y t : Nat} (ha : a = x) (hb : b = y) (hs : s = t) :
    residue a b s = residue x y t := by
  rw [ha, hb, hs]

theorem remainder (a s q r : Nat) (h : a = s*q+r) (hr : r < s) :
    residue a 0 s = r := by
  have e : a % s = r := by rw [h, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  unfold residue
  rw [Int.ofNat_zero, Int.sub_zero, ← Int.ofNat_emod, e, Int.toNat_ofNat]

theorem below (a b d : Nat) (h : b = a+d) (hd : 0 < d) : a < b := by omega

theorem residueCut (a b s c x y : Nat) (ha : a = c+x) (hb : b = c+y) :
    residue a b s = residue x y s := by
  unfold residue
  rw [show (a : Int) - b = (x : Int) - y by omega]

-- Keep the midpoint signed until after the division by the stride.
private theorem midpoint (x s : Int) (hs : 0 < s) :
    x / 2 % s = x % (2*s) / 2 := by
  have h := (Int.ediv_emod_unique (a := x) (b := 2*s) (by omega)).mp ⟨rfl,rfl⟩
  rw [Int.mul_assoc] at h
  exact ((Int.ediv_emod_unique (a := x / 2) (q := x / (2*s)) (r := x % (2*s) / 2)
    hs).mpr (by omega)).2

theorem firstAligned (lo hi s : Nat) (hs : 0 < s) (l r : Bool) :
    first lo hi s l r = (if l then lo+1 else lo) +
      (if l == r then residue hi (if l then lo+2 else lo) (2*s) / 2
       else if l then residue hi (lo+1) s else 0) := by
  have pos : 0 < (s : Int) := by omega
  cases l <;> cases r <;> simp [first, start, residue, -EuclideanDomain.mod_eq_zero,
    Int.fdiv_eq_ediv_of_nonneg _ (show (0 : Int) ≤ 2 by omega),
    Int.fmod_eq_emod_of_nonneg _ (Int.le_of_lt pos)]
  · rw [show ((lo : Int) + hi) / 2 - lo = ((hi : Int) - lo) / 2 by omega,
      midpoint _ _ pos]
    have := Int.emod_nonneg ((hi : Int) - lo) (show 2 * (s : Int) ≠ 0 by omega)
    omega
  · rw [openOffset _ _ pos, show (hi : Int) - lo - 1 = hi - ((lo : Int)+1) by omega]
    have := Int.emod_nonneg ((hi : Int) - (lo+1 : Int)) (Int.ne_of_gt pos)
    omega
  · rw [openOffset _ _ pos,
      show ((lo : Int) + hi) / 2 - lo - 1 = ((hi : Int) - (lo+2 : Int)) / 2 by omega,
      midpoint _ _ pos]
    have := Int.emod_nonneg ((hi : Int) - (lo+2 : Int)) (show 2 * (s : Int) ≠ 0 by omega)
    omega

#qsym_check_axioms congrResidue
#qsym_check_axioms remainder
#qsym_check_axioms below
#qsym_check_axioms residueCut
#qsym_check_axioms firstAligned
end QSym.WalkRange
