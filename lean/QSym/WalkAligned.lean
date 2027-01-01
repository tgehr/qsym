import QSym.WalkRange

/-! Counts from aligned ranges, for both signs of the stride. -/
namespace QSym.WalkRange

/-- Signed PSI range cardinality for a downward walk, with the step supplied
as a positive magnitude. -/
def backward (lo hi s : Nat) (l r : Bool) : Nat :=
  size lo hi (-(s : Int)) l r

/-- Moving the included start by one handles the open endpoint uniformly. -/
theorem openOffset (d s : Int) (hs : 0 < s) :
    (if d % s = 0 then s else d % s) = 1 + (d - 1) % s := by
  have pos := Int.emod_nonneg d (by omega : s ≠ 0)
  have lt := Int.emod_lt_of_pos d hs
  rw [← Int.emod_sub_emod d s 1]
  split
  · rw [← Int.add_emod_self (a := d % s - 1) (b := s),
        Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  · rw [Int.emod_eq_of_lt (a := d % s - 1) (by omega) (by omega)]
    omega

private def visits (u : Int) (s : Nat) : Nat :=
  (u.toNat + s - 1) / s

-- Split a nonempty interval at a member of the progression. Its size is
-- the number of complete strides to either side, plus the anchor itself.
private theorem splitAt (u a : Int) (s : Nat) (hs : 0 < s)
    (ha : 0 ≤ a) (hu : a < u) :
    visits (u - a % s) s = a.toNat / s + (u-1-a).toNat / s + 1 := by
  have he : 0 < (s : Int) := by omega
  have h := Int.emod_add_ediv a (s : Int)
  have hm := Int.mul_nonneg (Int.le_of_lt he)
    (Int.ediv_nonneg ha (Int.le_of_lt he))
  unfold visits
  apply Int.natCast_inj.mp
  rw [Int.natCast_ediv, Int.natCast_sub (by omega), Int.natCast_add,
      Int.toNat_of_nonneg (by omega), Int.natCast_one, Int.natCast_add,
      Int.natCast_add, Int.natCast_ediv, Int.natCast_ediv,
      Int.toNat_of_nonneg ha, Int.toNat_of_nonneg (by omega), Int.natCast_one]
  rw [show u - a % s + s - 1 = (u-1-a + s * (a / s)) + s * 1 by
        rw [Int.mul_one]
        omega]
  rw [Int.add_mul_ediv_left _ _ (by omega), Int.add_mul_ediv_left _ _ (by omega)]
  omega

private theorem emptyAt (u a : Int) (s : Nat) (hs : 0 < s) (hu : u ≤ 0) :
    visits (u - a % s) s = 0 := by
  have hm := Int.emod_nonneg a (by omega : (s : Int) ≠ 0)
  unfold visits
  exact Nat.div_eq_of_lt (by omega)

/-- With equal endpoint conventions the anchor is one of the two central
points. Swapping those central points exchanges the two sides of the sum. -/
private theorem centered (u a : Int) (s : Nat) (hs : 0 < s)
    (ha : a = (u - 1) / 2 ∨ a = u / 2) :
    visits (u - a % s) s =
      (u.toNat + (2*s - 1)) / (2*s) + u.toNat / (2*s) := by
  by_cases hu : u ≤ 0
  · rw [emptyAt u a s hs hu, Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
  rw [splitAt u a s hs (by omega) (by omega),
      show u.toNat + (2*s - 1) = (u.toNat - 1) + 2*s by omega,
      Nat.add_div_right _ (by omega), ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  rcases ha with h | h
  · rw [show a.toNat = (u.toNat - 1) / 2 by omega,
        show (u-1-a).toNat = u.toNat / 2 by omega]
    omega
  · rw [show a.toNat = u.toNat / 2 by omega,
        show (u-1-a).toNat = (u.toNat - 1) / 2 by omega]
    omega

private theorem fromEnd (u : Int) (s : Nat) (hs : 0 < s) :
    visits (u - (u-1) % s) s = (u.toNat + (s-1)) / s := by
  by_cases hu : u ≤ 0
  · rw [emptyAt _ _ s hs hu, Nat.div_eq_of_lt (by omega)]
  rw [splitAt u (u-1) s hs (by omega) (by omega),
      show u.toNat + (s - 1) = (u.toNat - 1) + s by omega,
      Nat.add_div_right _ hs,
      show (u-1).toNat = u.toNat - 1 by omega,
      show (u-1-(u-1)).toNat = 0 by omega, Nat.zero_div, Nat.add_zero]

private theorem midWidth (x a : Int) (s : Nat) (hs : 0 < s) {w : Int} {u : Nat}
    (hw : w = x - a % s) (hu : x.toNat = u) (ha : a = (x - 1) / 2 ∨ a = x / 2) :
    (w.toNat + s - 1) / s = (u + (2*s - 1)) / (2*s) + u / (2*s) := by
  rw [hw, ← hu]
  exact centered x a s hs ha

private theorem endWidth (x : Int) (s : Nat) (hs : 0 < s) {w : Int} {u : Nat}
    (hw : w = x - (x - 1) % s) (hu : x.toNat = u) :
    (w.toNat + s - 1) / s = (u + (s - 1)) / s := by
  rw [hw, ← hu]
  exact fromEnd x s hs

/-- Cardinality depends only on the clipped width and on whether the two
ends select midpoint alignment. -/
theorem countAligned (lo hi s : Nat) (hs : 0 < s) (l r : Bool) :
    count lo hi s l r =
      let u := (if r then hi else hi+1) - (if l then lo+1 else lo)
      if l == r then (u + (2*s - 1)) / (2*s) + u / (2*s) else (u + (s - 1)) / s := by
  have he : 0 < (s : Int) := by omega
  cases l <;> cases r <;> simp [count, size, start, Int.fdiv_eq_ediv_of_nonneg _ (by decide : 0 ≤ (2:Int)),
      Int.fmod_eq_emod_of_nonneg _ (Int.le_of_lt he), hs] <;>
    try simp only [Int.dvd_iff_emod_eq_zero, openOffset _ _ he]
  · apply midWidth ((hi : Int) + 1 - lo) (((lo : Int)+hi) / 2 - lo) s hs <;> omega
  · congr 1
    omega
  · apply endWidth ((hi : Int) - lo) s hs <;> omega
  · apply midWidth ((hi : Int) - lo - 1) (((lo : Int)+hi) / 2 - lo - 1) s hs <;> omega

private theorem backwardsMod (b a s : Int) (hs : 0 < s) :
    (b-a).fmod (-s) = -((a-b) % s) := by
  rw [show b-a = -(a-b) by omega, Int.neg_fmod_neg,
      Int.fmod_eq_emod_of_nonneg _ (Int.le_of_lt hs)]

private theorem backwardsOpen (d s : Int) (hs : 0 < s) :
    (if d % s = 0 then -s else -(d % s)) = -(1 + (d-1) % s) := by
  rw [← openOffset d s hs]
  split <;> rfl

theorem backwardAligned (lo hi s : Nat) (hs : 0 < s) (l r : Bool) :
    backward lo hi s l r =
      let u := (if r then lo else lo+1) - (if l then hi+1 else hi)
      if l == r then (u + (2*s - 1)) / (2*s) + u / (2*s) else (u + (s - 1)) / s := by
  have he : 0 < (s : Int) := by omega
  cases l <;> cases r <;> simp [backward, size, start, Int.fdiv_eq_ediv_of_nonneg _ (by decide : 0 ≤ (2:Int)),
      show ¬(s : Int) < 0 by omega, backwardsMod _ _ _ he] <;>
    try simp only [Int.dvd_iff_emod_eq_zero, backwardsOpen _ _ he]
  · apply midWidth ((lo : Int) + 1 - hi) ((lo : Int) - ((lo : Int)+hi) / 2) s hs <;> omega
  · congr 1
    omega
  · apply endWidth ((lo : Int) - hi) s hs <;> omega
  · rw [show ∀ a : Int, a.toNat - hi = (a-hi).toNat from fun _ => by omega]
    apply midWidth ((lo : Int) - hi - 1) ((lo : Int) - ((lo : Int)+hi) / 2 - 1) s hs <;> omega

#qsym_check_axioms openOffset
#qsym_check_axioms countAligned
#qsym_check_axioms backwardAligned

theorem backwardUnit (lo hi : Nat) (l r : Bool) :
    backward lo hi 1 l r = (if r then lo else lo+1) - (if l then hi+1 else hi) := by
  rw [backwardAligned lo hi 1 Nat.zero_lt_one]
  cases l <;> cases r <;> simp <;> omega

#qsym_check_axioms backwardUnit

end QSym.WalkRange
