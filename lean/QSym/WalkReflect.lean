import QSym.WalkAligned

/-! Reversing the visits of a signed range preserves the aligned indices. -/
namespace QSym.WalkRange

def downAt (lo hi s : Nat) (l r : Bool) (t : Nat) : Nat :=
  (start lo hi (-(s : Int)) l r - (s : Int) * t).toNat

private def anchor (lo hi : Int) (l r : Bool) : Int :=
  if l == r then (lo + hi).fdiv 2 else if l then hi else lo

private theorem anchorSwap (lo hi : Int) (l r : Bool) :
    anchor lo hi l r = anchor hi lo r l := by
  cases l <;> cases r <;> simp [anchor, Int.add_comm lo hi]

-- The first descending visit is congruent to the same anchor even if
-- the starting endpoint is open and the first step is a full stride.
private theorem startMod (lo hi s x : Int) (hs : 0 < s) (l r : Bool) :
    (start lo hi (-s) l r - x) % s = (anchor lo hi l r - x) % s := by
  let d := lo - anchor lo hi l r
  change (lo + (if l && (anchor lo hi l r - lo).fmod (-s) == 0 then -s
                else (anchor lo hi l r - lo).fmod (-s)) - x) % s = _
  rw [show anchor lo hi l r - lo = -d by unfold d; omega, Int.neg_fmod_neg,
      Int.fmod_eq_emod_of_nonneg _ (Int.le_of_lt hs)]
  have h : (lo - x - d % s) % s = (anchor lo hi l r - x) % s := by
    rw [Int.sub_emod_emod, show lo - x - d = anchor lo hi l r - x by unfold d; omega]
  split
  · rename_i he
    have hz : d % s = 0 := by simpa using (Bool.and_eq_true _ _).mp he |>.2
    rw [show lo + -s - x = lo - x - s by omega, Int.emod_sub_cancel]
    simpa [hz] using h
  · rw [show lo + -(d % s) - x = lo - x - d % s by omega]
    exact h

private theorem firstFrom (lo hi s : Int) (hs : 0 < s) (l r : Bool) :
    start hi lo s r l =
      let x := if r then hi+1 else hi
      x + (start lo hi (-s) l r - x) % s := by
  dsimp only
  rw [startMod _ _ _ _ hs, anchorSwap]
  change hi + (if r && (anchor hi lo r l - hi).fmod s == 0 then s
               else (anchor hi lo r l - hi).fmod s) = _
  rw [Int.fmod_eq_emod_of_nonneg _ (Int.le_of_lt hs)]
  cases r
  · rfl
  · simp only [Bool.true_and, beq_iff_eq, if_true, openOffset _ s hs]
    rw [show anchor hi lo true l - hi - 1 = anchor hi lo true l - (hi+1) by omega]
    omega

private theorem position (b x : Int) (hx : 0 ≤ x) (s n t : Nat) (hs : 0 < s)
    (hn : n = ((b - x + 1).toNat + s - 1) / s) (ht : t < n) :
    b - (s : Int) * t = (((x + (b - x) % s).toNat + (n - 1 - t) * s : Nat) : Int) := by
  have h : x ≤ b := by
    by_contra h
    have e : n = 0 := hn.trans (Nat.div_eq_of_lt (by omega))
    omega
  have len : n - 1 = (b-x).toNat / s := by
    rw [hn, show (b - x + 1).toNat + s - 1 = (b-x).toNat + s by omega,
        Nat.add_div_right _ hs]
    exact Nat.add_sub_cancel _ _
  have hs' : (s : Int) ≠ 0 := by omega
  have rem := Int.emod_nonneg (b-x) hs'
  have last := Int.emod_add_ediv (b-x) s
  rw [Int.natCast_add, Int.toNat_of_nonneg (by omega), Int.natCast_mul,
      Int.natCast_sub (by omega : t ≤ n-1), len, Int.natCast_ediv,
      Int.toNat_of_nonneg (by omega), Int.mul_comm (_ - _) (s : Int), Int.mul_sub]
  omega

private theorem signedPosition (lo hi s : Nat) (hs : 0 < s) (l r : Bool) (t : Nat)
    (ht : t < backward lo hi s l r) :
    start lo hi (-(s : Int)) l r - (s : Int) * t =
      ((first hi lo s r l + (backward lo hi s l r - 1 - t) * s : Nat) : Int) := by
  have hp : 0 < (s : Int) := by omega
  unfold first
  rw [firstFrom _ _ _ hp]
  apply position _ _ _ s _ t hs _ ht
  · cases r <;> simp
    omega
  · unfold backward size
    dsimp only
    rw [if_neg (show ¬0 < -(s : Int) by omega), Int.natAbs_neg, Int.natAbs_ofNat]
    congr 3
    cases r <;> simp
    omega

theorem reflect (lo hi s : Nat) (hs : 0 < s) (l r : Bool) (t : Nat)
    (ht : t < backward lo hi s l r) :
    downAt lo hi s l r t =
      first hi lo s r l + (backward lo hi s l r - 1 - t) * s := by
  unfold downAt
  rw [signedPosition lo hi s hs l r t ht, Int.toNat_natCast]

/-- Every visited index agrees with the signed iterator before conversion. -/
theorem downAt_cast (lo hi s : Nat) (hs : 0 < s) (l r : Bool) (t : Nat)
    (ht : t < backward lo hi s l r) :
    start lo hi (-(s : Int)) l r + -(s : Int) * t = (downAt lo hi s l r t : Int) := by
  rw [neg_mul, ← sub_eq_add_neg, signedPosition lo hi s hs l r t ht,
    reflect lo hi s hs l r t ht]

theorem upAt_cast (lo hi s : Nat) (hs : 0 < s) (l r : Bool) (t : Nat) :
    start lo hi s l r + (s : Int) * t = ((first lo hi s l r + s*t : Nat) : Int) := by
  have pos : (0 : Int) < s := by omega
  have off (z : Int) : 0 ≤ (if l && z.fmod s == 0 then (s : Int) else z.fmod s) := by
    rw [Int.fmod_eq_emod_of_nonneg _ (Int.le_of_lt pos)]
    split
    · exact pos.le
    · exact Int.emod_nonneg _ (ne_of_gt pos)
  have h : 0 ≤ start lo hi s l r := add_nonneg (Int.ofNat_zero_le lo) (off _)
  unfold first
  rw [Int.natCast_add, Int.natCast_mul, Int.toNat_of_nonneg h]

#qsym_check_axioms reflect
#qsym_check_axioms downAt_cast
#qsym_check_axioms upAt_cast

end QSym.WalkRange
