import QSym.SummationAlgebra

/-! A test of a natural with an offset, as x+c < k, bounds the natural by the
distance of the two. -/
namespace QSym.SummationAlgebra

private theorem tail_left (k : Option ℕ) : tailCount none k = none := by
  cases k <;> simp [tailCount, Summation.intervalLength, Function1.apply, Function2.apply, Functions.castNZ, Functions.castZQ,
    Functions.castQR, Functions.floorN, Functions.mulZ, Functions.addZ]
private theorem tail_right (n : Option ℕ) : tailCount n none = none := by
  cases n <;> simp [tailCount, Summation.intervalLength, Function1.apply, Function2.apply, Functions.castNZ, Functions.castZQ,
    Functions.castQR, Functions.floorN, Functions.mulZ, Functions.addZ]
private theorem swapped (x c : Option ℕ) : Functions.addN.apply c x = Functions.addN.apply x c := by
  cases x <;> cases c <;> simp [Function2.apply, Functions.addN, Nat.add_comm]

theorem offset_lt (x c k : Option ℕ) :
    Functions.ltN.apply (Functions.addN.apply x c) k = Functions.ltN.apply x (tailCount k c) := by
  rcases x with _ | x <;> rcases c with _ | c <;> rcases k with _ | k <;>
    simp only [tail_left, tail_right, tailCount_some, Function2.apply, Functions.ltN, Functions.addN, Option.bind, if_pos trivial]
  exact congrArg some (decide_eq_decide.mpr (by omega))

theorem offset_le (x c k : Option ℕ) :
    Functions.leN.apply (Functions.addN.apply x c) k = Functions.ltN.apply x (tailCount (Functions.addN.apply k (some 1)) c) := by
  rcases x with _ | x <;> rcases c with _ | c <;> rcases k with _ | k <;>
    simp only [tail_left, tail_right, tailCount_some, Function2.apply, Functions.ltN, Functions.leN, Functions.addN, Option.bind, if_pos trivial]
  exact congrArg some (decide_eq_decide.mpr (by omega))

theorem offset_ge (x c k : Option ℕ) :
    Functions.leN.apply k (Functions.addN.apply x c) = Functions.leN.apply (tailCount k c) x := by
  rcases x with _ | x <;> rcases c with _ | c <;> rcases k with _ | k <;>
    simp only [tail_left, tail_right, tailCount_some, Function2.apply, Functions.leN, Functions.addN, Option.bind, if_pos trivial]
  exact congrArg some (decide_eq_decide.mpr (by omega))

theorem offset_gt (x c k : Option ℕ) :
    Functions.ltN.apply k (Functions.addN.apply x c) = Functions.leN.apply (tailCount (Functions.addN.apply k (some 1)) c) x := by
  rcases x with _ | x <;> rcases c with _ | c <;> rcases k with _ | k <;>
    simp only [tail_left, tail_right, tailCount_some, Function2.apply, Functions.ltN, Functions.leN, Functions.addN, Option.bind, if_pos trivial]
  exact congrArg some (decide_eq_decide.mpr (by omega))

theorem offset_lt_first (x c k : Option ℕ) :
    Functions.ltN.apply (Functions.addN.apply c x) k = Functions.ltN.apply x (tailCount k c) := by
  rw [swapped]; exact offset_lt x c k
theorem offset_le_first (x c k : Option ℕ) :
    Functions.leN.apply (Functions.addN.apply c x) k = Functions.ltN.apply x (tailCount (Functions.addN.apply k (some 1)) c) := by
  rw [swapped]; exact offset_le x c k
theorem offset_ge_first (x c k : Option ℕ) :
    Functions.leN.apply k (Functions.addN.apply c x) = Functions.leN.apply (tailCount k c) x := by
  rw [swapped]; exact offset_ge x c k
theorem offset_gt_first (x c k : Option ℕ) :
    Functions.ltN.apply k (Functions.addN.apply c x) = Functions.leN.apply (tailCount (Functions.addN.apply k (some 1)) c) x := by
  rw [swapped]; exact offset_gt x c k

end QSym.SummationAlgebra
