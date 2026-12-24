import QSym.Functions

/-! Differences of naturals less two amounts, one after the other or their sum:
each is there where the sum of both is at most the natural. -/
namespace QSym.ArgumentOrder
open Functions

theorem sub_some (a b : ℕ) : subN.apply (some a) (some b) = if b ≤ a then some (a - b) else none := by
  simp only [subN, Function2.apply, Option.some_bind]

theorem sub_none (a : Option ℕ) : subN.apply a none = none := by cases a <;> rfl

theorem sub_sum (a b c : Option ℕ) : subN.apply a (addN.apply b c) = subN.apply (subN.apply a b) c := by
  rcases a with _ | a
  · rfl
  rcases b with _ | b
  · rfl
  rcases c with _ | c
  · exact (sub_none _).trans (sub_none _).symm
  have e : addN.apply (some b) (some c) = some (b + c) := by simp only [addN, Function2.apply, Option.some_bind, if_true]
  rw [e, sub_some, sub_some]
  by_cases hb : b ≤ a
  · rw [if_pos hb, sub_some]
    by_cases h : b + c ≤ a
    · rw [if_pos h, if_pos (by omega)]; congr 1; omega
    · rw [if_neg h, if_neg (by omega)]
  · rw [if_neg hb, if_neg (by omega)]; rfl

theorem sub_swap (a b c : Option ℕ) : subN.apply (subN.apply a b) c = subN.apply (subN.apply a c) b := by
  rw [← sub_sum, ← sub_sum]
  rcases b with _ | b
  · rcases c with _ | c <;> rfl
  rcases c with _ | c
  · rfl
  have e (b c : ℕ) : addN.apply (some b) (some c) = some (b + c) := by simp only [addN, Function2.apply, Option.some_bind, if_true]
  rw [e, e, Nat.add_comm]

theorem sub_sum_swap (a b c : Option ℕ) : subN.apply a (addN.apply b c) = subN.apply (subN.apply a c) b := by
  rw [sub_sum, sub_swap]

end QSym.ArgumentOrder
