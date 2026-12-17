import QSym.Binding
import Mathlib.Data.Nat.Choose.Basic

namespace QSym.Binding

/-- Both arguments of the binomial coefficient must be defined.
    Choosing more elements than available has value zero. -/
def chooseValue (n k : Option ℕ) : Option ℕ :=
  n.bind fun i => k.map (Nat.choose i)

/-- A kernel-reducible check taking only min(k,n-k) factorial steps. -/
def binomial (n k : ℕ) : ℕ :=
  if n < k then 0 else Nat.fast_choose n (min k (n-k))

theorem binomial_eq (n k : ℕ) : binomial n k = Nat.choose n k := by
  unfold binomial
  split
  · exact (Nat.choose_eq_zero_of_lt ‹_›).symm
  · rw [← Nat.choose_eq_fast_choose]
    rcases le_total k (n-k) with h|h
    · rw [min_eq_left h]
    · rw [min_eq_right h]
      exact Nat.choose_symm (by omega)

theorem choose_checked (n k r : ℕ) (h : binomial n k = r) :
    chooseValue (some n) (some k) = some r := by
  rw [← h, binomial_eq]
  rfl

theorem choose_one (n : Option ℕ) : chooseValue n (some 1) = n := by
  cases n <;> simp [chooseValue]

theorem choose_zero (n : Option ℕ) :
    chooseValue n (some 0) = n.bind (fun _ => some 1) := by
  cases n <;> simp [chooseValue]

theorem choose_self (n : Option ℕ) :
    chooseValue n n = n.bind (fun _ => some 1) := by
  cases n <;> simp [chooseValue]

end QSym.Binding
