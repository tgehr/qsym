import QSym.Binding

namespace QSym.Distribution.BinaryWalk

/-- Number of set bits. Leading zeroes contribute no weight to this count. -/
def ones (k : ℕ) : ℕ := if k = 0 then 0 else ones (k/2) + k%2
termination_by k
decreasing_by omega

end QSym.Distribution.BinaryWalk

namespace QSym.Binding
open QSym.Distribution.BinaryWalk

def popcountValue (n : Option ℕ) : Option ℕ := n.map ones

/-- Evaluate one binary digit per step, rejecting a truncated numeral.
The recursion on the digit count makes concrete checks kernel-reducible. -/
def popcountDigits : ℕ → ℕ → Option ℕ
  | 0, n => if n = 0 then some 0 else none
  | k+1, n => (popcountDigits k (n/2)).map (· + n%2)

theorem popcount_checked (n r digits : ℕ) (h : popcountDigits digits n = some r) :
    popcountValue (some n) = some r := by
  change some (ones n) = some r
  induction digits generalizing n r with
  | zero =>
    rw [popcountDigits] at h
    split at h
    · rw [ones, if_pos ‹_›]
      exact h
    · contradiction
  | succ k ih =>
    rw [popcountDigits] at h
    cases e : popcountDigits k (n/2) with
    | none => simp [e] at h
    | some v =>
      rw [e] at h
      have eq := Option.some.inj (ih _ _ e)
      have step : ones n = ones (n/2) + n%2 := by
        by_cases hn : n = 0
        · simp [hn]
        · rw [ones, if_neg hn]
      rw [step, eq]
      exact h

end QSym.Binding
