import QSym.SummationElementary

/-! A finite sum of terms that are there below a number is there where its bound
is at most that. -/
noncomputable section
namespace QSym.SummationElementary
open Summation Binding

variable {A : Type} [AddCommMonoid A] [TopologicalSpace A] [T2Space A]

omit [TopologicalSpace A] [T2Space A] in
theorem range_missing (f : ℕ → Option A) {n k : ℕ} (h : k < n) (hk : f k = none) : rangeValue (some f) (some n) = none := by
  have : ¬ ∀ i ∈ Finset.range n, (f i).isSome := fun H => by simpa [hk] using H k (Finset.mem_range.2 h)
  exact if_neg this

theorem range_guard_below (f : ℕ → Option A) (n : Option ℕ) {c : Option ℕ} (hc : ∃ k, c = some k) :
    rangeValue (some (fun i => guardValue (Functions.ltN.apply (some i) c) (f i))) n = guardValue (Functions.leN.apply n c) (rangeValue (some f) n) := by
  obtain ⟨k, rfl⟩ := hc
  cases n with
  | none => rfl
  | some n =>
    by_cases h : n ≤ k
    · rw [show Functions.leN.apply (some n) (some k) = some true by simp [Function2.apply, Functions.leN, h], guard_of_true _ rfl]
      simp only [rangeValue, Option.bind_some]
      refine finite_congr _ fun i hi => guard_of_true _ ?_
      have : i < k := lt_of_lt_of_le (Finset.mem_range.1 hi) h
      simp [Function2.apply, Functions.ltN, this]
    · rw [range_missing _ (lt_of_not_ge h) (by simp [guardValue, Function2.apply, Functions.ltN])]
      simp [guardValue, Function2.apply, Functions.leN, h]

theorem range_guard_upto (f : ℕ → Option A) (n : Option ℕ) {c : Option ℕ} (hc : ∃ k, c = some k) :
    rangeValue (some (fun i => guardValue (Functions.leN.apply (some i) c) (f i))) n =
      guardValue (Functions.leN.apply n (Functions.addN.apply c (some 1))) (rangeValue (some f) n) := by
  obtain ⟨k, rfl⟩ := hc
  have e : Functions.addN.apply (some k) (some 1) = some (k+1) := by simp [Function2.apply, Functions.addN]
  rw [e, ← range_guard_below f n ⟨k+1, rfl⟩]
  refine congrArg (rangeValue · n) (congrArg some (funext fun i => congrArg (guardValue · (f i)) ?_))
  simp [Function2.apply, Functions.leN, Functions.ltN, Nat.lt_succ_iff]

end QSym.SummationElementary
