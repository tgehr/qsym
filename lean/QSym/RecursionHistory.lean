import QSym.RecursionLowerBase
import QSym.Binding

/-! A recursion whose rows are the same where its values are cut off at states of
no lesser measure, as the values at the arguments that are not below, reads
them only at states of a lesser one, and so is the unfolding of its value,
whatever operations its values are read through. -/

namespace QSym.Recursion

/-- The rank of a state by its measure. -/
private def rank {α : Type} (M : α → Option ℕ) (s : α) : ℕ := (M s).getD 0

theorem history_unfold {α β : Type} (M : α → Option ℕ) (R : (α → Option β) → α → Option β)
    (F : (α → Option β) → Option (α → Option β)) (hF : ∀ g, F g = some (R g))
    (cut : ∀ g s, R (fun t => Binding.guardValue (Functions.ltN.apply (M t) (M s)) (g t)) s = R g s) :
    fixedValue (some F) = (fixedValue (some F)).bind F := by
  have below : ∀ s g g', (∀ t, rank M t < rank M s → g t = g' t) → R g s = R g' s := by
    intro s g g' h
    rw [← cut g s, ← cut g' s]
    refine congrArg (fun g => R g s) (funext fun t => ?_)
    cases ht : M t with
    | none => rfl
    | some i =>
      cases hs : M s with
      | none => rfl
      | some j =>
        by_cases hij : i < j
        · rw [h t (by simpa [rank, ht, hs] using hij)]
        · have e : Functions.ltN.apply (some i) (some j) = some false := by simp [Function2.apply, Functions.ltN, hij]
          rw [e]; rfl
  have stable : ∀ n s, rank M s < n → ∀ j, rank M s < j → iterate F j s = iterate F (rank M s + 1) s := by
    intro n
    induction n with
    | zero => intro s hs; exact absurd hs (Nat.not_lt_zero _)
    | succ n ih =>
      intro s hs j hj
      obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      show (F (iterate F j)).bind (fun k => k s) = (F (iterate F (rank M s))).bind (fun k => k s)
      rw [hF, hF]
      show R (iterate F j) s = R (iterate F (rank M s)) s
      apply below
      intro t ht
      rw [ih t (by omega) j (by omega), ih t (by omega) (rank M s) ht]
  let h : α → Option β := fun s => iterate F (rank M s + 1) s
  have hh : ∀ s, h s = R h s := by
    intro s
    show (F (iterate F (rank M s))).bind (fun k => k s) = R h s
    rw [hF]
    show R (iterate F (rank M s)) s = R h s
    apply below
    intro t ht
    exact stable _ t (Nat.lt_succ_self _) (rank M s) ht
  have e : fixedValue (some F) = some h := by
    refine congrArg some (funext fun s => ?_)
    cases hs : h s with
    | some v => exact settle_eq_some (rank M s + 1) (fun k hk => (stable _ s (Nat.lt_succ_self _) k (by omega)).trans hs)
    | none =>
      apply settle_eq_none
      rintro ⟨v, N, hN⟩
      have hv := hN (max N (rank M s + 1)) (le_max_left _ _)
      rw [stable _ s (Nat.lt_succ_self _) _ (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))] at hv
      exact Option.noConfusion (hs.symm.trans hv)
  rw [e]
  exact (congrArg some (funext hh)).trans (hF h).symm

end QSym.Recursion
