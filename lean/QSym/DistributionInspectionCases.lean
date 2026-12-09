import QSym.DistributionRecursiveInspection

/-! Exact fixed-point classification when all recursive reads feed one
two-valued observation. The two arms may be arbitrary kernels and can have
different total masses. -/
namespace QSym.Distribution.RecursiveInspection.Cases

def step (p : α → Bool) (no yes : α) (x : α) : α := if p x then yes else no

theorem fixed_iff (p : α → Bool) (no yes x : α) :
    step p no yes x = x ↔ x = no ∧ p no = false ∨ x = yes ∧ p yes = true := by
  cases h : p x <;> simp only [step, h, Bool.false_eq_true, if_false, if_true]
  · constructor
    · rintro rfl
      exact Or.inl ⟨rfl,h⟩
    · rintro (⟨rfl,_⟩ | ⟨rfl,h'⟩)
      · rfl
      · simp_all
  · constructor
    · rintro rfl
      exact Or.inr ⟨rfl,h⟩
    · rintro (⟨rfl,h'⟩ | ⟨rfl,_⟩)
      · simp_all
      · rfl

theorem impossible {p : α → Bool} {no yes : α} (hn : p no = true) (hy : p yes = false) :
    ¬ ∃ x, step p no yes x = x := by
  rintro ⟨x,h⟩
  simp [fixed_iff,hn,hy] at h

/-- When the arms agree on the observed bit, the answer is unique and two
unfoldings from any seed compute it, without a monotonicity assumption. -/
theorem unique_after_two {p : α → Bool} {no yes : α} (agree : p no = p yes) (seed x : α) :
    step p no yes x = x ↔ x = step p no yes (step p no yes seed) := by
  rw [fixed_iff]
  cases h : p no <;> have hy := agree.symm.trans h <;>
    cases hs : p seed <;> simp [fixed_iff,step,hs,h,hy]

theorem both {p : α → Bool} {no yes : α} (hn : p no = false) (hy : p yes = true) (x : α) :
    step p no yes x = x ↔ x = no ∨ x = yes := by simp [fixed_iff,hn,hy]

/-- When both arms solve the equation, comparison of the two whole outcomes
determines whether a least solution exists. -/
theorem least_iff [PartialOrder α] {p : α → Bool} {no yes : α}
    (hn : p no = false) (hy : p yes = true) (x : α) :
    IsLeast {y | step p no yes y = y} x ↔ x = no ∧ no ≤ yes ∨ x = yes ∧ yes ≤ no := by
  have yn := (both hn hy no).2 (Or.inl rfl)
  have yy := (both hn hy yes).2 (Or.inr rfl)
  constructor
  · rintro ⟨hx,le⟩
    rcases (both hn hy x).1 hx with rfl | rfl
    · exact Or.inl ⟨rfl,le yy⟩
    · exact Or.inr ⟨rfl,le yn⟩
  · rintro (⟨rfl,h⟩ | ⟨rfl,h⟩)
    · exact ⟨yn, fun y he => ((both hn hy y).1 he).elim (fun eq => eq.ge) (fun eq => eq ▸ h)⟩
    · exact ⟨yy, fun y he => ((both hn hy y).1 he).elim (fun eq => eq ▸ h) (fun eq => eq.ge)⟩

end QSym.Distribution.RecursiveInspection.Cases
