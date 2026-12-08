import QSym.DistributionRankedInspection
/-! A nested loop may inspect every visit of an earlier outer iteration,
or an earlier inner visit in the current outer iteration. Two nested
natural-number stages suffice even when no single natural rank bounds
the complete prefix of earlier visits. The inspected value may be partial. -/
namespace QSym.Distribution.Atomic.NestedQuery
noncomputable section
variable {β : Type}
abbrev Earlier (x y : ℕ × ℕ) := x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 < y.2

private def withRow (outer : ℕ → Option (ℕ → Option β)) (i : ℕ) (row : ℕ → Option β)
    (p : ℕ × ℕ) : Option β := if p.1 = i then row p.2 else (outer p.1).bind (· p.2)

private def inner (step : ((ℕ × ℕ) → Option β) → (ℕ × ℕ) → Option β)
    (outer : ℕ → Option (ℕ → Option β)) (i : ℕ) (r : ℕ → Option β) (j : ℕ) :=
  step (withRow outer i r) (i,j)

variable {step : ((ℕ × ℕ) → Option β) → (ℕ × ℕ) → Option β}
variable (h : ∀ p f g, (∀ q, Earlier q p → f q = g q) → step f p = step g p)

include h in
private theorem inner_reads (outer : ℕ → Option (ℕ → Option β)) (i : ℕ) :
    ReadsLower id (inner step outer i) := by
  intro j a b hab
  apply h
  rintro ⟨v,k⟩ (lt | ⟨eq,lt⟩)
  · simp [withRow, Nat.ne_of_lt lt]
  · simp [withRow, eq, hab k lt]

private def outerBody (step : ((ℕ × ℕ) → Option β) → (ℕ × ℕ) → Option β)
    (previous : ℕ → Option (ℕ → Option β)) (i : ℕ) : Option (ℕ → Option β) :=
  some (rankedValue id (inner step previous i))

include h in
private theorem outer_reads : ReadsLower id (outerBody step) := by
  intro i f g agree
  unfold outerBody
  apply congrArg some
  apply congrArg (rankedValue id)
  funext row j
  apply h
  rintro ⟨v,k⟩ (lt | ⟨eq,_⟩)
  · simp [withRow, Nat.ne_of_lt lt, agree v lt]
  · change v = i at eq
    simp [withRow, eq]

def nested (step : ((ℕ × ℕ) → Option β) → (ℕ × ℕ) → Option β) (p : ℕ × ℕ) : Option β :=
  (rankedValue id (outerBody step) p.1).bind (· p.2)

include h in
private theorem nested_row (i j : ℕ) :
    nested step (i,j) = rankedValue id (inner step (rankedValue id (outerBody step)) i) j := by
  unfold nested
  rw [← rankedValue_unfold (outer_reads h) i]
  rfl

include h in
theorem nested_unfold (p : ℕ × ℕ) : nested step p = step (nested step) p := by
  obtain ⟨i,j⟩ := p
  rw [nested_row h, ← rankedValue_unfold (inner_reads h _ i) j]
  apply h
  rintro ⟨v,k⟩ (lt | ⟨eq,_⟩)
  · simp [withRow, Nat.ne_of_lt lt, nested]
  · change v = i at eq
    subst v
    simpa [withRow] using (nested_row h i k).symm

include h in
theorem nested_unique {f : (ℕ × ℕ) → Option β} (hf : step f = f) : f = nested step := by
  have rows (i : ℕ) : ∀ j, f (i,j) = nested step (i,j) := by
    induction i using Nat.strong_induction_on with
    | h i outerIH =>
      intro j
      induction j using Nat.strong_induction_on with
      | h j innerIH =>
        rw [← congrFun hf (i,j), nested_unfold h]
        apply h
        rintro ⟨v,k⟩ (lt | ⟨eq,lt⟩)
        · exact outerIH v lt k
        · change v = i at eq
          subst v
          exact innerIH k lt
  funext p
  exact rows p.1 p.2

end
end QSym.Distribution.Atomic.NestedQuery
