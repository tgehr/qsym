import QSym.DistributionAbsorption

namespace QSym.Distribution.Atomic

namespace AbsorptionRow

def output : AbsorptionRow n α → Option α
  | .stop a => some a
  | .fork .. | .reject | .advance .. => none

/-- Both children are visited, including a child whose coefficient is zero. -/
def edge : AbsorptionRow n α → Fin n → Prop
  | .stop _, _ | .reject, _ => False
  | .advance _ l, j => j = l
  | .fork _ _ l r, j => j = l ∨ j = r

instance (r : AbsorptionRow n α) (j : Fin n) : Decidable (r.edge j) := by
  cases r <;> unfold edge <;> infer_instance

end AbsorptionRow

/-- Rows are numbered in discovery order. Every row after the start has an
incoming edge from a previously numbered row. -/
def absorptionCovers (rows : Fin n → AbsorptionRow n α) (start : Fin n) : Bool :=
  decide (∀ j, j = start ∨ ∃ i < j, (rows i).edge j)

private theorem visit_predecessor (rows : Fin n → AbsorptionRow n α) {i j : Fin n}
    (edge : (rows i).edge j) {d : ℕ} {a : α} (h : a ∈ (rowModel rows d j).2) :
    a ∈ (rowModel rows (d+1) i).2 := by
  cases hr : rows i with
  | stop | reject => simp [hr, AbsorptionRow.edge] at edge
  | advance q l =>
    obtain rfl : j = l := by simpa [hr, AbsorptionRow.edge] using edge
    simpa [rowModel, hr, AbsorptionRow.model] using h
  | fork p q l r =>
    change a ∈ ((rows i).model (rowModel rows d)).2
    rw [hr]
    rcases (show j = l ∨ j = r by simpa [hr, AbsorptionRow.edge] using edge) with rfl | rfl
    · exact Or.inl h
    · exact Or.inr h

/-- The visited portion of the limit consists exactly of the terminal atoms
in the discovered graph. This statement is independent of the edge weights. -/
theorem absorption_visits (rows : Fin n → AbsorptionRow n α) (start : Fin n)
    (cover : absorptionCovers rows start = true) :
    (⨆ d, rowModel rows d start).2 = {a | ∃ j, (rows j).output = some a} := by
  have reachable : ∀ j, j = start ∨ ∃ i < j, (rows i).edge j := of_decide_eq_true cover
  rw [Prod.snd_iSup, Set.iSup_eq_iUnion]
  ext a
  simp only [Set.mem_iUnion, Set.mem_setOf_eq]
  constructor
  · rintro ⟨d, h⟩
    have terminal (d : ℕ) (i : Fin n) (visit : a ∈ (rowModel rows d i).2) :
        ∃ j, (rows j).output = some a := by
      induction d generalizing i with
      | zero => exact False.elim visit
      | succ d ih =>
        cases hr : rows i with
        | advance q j => exact ih j (by simpa [rowModel, hr, AbsorptionRow.model] using visit)
        | reject => simp [rowModel, hr, AbsorptionRow.model] at visit
        | stop x =>
          have eq : a = x := by simpa [rowModel, hr, AbsorptionRow.model] using visit
          exact ⟨i, by simp [hr, AbsorptionRow.output, eq]⟩
        | fork p q l r =>
          have child : a ∈ (rowModel rows d l).2 ∨ a ∈ (rowModel rows d r).2 := by
            simpa [rowModel, hr, AbsorptionRow.model] using visit
          exact child.elim (ih l) (ih r)
    exact terminal d start h
  · rintro ⟨j, terminal⟩
    have liftVisit (j : Fin n) : ∀ d, a ∈ (rowModel rows d j).2 →
        ∃ t, a ∈ (rowModel rows t start).2 := by
      apply (measure (fun k : Fin n => k.val)).wf.induction j
      intro j ih d visit
      rcases reachable j with rfl | ⟨i, lt, edge⟩
      · exact ⟨d, visit⟩
      · exact ih i lt (d+1) (visit_predecessor rows edge visit)
    apply liftVisit j 1
    cases hr : rows j with
    | stop x =>
      have eq : x = a := by simpa [hr, AbsorptionRow.output] using terminal
      simp [rowModel, hr, AbsorptionRow.model, eq]
    | fork | reject | advance => simp [hr, AbsorptionRow.output] at terminal

end QSym.Distribution.Atomic
