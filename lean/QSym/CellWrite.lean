import QSym.NatFill

/-! A forward write replaces exactly one entry. The prefix holds the
samples in source order and the suffix retains the whole partial
initializer. No probability law or score is involved in a write. -/
noncomputable section
namespace QSym.Distribution.IndependentProduct

variable {α : Type}

def cellRow (xs : List α) : PointRow α :=
  (xs.length, Fin.cases (motive := fun _ : Fin 1 => ℕ → Option α)
    (fun i => xs[i]?) Fin.elim0)

variable (n : ℕ) (seed : ℕ → Option α)

def cellLookup (xs : List α) (i : ℕ) : Option α :=
  if i < n then xs[i]?.orElse (fun _ => seed i) else none

def cellState (xs : List α) : PointState α :=
  (xs.length, Fin.cases (motive := fun _ : Fin 1 => PointRow α)
    (n, Fin.cases (motive := fun _ : Fin 1 => ℕ → Option α)
      (cellLookup n seed xs) Fin.elim0) Fin.elim0)

theorem cell_start :
    (fun i => Binding.guardValue (Functions.ltN.apply (some i) (some n)) (seed i)) =
      cellLookup n seed [] := by
  funext i
  by_cases h : i < n <;>
    simp [Binding.guardValue, Functions.ltN, Function2.apply, cellLookup, h]

theorem cell_start_le (m : ℕ) :
    (fun i => Binding.guardValue (Functions.leN.apply (some i) (some m)) (seed i)) =
      cellLookup (m+1) seed [] := by
  funext i
  by_cases h : i ≤ m <;>
    simp [Binding.guardValue, Functions.leN, Function2.apply, cellLookup, Nat.lt_succ_iff, h]

variable (xs : List α)

theorem cell_lookup_done (h : xs.length = n) :
    cellLookup n seed xs = fun i => xs[i]? := by
  subst n
  funext i
  by_cases hi : i < xs.length
  · simp [cellLookup, hi, List.getElem?_eq_getElem hi]
  · simp [cellLookup, hi, List.getElem?_eq_none (Nat.le_of_not_gt hi)]

theorem cell_done (h : xs.length = n) :
    cellState n seed xs = ((n : ℤ), ![cellRow xs]) := by
  rw [cellState, cell_lookup_done _ _ _ h, ← h]
  rfl

/-- A conditional, Boolean masks and arithmetic masks all satisfy these
two tests. The old entry need not be defined, even at the hit position. -/
theorem cell_update (h : xs.length < n) (x : α) {step : ℕ → Option α}
    (hit : step xs.length = some x)
    (keep : ∀ i, i < n → i ≠ xs.length → step i = cellLookup n seed xs i) :
    (fun i => if i < n then step i else none) = cellLookup n seed (xs ++ [x]) := by
  funext i
  rcases lt_trichotomy i xs.length with hi|hi|hi
  · have hin := lt_trans hi h
    simp [keep i hin (ne_of_lt hi), cellLookup, hin, List.getElem?_append_left hi]
  · subst i
    simp [hit, cellLookup, h]
  · by_cases hin : i < n
    · simp [keep i hin (ne_of_gt hi), cellLookup, hin, List.getElem?_eq_none hi.le,
        List.getElem?_eq_none (show (xs ++ [x]).length ≤ i by simp; omega)]
    · simp [cellLookup, hin]

theorem cell_or_false (x : Option Bool) : Value.or x (some false) = x := by
  rcases x with _|(_|_) <;> rfl

#qsym_check_axioms cell_start
#qsym_check_axioms cell_start_le
#qsym_check_axioms cell_lookup_done
#qsym_check_axioms cell_done
#qsym_check_axioms cell_update
#qsym_check_axioms cell_or_false

macro "qsym_cell_update " n:term:max seed:term:max xs:term:max h:term:max x:term:max : tactic =>
  `(tactic| (
    rw [cell_update $n $seed $xs $h $x]
    case hit =>
      simp [Binding.conditionalValue, Value.mask, Value.and, cell_or_false, Value.or.eq_2, Value.add,
        point_cons, point_empty]
    case keep =>
      intro j hj hne
      simp [hne, Binding.conditionalValue, Value.mask, Value.and, cell_or_false, Value.or.eq_2,
        Value.add_zero_left, Value.add_zero_right]
    all_goals try rfl
  ))

end QSym.Distribution.IndependentProduct
