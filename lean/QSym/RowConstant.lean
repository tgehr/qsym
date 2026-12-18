import QSym.RowConcat

/-! A total, unit-mass product can be discarded when its continuation
is constant on its support. The law concerns only terminal observations.
In particular, the continuation may contain further sampling or failure. -/
noncomputable section
namespace QSym.Distribution.IndependentProduct

variable {α β γ : Type}

theorem tree_constant (n : ℕ) (q p : ℝ) (a b : α) (v : List α → β)
    (k : β → Option (D γ)) {d : Option (D γ)} (unit : q+p=1)
    (constant : ∀ xs : List α, xs.length = n → k (v xs) = d)
    (r : ℕ) (xs : List α) (len : xs.length + r = n) :
    TotalEq (bind (tree q p a b v r xs) k) d := by
  induction r generalizing xs with
  | zero =>
    intro t
    rw [tree, bind, constant xs len]
  | succ r ih =>
    intro t
    simp only [tree, bind, integrate_addValue, integrate_scaleValue,
      ih (xs ++ [a]) (by simp; omega) t, ih (xs ++ [b]) (by simp; omega) t]
    cases d.bind (fun d => integrate d (fun x => some (t x))) <;>
      simp [Value.add, Value.mul, ← add_mul, unit]

variable {x y z : Option (D γ)}

theorem discard_rows (n : ℕ) (q p : ℝ)
    {lhs : Option (D (D Row))} {k : D Row → Option (D γ)}
    (unit : q+p=1) (draw : lhs = sampled n q p row)
    (constant : ∀ xs : List Bool, xs.length = n → k (.dirac (row xs)) = y) :
    TotalEq (bindValue lhs (some k)) y := by
  rw [draw]
  exact tree_constant n q p false true (fun xs => .dirac (row xs)) k unit constant n [] (by simp)

theorem terminal_raw (h : TotalEq x y) (result : TotalEq y z) : TotalEq x z :=
  fun t => (h t).trans (result t)

theorem terminal_normalized (h : TotalEq x y) (result : Normalized y z) : Normalized x z := by
  obtain ⟨m, pos, mass, law⟩ := result
  refine ⟨m, pos, h.mass.trans mass, ?_⟩
  intro t
  rw [integrate_scaleValue, h t, ← integrate_scaleValue]
  exact law t

#qsym_check_axioms discard_rows
#qsym_check_axioms terminal_normalized

macro "qsym_discard_rows " n:term:max q:term:max p:term:max : tactic => `(tactic| (
  first
  | apply terminal_raw
  | apply terminal_normalized
  · apply discard_rows $n $q $p (by norm_num)
    · qsym_draw_rows $n $q $p
    · intro xs _
      rw [checked_point]
))

end QSym.Distribution.IndependentProduct
