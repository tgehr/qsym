import QSym.IndexedProduct
import QSym.ConstantKernel

/-! Compute a whole vector of means without expanding the number of entries.
The prefix induction retains the coordinate once it has been sampled. -/
noncomputable section
namespace QSym.Distribution

/-- Test a raw observation with any total score on the displayed law. -/
theorem TotalEq.rawIntegral {a b : Option (D α)} {score : α → ℝ} {value : ℝ}
    (h : TotalEq a b) (computed : RawIntegral b score value) :
    RawIntegral a score value :=
  (h score).trans computed

/-- A normalized report gives a conditional mean. Recover an unnormalized
integral only when the source is also known to have unit mass. -/
theorem Normalized.rawIntegral {a b : Option (D α)} {score : α → ℝ} {value : ℝ}
    (h : Normalized a b) (unit : massValue a = some 1) (computed : RawIntegral b score value) :
    RawIntegral a score value := by
  obtain ⟨z, _, mass, integral⟩ := h.mean score value computed
  have hz : z = 1 := Option.some.inj (mass.symm.trans unit)
  rwa [hz, one_mul] at integral

/-- Reuse a checked report in a score query. The remaining goal always
concerns the raw integral of the displayed law. -/
macro "qsym_row_mean " h:term:arg : tactic => `(tactic| (
  first
  | refine Normalized.mean $h _ _ ?_
  | refine TotalEq.rawIntegral $h ?_
))

#qsym_check_axioms TotalEq.rawIntegral
#qsym_check_axioms Normalized.rawIntegral

namespace IndependentProduct

def indicatorAt (i : ℕ) (r : Row) : ℝ :=
  if r.2 0 i = some true then 1 else 0

variable (n : ℕ) (p : ℕ → ℝ)

/-- For an image of independent unit-mass factors, any score depending
only on the selected coordinate has the same integral as on that factor.
The other factors may have different laws and may be continuous. -/
theorem independent_coordinate {α β : Type} (n : ℕ) (d : ℕ → D α) (v : List α → β)
    (i : Fin n) (score : β → ℝ) (f : α → ℝ) (value : ℝ)
    (unit : ∀ j < n, massValue (some (d j)) = some 1)
    (eval : ∀ xs x, xs.length = n → xs[i.val]? = some x → score (v xs) = f x)
    (marginal : RawIntegral (some (d i)) f value) :
    RawIntegral (independent n d v) score value := by
  let prefixValue (xs : List α) := (xs[i.val]?.map f).getD value
  have step (r : ℕ) (xs : List α) (len : xs.length + r = n) :
      ((extend d v r xs).bind fun m => integrate m (fun t => some (score t))) =
      some (prefixValue xs) := by
    induction r generalizing xs with
    | zero =>
      have hi : i.val < xs.length := by omega
      have hx := List.getElem?_eq_getElem hi
      change some (score (v xs)) = _
      simp [eval xs _ (by omega) hx, prefixValue, hx]
    | succ r ih =>
      rw [extend, integrate_bind]
      simp_rw [fun x => ih (xs ++ [x]) (by simp; omega)]
      have const (c : ℝ) : integrate (d xs.length) (fun _ => some c) = some c := by
        have mass : integrate (d xs.length) (fun _ => some 1) = some 1 :=
          unit xs.length (by omega)
        rw [integrate_constant_defined _ _ ⟨_, mass⟩, mass]
        simp [Value.mul]
      rcases lt_trichotomy i.val xs.length with h|h|h
      · simp only [prefixValue, List.getElem?_append_left h]
        exact const _
      · have hit (x : α) : prefixValue (xs ++ [x]) = f x := by simp [prefixValue, h]
        have before : prefixValue xs = value := by simp [prefixValue, h]
        simp_rw [hit, before]
        rw [← h]
        exact marginal
      · have before : prefixValue xs = value := by
          simp [prefixValue, List.getElem?_eq_none h.le]
        have more (x : α) : prefixValue (xs ++ [x]) = value := by
          simp [prefixValue, List.getElem?_eq_none (show (xs ++ [x]).length ≤ i.val by simp; omega)]
        simp_rw [more, before]
        exact const _
  simpa [RawIntegral, independent, prefixValue] using step n [] (by simp)

private theorem coins_mass (j : ℕ) : massValue (some (coins p j)) = some 1 := by
  simp [massValue, coins, two, integrate, Value.add, Value.mul]

private theorem coin_indicator (j : ℕ) :
    RawIntegral (some (coins p j)) (fun b => if b then 1 else 0) (p j) := by
  simp [RawIntegral, coins, two, integrate, Value.add, Value.mul]

theorem coordinate (i : Fin n) :
    RawIntegral (independent n (coins p) row) (indicatorAt i) (p i) := by
  refine independent_coordinate n (coins p) row i _ _ _ (fun j _ => coins_mass p j) ?_
    (coin_indicator p i)
  intro xs x _ hx
  change (if xs[i.val]? = some true then (1 : ℝ) else 0) = _
  cases x <;> simp [hx]

theorem field_coordinate (i : Fin n) :
    RawIntegral (independent n (coins p) (fields n)) (fun xs => if xs i then 1 else 0) (p i) := by
  refine independent_coordinate n (coins p) (fields n) i _ _ _ (fun j _ => coins_mass p j) ?_
    (coin_indicator p i)
  intro xs x _ hx
  simp [fields, hx]

theorem iid_coordinate (n : ℕ) (q p : ℝ) (h : q = 1-p) (i : Fin n) :
    RawIntegral (product n q p false true row) (indicatorAt i) p := by
  subst q
  exact coordinate n (fun _ => p) i

theorem iid_field (n : ℕ) (q p : ℝ) (h : q = 1-p) (i : Fin n) :
    RawIntegral (product n q p false true (fields n)) (fun xs => if xs i then 1 else 0) p := by
  subst q
  exact field_coordinate n (fun _ => p) i

theorem coordinate_mean (i : Fin n) :
    ConditionalMean (independent n (coins p) row) (indicatorAt i) (p i) := by
  refine ⟨1, one_pos, independent_mass n (coins p) row ?_, ?_⟩
  · exact fun j _ => coins_mass p j
  rw [one_mul]
  exact coordinate n p i

/-- Erase the success markers only after the source has been shown equal
to a product of marked rows. A missing lookup cannot be an observed bit. -/
theorem success_rows {d : Option (D (D Row))}
    (h : d = independent n (coins p) (fun xs => Presentation.dirac (row xs))) :
    bindValue d (some some) = independent n (coins p) row := by
  rw [h]
  exact independent_bind n (coins p) _ row _ (by intros; rfl)

#qsym_check_axioms independent_coordinate
#qsym_check_axioms iid_coordinate
#qsym_check_axioms iid_field
#qsym_check_axioms field_coordinate
#qsym_check_axioms coordinate
#qsym_check_axioms coordinate_mean
#qsym_check_axioms success_rows

end IndependentProduct
end QSym.Distribution
