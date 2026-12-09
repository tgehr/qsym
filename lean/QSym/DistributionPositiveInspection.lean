import QSym.DistributionAtomicKernel

/-! A whole-distribution test can be admissible when its positive answer only
adds outcomes. Strict lower bounds on atom mass are witnessed at a finite stage
of an increasing chain. Exact error masses can still be read on ranked inputs. -/
noncomputable section
namespace QSym.Distribution.Atomic.PositiveInspection
open OmegaCompletePartialOrder
open scoped ENNReal

variable {S T : Type*} [CompleteLattice S] [CompleteLattice T]

/-- A branch is monotone when the upper arm extends the lower one everywhere. -/
def branch (p : S →o Prop) (lo hi : S →o T) (extendsArm : lo ≤ hi) : S →o T where
  toFun x := @ite T (p x) (Classical.propDecidable _) (hi x) (lo x)
  monotone' := by
    intro x y h
    by_cases hx : p x
    · simp [hx, p.monotone h hx, hi.monotone h]
    · by_cases hy : p y
      · simpa [hx, hy] using (lo.monotone h).trans (extendsArm y)
      · simpa [hx, hy] using lo.monotone h

theorem continuous (p : S →o Prop) (lo hi : S →o T) (h : lo ≤ hi)
    (hp : ωScottContinuous p) (hl : ωScottContinuous lo) (hu : ωScottContinuous hi) :
    ωScottContinuous (branch p lo hi h) := by
  classical
  apply ωScottContinuous_iff_map_ωSup_of_orderHom.mpr
  intro c
  change (if p (ωSup c) then hi (ωSup c) else lo (ωSup c)) =
    ⨆ n : ℕ, branch p lo hi h (c n)
  have sup_le' (n : ℕ) : c n ≤ ωSup c := le_iSup c n
  apply le_antisymm
  · by_cases top : p (ωSup c)
    · rw [if_pos top, hu.map_ωSup_of_orderHom c]
      obtain ⟨j,hj⟩ : ∃ j : ℕ, p (c j) := by
        rw [hp.map_ωSup_of_orderHom c] at top
        change (⨆ n : ℕ, p (c n)) at top
        simpa using top
      apply iSup_le
      intro n
      let m := max n j
      have hm : p (c m) := p.monotone (c.monotone (le_max_right n j)) hj
      exact (hi.monotone (c.monotone (le_max_left n j))).trans
        ((by simp [branch, hm] : hi (c m) ≤ branch p lo hi h (c m)).trans (le_iSup (fun l : ℕ => branch p lo hi h (c l)) m))
    · rw [if_neg top, hl.map_ωSup_of_orderHom c]
      apply iSup_le
      intro n
      have hn : ¬ p (c n) := fun hn => top (p.monotone (sup_le' n) hn)
      exact (by simp [branch, hn] : lo (c n) ≤ branch p lo hi h (c n)).trans (le_iSup (fun l : ℕ => branch p lo hi h (c l)) n)
  · exact iSup_le (fun n => (branch p lo hi h).monotone (sup_le' n))

/-- Looking for more than a fixed amount of mass at one outcome is a
Scott-open predicate. This includes the question whether an error is possible. -/
def aboveAtom (a : α) (bound : ℝ≥0∞) : Model α →o Prop where
  toFun m := bound < m.1 a
  monotone' _ _ h := fun hab => lt_of_lt_of_le hab (h.1 a)

theorem aboveAtom_continuous (a : α) (r : ℝ≥0∞) : ωScottContinuous (aboveAtom a r) := by
  apply ωScottContinuous_iff_map_ωSup_of_orderHom.mpr
  intro c
  apply propext
  change (r < ⨆ n : ℕ, (c n).1 a) ↔ (⨆ n : ℕ, (r < (c n).1 a))
  simpa using (lt_iSup_iff : r < (⨆ n : ℕ, (c n).1 a) ↔ ∃ n : ℕ, r < (c n).1 a)

/-- Mixing the recursive result with a fixed successful trial keeps the
normalizing denominator positive, even when the callback diverges. -/
theorem normalized_error_positive {anchor weight mass error : ℝ}
    (ha : 0 < anchor) (hw : 0 < weight) (hm : 0 ≤ mass) :
    0 < weight * error / (anchor + weight * mass) ↔ 0 < error := by
  rw [div_pos_iff_of_pos_right (add_pos_of_pos_of_nonneg ha (mul_nonneg hw.le hm)),
    mul_pos_iff_of_pos_left hw]

/-- Holding each arm fixed makes two unfoldings sufficient. This needs only
monotonicity of the guard, even when its truth does not have a finite witness. -/
theorem two_stages (p : S →o Prop) (lo hi : S) (h : lo ≤ hi) :
    let f := branch p (OrderHom.const S lo) (OrderHom.const S hi) (fun _ => h)
    f.lfp = f (f ⊥) := by
  classical
  let f := branch p (OrderHom.const S lo) (OrderHom.const S hi) (fun _ => h)
  change f.lfp = f (f ⊥)
  have fixed : f (f (f ⊥)) = f (f ⊥) := by
    by_cases hb : p ⊥
    · simp [f, branch, hb, p.monotone (bot_le : ⊥ ≤ hi) hb]
    · by_cases hl : p lo
      · simp [f, branch, hb, hl, p.monotone h hl]
      · simp [f, branch, hb, hl]
  exact le_antisymm (f.lfp_le_fixed fixed) (f.map_le_lfp (f.map_le_lfp bot_le))

/-- More generally, any monotone inspection with finitely many possible
results has a source-independent unfolding bound. Equal weights with different
visited sets may count as different outcomes. -/
theorem finite_range (f : S →o S) (results : Finset S) (covers : ∀ x, f x ∈ results) :
    f.lfp = f^[results.card] ⊥ := by
  classical
  let u := fun n : ℕ => f^[n] ⊥
  have mono : Monotone u := f.monotone.monotone_iterate_of_le_map bot_le
  have next (n : ℕ) : u (n+1) = f (u n) := Function.iterate_succ_apply' _ _ _
  have below (n : ℕ) : u n ≤ f.lfp := by
    induction n with
    | zero => exact bot_le
    | succ n ih => simpa only [next, f.map_lfp] using f.monotone ih
  let visit (i : Fin (results.card+1)) : ↥results := ⟨f (u i.val), covers _⟩
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt visit (by simp)
  have finish (i j : Fin (results.card+1)) (ij : i < j) (he : visit i = visit j) :
      f.lfp = u results.card := by
    have same : u (j.val+1) = u (i.val+1) :=
      (next _).trans ((congrArg Subtype.val he.symm).trans (next _).symm)
    have step : f (u (i.val+1)) ≤ u (i.val+1) := by
      rw [← next, ← same]
      exact mono (by omega)
    exact le_antisymm ((f.lfp_le step).trans (mono (by omega))) (below _)
  rcases lt_or_gt_of_ne ne with hij | hji
  · exact finish i j hij eq
  · exact finish j i hji eq.symm

end QSym.Distribution.Atomic.PositiveInspection
