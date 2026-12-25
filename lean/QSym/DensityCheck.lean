import QSym.DensityTerm
import QSym.DensityLeaf
import QSym.FactTerm

/-!
The checks on a leaf whose result moves with a draw.
-/
set_option linter.unusedSectionVars false
noncomputable section
namespace QSym.RealTerm

/-- The variables where `p` is the first one. -/
def first (p i : ℕ) : Term := if i < p then .atom (i + 1) else if i = p then .atom 0 else .atom i

end QSym.RealTerm

namespace QSym.Distribution.Cylinder
open MeasureTheory Set RealTerm
variable [Values] [Knowledge] [Sound]

/-! One variable among others. -/

theorem atom_insert {n p : ℕ} (hp : p < n + 1) (y : ℝ) (u : Fin n → ℝ) (cs : List ℝ) (i : ℕ) :
    atomAt (List.ofFn ((⟨p, hp⟩ : Fin (n + 1)).insertNth (α := fun _ => ℝ) y u) ++ cs) i =
      if i < p then atomAt (List.ofFn u ++ cs) i else if i = p then y else atomAt (List.ofFn u ++ cs) (i - 1) := by
  rw [atom_front]
  rcases lt_trichotomy i p with h | h | h
  · rw [if_pos h, dif_pos (h.trans hp), atom_front, dif_pos (by omega)]
    have e : (⟨i, h.trans hp⟩ : Fin (n + 1)) = (⟨p, hp⟩ : Fin (n + 1)).succAbove ⟨i, by omega⟩ := by
      rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using h)]; rfl
    rw [e, Fin.insertNth_apply_succAbove]
  · subst h
    rw [if_neg (lt_irrefl _), if_pos rfl, dif_pos hp]
    exact Fin.insertNth_apply_same (α := fun _ => ℝ) ⟨i, hp⟩ y u
  · rw [if_neg (by omega), if_neg (by omega), atom_front]
    by_cases hn : i ≤ n
    · rw [dif_pos (by omega), dif_pos (by omega)]
      have e : (⟨i, by omega⟩ : Fin (n + 1)) = (⟨p, hp⟩ : Fin (n + 1)).succAbove ⟨i - 1, by omega⟩ := by
        rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)]
        exact Fin.ext (by simp; omega)
      rw [e, Fin.insertNth_apply_succAbove]
    · rw [dif_neg (by omega), dif_neg (by omega), show i - (n + 1) = i - 1 - n by omega]

theorem atom_between {n : ℕ} (z : ℝ) (u : Fin n → ℝ) (cs : List ℝ) (i : ℕ) :
    atomAt (List.ofFn u ++ z :: cs) i = if i < n then atomAt (List.ofFn u ++ cs) i else if i = n then z else atomAt (List.ofFn u ++ cs) (i - 1) := by
  rw [atom_front]
  rcases lt_trichotomy i n with h | h | h
  · rw [dif_pos h, if_pos h, atom_front, dif_pos h]
  · subst h; rw [dif_neg (lt_irrefl _), if_neg (lt_irrefl _), if_pos rfl, Nat.sub_self]; rfl
  · rw [dif_neg (by omega), if_neg (by omega), if_neg (by omega), atom_front, dif_neg (by omega), show i - n = i - 1 - n + 1 by omega]; rfl

/-- The variables where `p` is the first one, and one more stands behind `n` others. -/
def ahead (n p i : ℕ) : Term := if i < p then .atom (i + 1) else if i = p then .atom 0 else if i ≤ n then .atom i else .atom (i + 1)

theorem ahead_value {n p : ℕ} (hp : p < n + 1) (y z : ℝ) (u : Fin n → ℝ) (cs : List ℝ) (i : ℕ) :
    (ahead n p i).denote (y :: (List.ofFn u ++ z :: cs)) = atomAt (List.ofFn ((⟨p, hp⟩ : Fin (n + 1)).insertNth (α := fun _ => ℝ) y u) ++ cs) i := by
  rw [atom_insert]
  unfold ahead
  rcases lt_trichotomy i p with h | h | h
  · rw [if_pos h, if_pos h]
    show atomAt (List.ofFn u ++ z :: cs) i = _
    rw [atom_between, if_pos (by omega)]
  · rw [if_neg (by omega), if_pos h, if_neg (by omega), if_pos h]; rfl
  · simp only [if_neg (show ¬i < p by omega), if_neg (show ¬i = p by omega)]
    by_cases hn : i ≤ n
    · rw [if_pos hn]
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      show atomAt (List.ofFn u ++ z :: cs) j = _
      rw [atom_between, if_pos (by omega)]; rfl
    · rw [if_neg hn]
      show atomAt (List.ofFn u ++ z :: cs) i = _
      rw [atom_between, if_neg (by omega), if_neg (by omega)]

/-! Slopes that vanish on a null set only. -/

theorem first_value {n p : ℕ} (hp : p < n + 1) (y : ℝ) (u : Fin n → ℝ) (cs : List ℝ) (i : ℕ) :
    (first p i).denote (y :: (List.ofFn u ++ cs)) = atomAt (List.ofFn ((⟨p, hp⟩ : Fin (n + 1)).insertNth (α := fun _ => ℝ) y u) ++ cs) i := by
  rw [atom_insert]
  unfold first
  rcases lt_trichotomy i p with h | h | h
  · rw [if_pos h, if_pos h]; rfl
  · rw [if_neg (by omega), if_pos h, if_neg (by omega), if_pos h]; rfl
  · simp only [if_neg (show ¬i < p by omega), if_neg (show ¬i = p by omega)]
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rfl

/-- This is not zero: a number, or by the facts on the parameters. -/
def apart (a : Term) : Bool := match a.number with
  | some q => decide (q ≠ 0)
  | none => a.sure [] .apart

/-- An expression that is a line in the variable `p` with a number for its slope. -/
def tilted (a : Term) (p : ℕ) : Bool := match (a.put (first p)).line with
  | some (some c, _) => apart c
  | _ => false

/-- This is not zero for almost all values of the first `n` variables. -/
def sloped (n : ℕ) (a : Term) : Bool := (match a with
  | .mul a b | .div a b => sloped n a && sloped n b
  | .neg a | .inv a | .pow a _ => sloped n a
  | .fn .exp _ | .fn .cosh _ | .fn .pi _ => true
  | _ => false) || (apart a || (List.range n).any (tilted a))

private theorem apart_spec {a : Term} (h : apart a = true) (xs : List ℝ) : a.denote xs ≠ 0 := by
  unfold apart at h
  split at h
  · rename_i q hq
    rw [number_eq xs hq]; exact_mod_cast of_decide_eq_true h
  · exact Term.sure_spec (fun _ h => absurd h List.not_mem_nil) h

private theorem tilted_spec {n p : ℕ} (hp : p < n) {a : Term} (h : tilted a p = true) (cs : List ℝ) : ∀ᵐ u : Fin n → ℝ, a.denote (List.ofFn u ++ cs) ≠ 0 := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let P : Fin (n + 1) := ⟨p, hp⟩
  unfold tilted at h
  split at h
  · rename_i c b hl
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) P
    have mp : MeasurePreserving e := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) P
    have value : ∀ q : ℝ × (Fin n → ℝ), a.denote (List.ofFn (P.insertNth (α := fun _ => ℝ) q.1 q.2) ++ cs) =
        c.denote (List.ofFn q.2 ++ cs) * q.1 + b.denote (List.ofFn q.2 ++ cs) := fun q => by
      rw [← Term.put_value (σ := first p) (us := q.1 :: (List.ofFn q.2 ++ cs)) (fun i => first_value hp q.1 q.2 cs i) a, Term.line_value q.1 _ hl]; rfl
    have m : MeasurableSet {q : ℝ × (Fin n → ℝ) | a.denote (List.ofFn (P.insertNth (α := fun _ => ℝ) q.1 q.2) ++ cs) = 0} :=
      ((term_measurable (front_measurable (n + 1) cs) a).comp e.symm.measurable) (measurableSet_singleton 0)
    have null : (volume.prod volume) {q : ℝ × (Fin n → ℝ) | a.denote (List.ofFn (P.insertNth (α := fun _ => ℝ) q.1 q.2) ++ cs) = 0} = 0 := by
      rw [Measure.prod_apply_symm m]
      refine (lintegral_congr fun u => ?_).trans lintegral_zero
      refine measure_mono_null (fun y hy => ?_) (Real.volume_singleton (a := -b.denote (List.ofFn u ++ cs) / c.denote (List.ofFn u ++ cs)))
      have hy : a.denote (List.ofFn (P.insertNth (α := fun _ => ℝ) y u) ++ cs) = 0 := hy
      rw [value (y, u)] at hy
      rw [mem_singleton_iff, eq_div_iff (apart_spec h _)]; linarith
    have ae : ∀ᵐ q ∂(volume.prod volume), a.denote (List.ofFn (P.insertNth (α := fun _ => ℝ) q.1 q.2) ++ cs) ≠ 0 := by
      rw [ae_iff]; simpa using null
    filter_upwards [mp.quasiMeasurePreserving.ae ae] with u hu
    have s : P.insertNth (α := fun _ => ℝ) (e u).1 (e u).2 = u := e.symm_apply_apply u
    rwa [s] at hu
  · cases h

theorem sloped_spec {n : ℕ} (cs : List ℝ) {a : Term} : sloped n a = true → ∀ᵐ u : Fin n → ℝ, a.denote (List.ofFn u ++ cs) ≠ 0 := by
  have direct : ∀ {a : Term}, (apart a || (List.range n).any (tilted a)) = true → ∀ᵐ u : Fin n → ℝ, a.denote (List.ofFn u ++ cs) ≠ 0 := fun {a} h => by
    rcases Bool.or_eq_true_iff.1 h with h | h
    · exact .of_forall fun u => apart_spec h _
    · obtain ⟨p, hp, h⟩ := List.any_eq_true.1 h
      exact tilted_spec (List.mem_range.1 hp) h cs
  induction a with
  | zero | one | nat | int | rat | atom | add | sub => intro h; unfold sloped at h; exact direct (by simpa using h)
  | neg a ih => intro h; unfold sloped at h; exact (Bool.or_eq_true_iff.1 h).elim (fun h => (ih h).mono fun _ hu => neg_ne_zero.2 hu) direct
  | inv a ih => intro h; unfold sloped at h; exact (Bool.or_eq_true_iff.1 h).elim (fun h => (ih h).mono fun _ hu => inv_ne_zero hu) direct
  | pow a k ih => intro h; unfold sloped at h; exact (Bool.or_eq_true_iff.1 h).elim (fun h => (ih h).mono fun _ hu => pow_ne_zero k hu) direct
  | mul a b iha ihb =>
    intro h; unfold sloped at h
    refine (Bool.or_eq_true_iff.1 h).elim (fun h => ?_) direct
    filter_upwards [iha (Bool.and_eq_true_iff.1 h).1, ihb (Bool.and_eq_true_iff.1 h).2] with u h1 h2 using mul_ne_zero h1 h2
  | div a b iha ihb =>
    intro h; unfold sloped at h
    refine (Bool.or_eq_true_iff.1 h).elim (fun h => ?_) direct
    filter_upwards [iha (Bool.and_eq_true_iff.1 h).1, ihb (Bool.and_eq_true_iff.1 h).2] with u h1 h2 using div_ne_zero h1 h2
  | fn f a _ =>
    intro h
    cases f with
    | exp => exact .of_forall fun u => (Real.exp_pos _).ne'
    | cosh => exact .of_forall fun u => (Real.cosh_pos _).ne'
    | pi => exact .of_forall fun u => Real.pi_pos.ne'
    | _ => unfold sloped at h; exact direct (by simpa using h)

/-! The density of a leaf, as Lean finds it. -/

/-- That of the result `r` in the place of the draw `p`, before the others are integrated. -/
def thick (n p : ℕ) (r : Term) (ws : List (ℕ × Piece)) : Option Piece := match (r.put (ahead n p)).line with
  | some (some a, b) => if (decide (p < n + 1) && a.reads (fun i => decide (i ≠ n)) && b.reads (fun i => decide (i ≠ n)) && sloped n a) = true
      then some (dense n p a b ws) else none
  | _ => none

theorem thick_spec {n p : ℕ} {r : Term} {ws : List (ℕ × Piece)} {w : Piece} (h : thick n p r ws = some w) (cs : List ℝ) :
    ∃ a b, Moves n p r a b cs ∧ w = dense n p a b ws := by
  unfold thick at h
  split at h
  · rename_i a b hl
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨hp, ha⟩, hb⟩, hs⟩ := hc
      have away : ∀ (u : Fin n → ℝ) (z z' : ℝ) (i : ℕ), decide (i ≠ n) = true → atomAt (List.ofFn u ++ z :: cs) i = atomAt (List.ofFn u ++ z' :: cs) i := fun u z z' i hi => by
        have hi := of_decide_eq_true hi
        rw [atom_between, atom_between, if_neg hi, if_neg hi]
      refine ⟨a, b, ⟨hp, fun u z z' => ⟨Term.reads_value (away u z z') a ha, Term.reads_value (away u z z') b hb⟩, fun u y => ?_, sloped_spec (0 :: cs) hs⟩, (Option.some.inj h).symm⟩
      rw [← Term.put_value (σ := ahead n p) (fun i => ahead_value hp y 0 u cs i) r, Term.line_value y _ hl]; rfl
    · cases h
  · cases h
#qsym_check_axioms thick_spec

end QSym.Distribution.Cylinder
