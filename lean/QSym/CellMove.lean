import QSym.CellTree
import QSym.DensityCheck

/-!
Integrals in other coordinates. A line in one of the variables takes its place
and is the last one to be integrated. So it is an outer variable where the sum
of two normal draws, or their order, is what the others are integrated for.
-/
set_option linter.unusedSectionVars false
noncomputable section
namespace QSym.Distribution.Cylinder
open MeasureTheory Set RealTerm
variable [Values] [Knowledge] [Sound]

private theorem fibre_back {a b : ℝ} (ha : a ≠ 0) {φ : ℝ → ℝ} (h : Integrable fun z => |a|⁻¹ * φ ((z - b) / a)) : Integrable φ := by
  have g := ((h.const_mul |a|).comp_add_right b).comp_mul_right' ha
  refine g.congr (.of_forall fun y => ?_)
  show |a| * (|a|⁻¹ * φ ((y * a + b - b) / a)) = φ y
  rw [mul_inv_cancel_left₀ (abs_ne_zero.2 ha), add_sub_cancel_right, mul_div_cancel_right₀ _ ha]

/-- `shear` in the other direction. -/
private theorem shear_back {U : Type} [MeasureSpace U] [SFinite (volume : Measure U)] {A B : U → ℝ} (hA : ∀ᵐ u : U, A u ≠ 0)
    {g : ℝ × U → ℝ} (mg : Measurable g) (hg : Integrable (fun p : ℝ × U => |A p.2|⁻¹ * g ((p.1 - B p.2) / A p.2, p.2)) (volume.prod volume)) : Integrable g (volume.prod volume) := by
  obtain ⟨h1, h2⟩ := (integrable_prod_iff' hg.1).1 hg
  refine (integrable_prod_iff' mg.aestronglyMeasurable).2 ⟨?_, h2.congr ?_⟩
  · filter_upwards [hA, h1] with u ha hu using fibre_back ha hu
  · filter_upwards [hA] with u ha
    have e : ∀ z : ℝ, ‖|A u|⁻¹ * g ((z - B u) / A u, u)‖ = |A u|⁻¹ * ‖g ((z - B u) / A u, u)‖ := fun z => by rw [norm_mul, norm_inv, Real.norm_of_nonneg (abs_nonneg (A u))]
    show ∫ z, ‖|A u|⁻¹ * g ((z - B u) / A u, u)‖ = ∫ y, ‖g (y, u)‖
    simp_rw [e]
    rw [integral_const_mul, integral_sub_right_eq_self (fun z => ‖g (z / A u, u)‖) (B u), Measure.integral_comp_div (fun y => ‖g (y, u)‖) (A u), smul_eq_mul, inv_mul_cancel_left₀ (abs_ne_zero.2 ha)]

/-- The first variables with one of them behind the others. -/
private theorem last_split {n : ℕ} (h : List ℝ → ℝ) (cs : List ℝ) :
    (fun v : Fin (n + 1) → ℝ => h (List.ofFn v ++ cs)) = (fun q : ℝ × (Fin n → ℝ) => h (List.ofFn q.2 ++ q.1 :: cs)) ∘ MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n) := by
  funext v
  show h _ = h (List.ofFn (fun j => v ((Fin.last n).succAbove j)) ++ v (Fin.last n) :: cs)
  rw [List.ofFn_succ', List.concat_eq_append, List.append_assoc]
  simp [Fin.succAbove_last]

/-- An integral over the first variables and that of the same function where the line is one of them. -/
theorem thick_total {n p : ℕ} {r : Term} {w w' : Piece} (h : thick n p r [(0, w)] = some w') (cs : List ℝ) :
    (Good (n + 1) w'.denote cs → Good (n + 1) w.denote cs) ∧ (Good (n + 1) w.denote cs → Good (n + 1) w'.denote cs ∧ over (n + 1) w'.denote cs = over (n + 1) w.denote cs) := by
  obtain ⟨a, b, m, rfl⟩ := thick_spec h cs
  let P : Fin (n + 1) := ⟨p, m.place⟩
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) P
  let e' := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)
  have mp : MeasurePreserving e := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) P
  have mp' : MeasurePreserving e' := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)
  let g : ℝ × (Fin n → ℝ) → ℝ := fun q => w.denote (List.ofFn (P.insertNth (α := fun _ => ℝ) q.1 q.2) ++ cs)
  have same : (fun x : Fin (n + 1) → ℝ => w.denote (List.ofFn x ++ cs)) = g ∘ e := by
    funext x
    exact congrArg (fun y : Fin (n + 1) → ℝ => w.denote (List.ofFn y ++ cs)) (e.symm_apply_apply x).symm
  have mg : Measurable g := (piece_measurable (ρ := fun x : Fin (n + 1) → ℝ => List.ofFn x ++ cs) (front_measurable (n + 1) cs) w).comp e.symm.measurable
  have mt : ∀ t : Term, Measurable fun u : Fin n → ℝ => t.denote (List.ofFn u ++ 0 :: cs) := term_measurable (front_measurable n (0 :: cs))
  -- The new function, over the line and the other variables.
  have here : ∀ q : ℝ × (Fin n → ℝ), |a.denote (List.ofFn q.2 ++ 0 :: cs)|⁻¹ * g ((q.1 - b.denote (List.ofFn q.2 ++ 0 :: cs)) / a.denote (List.ofFn q.2 ++ 0 :: cs), q.2) =
      (dense n p a b [(0, w)]).denote (List.ofFn q.2 ++ q.1 :: cs) := fun q => by
    have := moved (f := one) (v := []) (ws := [(0, w)]) m q.1 q.2
    rw [show single one [] q.1 = 1 from rfl, mul_one] at this
    rw [← this]
    show _ = _ * (w.denote _ * 1 * 1)
    rw [mul_one, mul_one]; rfl
  have new : (fun x : Fin (n + 1) → ℝ => (dense n p a b [(0, w)]).denote (List.ofFn x ++ cs)) = (fun q : ℝ × (Fin n → ℝ) => |a.denote (List.ofFn q.2 ++ 0 :: cs)|⁻¹ * g ((q.1 - b.denote (List.ofFn q.2 ++ 0 :: cs)) / a.denote (List.ofFn q.2 ++ 0 :: cs), q.2)) ∘ e' :=
    (last_split (fun ys => (dense n p a b [(0, w)]).denote ys) cs).trans (funext fun x => (here (e' x)).symm)
  unfold Good over
  rw [same, new, mp.integrable_comp_emb e.measurableEmbedding, mp'.integrable_comp_emb e'.measurableEmbedding]
  refine ⟨shear_back (A := fun u => a.denote (List.ofFn u ++ 0 :: cs)) (B := fun u => b.denote (List.ofFn u ++ 0 :: cs)) m.steep mg, fun hg => ?_⟩
  obtain ⟨i, v⟩ := shear (mt a) (mt b) m.steep mg hg
  exact ⟨i, (mp'.integral_comp' (f := e') _).trans (v.trans (mp.integral_comp' (f := e) g).symm)⟩
#qsym_check_axioms thick_total

theorem thick_nonneg {n p : ℕ} {r : Term} {w w' : Piece} (h : thick n p r [(0, w)] = some w') (pos : ∀ ys, 0 ≤ w.denote ys) (ys : List ℝ) : 0 ≤ w'.denote ys := by
  obtain ⟨a, b, m, rfl⟩ := thick_spec h []
  -- The other expressions as values of variables.
  let σ : ℕ → Term := place' n p (.div (.sub (.atom n) b) a)
  let N := max ys.length (n + 2)
  let vs : List ℝ := List.ofFn fun i : Fin N => (σ i).denote ys
  have e : ∀ i, (σ (i + 0)).denote ys = atomAt vs i := fun i => by
    rw [Nat.add_zero, show vs = vs ++ [] from (List.append_nil _).symm, atom_front]
    split
    · rfl
    · rename_i o
      have o1 : ys.length ≤ i := (le_max_left _ _).trans (not_lt.1 o)
      have o2 : n + 2 ≤ i := (le_max_right _ _).trans (not_lt.1 o)
      have : σ i = .atom i := by
        show place' n p _ i = _
        have := m.place
        unfold place'
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      rw [this]
      show atomAt ys i = atomAt [] _
      rw [show atomAt ys i = atomAt (ys.drop i) 0 by rw [atom_drop, Nat.zero_add], List.drop_of_length_le o1]
      cases i - N <;> rfl
  show 0 ≤ if (nonzero a).holds ys = true then |a.denote ys|⁻¹ * (w.put fun i => σ (i + 0)).denote ys else 0
  split
  · rw [Piece.put_value e w]; exact mul_nonneg (inv_nonneg.2 (abs_nonneg _)) (pos vs)
  · exact le_rfl

end QSym.Distribution.Cylinder

namespace QSym.Distribution.Cells
open MeasureTheory Set RealTerm
variable [Values] [Knowledge] [Sound]
open Cylinder

/-- The value of an integral over `n` variables. Lines can take the places of some of them first. -/
def Tree.result : Tree → Piece → ℕ → List Fact → Option Term
  | .line p r T, w, k + 1, hs => (thick k p r [(0, w)]).bind fun w => T.result w (k + 1) hs
  | T, w, n, hs => T.value w n hs none none

/-- The function is positive in a part. -/
def Tree.lives : Tree → Piece → ℕ → List Fact → Bool
  | .line p r T, w, k + 1, hs => match thick k p r [(0, w)] with
    | some w => T.lives w (k + 1) hs
    | none => false
  | T, w, n, hs => T.live w n hs none none

private theorem result_plain {T : Tree} (h : ∀ p r U, T ≠ .line p r U) (w : Piece) (n : ℕ) (hs : List Fact) : T.result w n hs = T.value w n hs none none ∧ T.lives w n hs = T.live w n hs none none := by
  cases T with
  | line p r U => exact absurd rfl (h p r U)
  | _ => cases n <;> exact ⟨rfl, rfl⟩

/-- The integral over some variables, where nothing is assumed of the others. -/
theorem Tree.result_total : ∀ {T : Tree} {w : Piece} {n : ℕ} {hs : List Fact} {v : Term}, T.result w n hs = some v → ∀ {us : List ℝ}, Fits w.denote n us → (∀ f ∈ hs, Fact.holds us f) →
    Good n w.denote us ∧ over n w.denote us = v.denote us := by
  intro T
  induction T with
  | line p r T ih =>
    intro w n hs v e us f h
    cases n with
    | zero => cases e
    | succ k =>
      obtain ⟨w', hw, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨back, on⟩ := thick_total hw us
      obtain ⟨g, v'⟩ := ih e (f.imp (thick_nonneg hw) fun g => (on g).1) h
      exact ⟨back g, (on (back g)).2.symm.trans v'⟩
  | _ =>
    intro w n hs v e us f h
    rw [(result_plain (by intro _ _ _ c; cases c) w n hs).1] at e
    exact Tree.total e f h
#qsym_check_axioms Tree.result_total

theorem Tree.result_alive : ∀ {T : Tree} {w : Piece}, (∀ xs, 0 ≤ w.denote xs) → ∀ {n : ℕ} {hs : List Fact} {v : Term}, T.result w n hs = some v → T.lives w n hs = true →
    ∀ {us : List ℝ}, (∀ f ∈ hs, Fact.holds us f) → 0 < over n w.denote us := by
  intro T
  induction T with
  | line p r T ih =>
    intro w pos n hs v e l us h
    cases n with
    | zero => cases e
    | succ k =>
      obtain ⟨w', hw, e⟩ := Option.bind_eq_some_iff.1 e
      unfold lives at l
      rw [hw] at l
      obtain ⟨back, on⟩ := thick_total hw us
      have pos' := thick_nonneg hw pos
      have := ih pos' e l h
      rwa [(on (back (Tree.result_total e (.inl pos') h).1)).2] at this
  | _ =>
    intro w pos n hs v e l us h
    rw [(result_plain (by intro _ _ _ c; cases c) w n hs).1] at e
    rw [(result_plain (by intro _ _ _ c; cases c) w n hs).2] at l
    exact Tree.alive pos e l h
#qsym_check_axioms Tree.result_alive

end QSym.Distribution.Cells
