import QSym.CylinderLaw
import QSym.DrawData

/-! Reuse the spline calculation on an evaluated program of independent
uniform draws. The change of representation keeps each integration in
place, including strict products and the order of the variables. -/

noncomputable section
namespace QSym.Distribution.Cylinder
open MeasureTheory RealTerm
open Uniform.Spline (Draws rational rational_value)

/-- Recover the range written in a density, checking its height against
the two endpoints. Rationality makes all three independent of the draws. -/
def drawBox : Piece → Option Uniform.Spline.Range
  | .mask (.and (.le a (.atom 0)) (.le (.atom 0) b)) (.term r) =>
    (rational a).bind fun l => (rational b).bind fun u =>
      if l < u ∧ rational r = some (u - l)⁻¹ then some (a, b) else none
  | _ => none

theorem drawBox_value {w : Piece} {p : Uniform.Spline.Range} (h : drawBox w = some p)
    (xs : List ℝ) (x : ℝ) :
    w.denote (x :: xs) = Uniform.pdf (p.1.denote []) (p.2.denote []) x := by
  unfold drawBox at h
  split at h
  · obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.1 h
    split_ifs at h with c
    cases h
    simp only [Piece.denote, Cond.holds, Term.denote, atomAt, Bool.and_eq_true,
      decide_eq_true_eq, rational_value hl, rational_value hu, rational_value c.2,
      Rat.cast_inv, Rat.cast_sub, Uniform.pdf, Set.indicator, Set.mem_Icc]
  · cases h

/-- Reindex a straight line of draws, or a mixture of them, as nested
binds. A success marker carries its real value in the first slot. -/
def Program.draws : Program → Option Draws
  | .point (_ :: _) (t :: _) => some (.point t)
  | .draw w e => (drawBox w).bind fun p => e.draws.map (.bind (.draw p))
  | .add e e' => e.draws.bind fun a => e'.draws.map (.add a)
  | .scale (.term r) e => (rational r).bind fun _ => e.draws.map (.scale r)
  | _ => none

/-- The initial zero used in spline sums agrees with the default of an
index beyond the last variable. -/
private theorem append_zero (t : Term) (xs : List ℝ) :
    t.denote (xs ++ [0]) = t.denote xs := by
  have same (i : ℕ) : atomAt (xs ++ [0]) i = atomAt xs i := by
    induction xs generalizing i with
    | nil => cases i <;> rfl
    | cons x xs ih => cases i with
      | zero => rfl
      | succ i => exact ih i
  induction t <;> simp_all only [Term.denote]

theorem Program.draws_read : ∀ (e : Program) {a : Draws}, e.draws = some a →
    ∀ xs, Reads (flagged number) (a.markedRun (xs ++ [0])) e xs := by
  intro e
  induction e with
  | point v rs =>
    intro a h
    cases v with
    | nil => cases h
    | cons v vs =>
      cases rs with
      | nil => cases h
      | cons t ts =>
        cases h
        intro xs f F _ hf
        change f (.dirac (t.denote (xs ++ [0]))) = _
        rw [append_zero]
        exact hf (v :: vs) (numbers (t :: ts) xs)
  | draw w e ih =>
    intro a h xs f F hF hf
    rw [draws] at h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 h
    unfold Obs
    rw [Draws.markedRun, MixtureObservation.bind_test, Program.test]
    refine congrArg (partialIntegral volume) (funext fun x => ?_)
    rw [drawBox_value hp]
    exact congrArg (Value.mul _) (ih hk (x :: xs) f F hF hf)
  | add e e' ih ih' =>
    intro a h xs f F hF hf
    rw [draws] at h
    obtain ⟨k, hk, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 h
    exact Obs.add (ih hk xs f F hF hf) (ih' hm xs f F hF hf)
  | scale w e ih =>
    intro a h xs f F hF hf
    cases w with
    | term r =>
      rw [draws] at h
      obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 h
      exact Obs.scale (W := .term r) (congrArg some ((rational_value hq []).trans (rational_value hq xs).symm))
        (ih hk xs f F hF hf)
    | mask | add | mul => cases h
  | void | undefined | choose => intro a h; cases h

section
variable {e : Program} {d target : Option (D (D ℝ))} (a : Draws)
    (hd : Reads (flagged number) d e []) (h : e.draws = some a)
include hd h

theorem spline : MarkedBoundedEq d (a.markedRun [0]) := by
  intro f hf hb
  have ht : Tame fun v x => f (flagged number v x) := by
    constructor
    · intro v
      cases v with
      | nil => exact (measurable_const : Measurable fun _ : ℕ → ℝ => f .zero)
      | cons => exact hf.comp (measurable_pi_apply 0)
    · intro v R
      cases v with
      | nil => exact ⟨|f .zero|, fun _ _ => le_rfl⟩
      | cons => exact hb.imp fun _ h x _ => h (x 0)
  exact (hd _ _ ht fun _ _ => rfl).trans (e.draws_read h [] _ _ ht fun _ _ => rfl).symm

theorem spline_raw (ht : MarkedBoundedEq (a.markedRun [0]) target) :
    MarkedBoundedEq d target :=
  fun f hf hb => (spline a hd h f hf hb).trans (ht f hf hb)

theorem spline_report (ht : MarkedBoundedNormalized (a.markedRun [0]) target) :
    MarkedBoundedNormalized d target := by
  obtain ⟨z, hz, hm, ht⟩ := ht
  have he := spline a hd h
  refine ⟨z, hz, he.mass.trans hm, fun f hf hb => Eq.trans ?_ (ht f hf hb)⟩
  rw [integrate_scaleValue, integrate_scaleValue, he f hf hb]

theorem spline_mean {v : ℝ}
    (ht : ConditionalMean (bindValue (a.markedRun [0]) (some some)) (fun x => x) v) :
    ConditionalMean (bindValue d (some some)) (fun x => x) v := by
  obtain ⟨z, hz, hm, ht⟩ := ht
  have equal (t : D ℝ → Option ℝ) (i : Option ℕ)
      (ok : ∀ v x, t (flagged number v x) = some (kept succeeds i v x)) :
      (d.bind fun m => integrate m t) = ((a.markedRun [0]).bind fun m => integrate m t) :=
    (hd t _ (kept_tame _ _) ok).trans (e.draws_read h [] t _ (kept_tame _ _) ok).symm
  refine ⟨z, hz, Eq.trans ?_ hm, Eq.trans ?_ ht⟩
  · unfold massValue
    rw [MixtureObservation.bind_test, MixtureObservation.bind_test]
    exact equal (fun b => integrate b fun _ => some 1) none (fun v _ => by cases v <;> rfl)
  · rw [MixtureObservation.bind_test, MixtureObservation.bind_test]
    exact equal (fun b => integrate b fun x => some x) (some 0) (fun v _ => by cases v <;> rfl)

/-- In the raw query the surviving mass must be one. On markers, the
success test extends to a total test by giving other missing values zero.
This lets the displayed law certify that there was no loss to failures. -/
theorem spline_moment {v : ℝ} {out : Option (D ℝ)}
    (ht : ConditionalMean (bindValue (a.markedRun [0]) (some some)) (fun x => x) v)
    (hl : MarkedBoundedEq (a.markedRun [0]) (withFailure out 0))
    (hu : massValue (withFailure out 0) = some 1) :
    RawIntegral (bindValue d (some some)) (fun x => x) v := by
  obtain ⟨z, _, hm, hv⟩ := spline_mean a hd h ht
  let f (b : D ℝ) := (integrate b fun _ => some 1).getD 0
  have unit : massValue (bindValue d (some some)) = some 1 := by
    refine (MixtureObservation.bind_test d some (fun _ => some 1)).trans ?_
    have test := hd (fun b => integrate b fun _ => some 1) _ (kept_tame succeeds none)
      (fun v _ => by cases v <;> rfl)
    have total := hd (fun b => some (f b)) _ (kept_tame succeeds none)
      (fun v _ => by cases v <;> rfl)
    refine test.trans (total.symm.trans ?_)
    exact (spline_raw a hd h hl f measurable_const ⟨‖(1 : ℝ)‖, fun _ => le_rfl⟩).trans
      ((Marks.with_failure_zero out f).trans (Marks.mass.symm.trans hu))
  have hz := Option.some.inj (hm.symm.trans unit)
  rw [hz, one_mul] at hv
  exact hv

#qsym_check_axioms spline_moment
#qsym_check_axioms spline
#qsym_check_axioms spline_raw
#qsym_check_axioms spline_report
#qsym_check_axioms spline_mean
end
end QSym.Distribution.Cylinder
