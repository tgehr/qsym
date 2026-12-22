import QSym.ScoreDensity
import QSym.DistributionIntegralCertificate
import QSym.AxiomCheck

/-! A second score, such as the error marker of a checked division, may
occur only on a singleton. Replay both masked rows separately. In particular,
the exceptional row must be defined, even though it contributes no mass.
This is a terminal observation theorem, never a densityAt rewrite. -/
noncomputable section
namespace QSym.Distribution
open MeasureTheory

private theorem single_exception (c : ℝ) (g : ℝ → Option ℝ) (hc : Value.Defined (g (-c))) :
    massValue (weightValue (some g) lebesgueValue) =
      massValue (weightValue (some fun x =>
        Value.mask (Value.nonzero (Value.add (some x) (some c))) (g x)) lebesgueValue) := by
  let h := fun x => Value.mask (Value.nonzero (Value.add (some x) (some c))) (g x)
  have eq (x : ℝ) (hx : x ≠ -c) : g x = h x := by
    have ne : x+c ≠ 0 := by exact mt eq_neg_of_add_eq_zero_left hx
    simp [h, Value.mask, Value.nonzero, Value.add, ne]
  have hd : (∀ x, Value.Defined (g x)) ↔ ∀ x, Value.Defined (h x) := by
    apply forall_congr'
    intro x
    by_cases hx : x = -c
    · subst x
      simp [hc, h, Value.mask, Value.nonzero, Value.add]
      exact ⟨_,rfl⟩
    rw [eq x hx]
  have mass (w : ℝ → Option ℝ) : massValue (weightValue (some w) lebesgueValue) =
      partialIntegral volume w := by
    rw [mass_weight_test]
    change partialIntegral volume (fun x => Value.mul (some 1) (w x)) = _
    simp only [Value.mul_one_left]
  rw [mass, mass]
  change partialIntegral volume g = partialIntegral volume h
  by_cases good : ∀ x, Value.Defined (g x)
  · exact partialIntegral_congr_away g h [-c] good (hd.mp good) fun x hx => eq x (hx _ (by simp))
  simp [partialIntegral, good, mt hd.mpr good]

abbrev ScoreRow := Option (ℝ → Option (ℝ → Option (ℝ → Option ℝ)))

def splitScore (exception : Bool) (c : Option ℝ) (row : ScoreRow) : ScoreRow :=
  some fun x => some fun s => some fun t =>
    let p := Value.nonzero (Value.add (some x) c)
    Value.mask (if exception then Value.not p else p) (do
      let g ← row
      let h ← g x
      let k ← h s
      k t)

theorem scored_except {α : Type} {d : Option (D α)}
    {probe : Option ((α → Option ℝ) → Option ℝ)}
    (red : observeWith d = probe)
    (send : ℝ → α) (other : α) (weight : ℝ → Option ℝ)
    (row : ScoreRow) (c : Option ℝ) (hc : Value.Defined c)
    (w : Option ℝ) (hw : Value.Defined w)
    (instantiate : ∀ f : α → ℝ,
      probe.bind (· (fun y => some (f y))) =
        massValue (weightValue (some fun x => do
          let g ← row
          let h ← g x
          let k ← h (f (send x))
          k (f other)) lebesgueValue))
    (linear : splitScore false c row = some fun x => some fun s => some fun _ =>
        Value.mul (weight x) (some s))
    (pole : splitScore true c row =
      splitScore true c (some fun _ => some fun _ => some fun t => Value.mul w (some t))) :
    ∀ f : α → ℝ, (d.bind fun a => integrate a (fun y => some (f y))) =
      ((weightValue (some weight) lebesgueValue).bind fun a =>
        integrate a (fun x => some (f (send x)))) := by
  obtain ⟨c,rfl⟩ := hc
  obtain ⟨w,rfl⟩ := hw
  refine scored_density red send other weight _ ?_ linear
  intro f
  rw [instantiate]
  apply single_exception c
  let read := fun (v : ScoreRow) => do
    let g ← v
    let h ← g (-c)
    let k ← h (f (send (-c)))
    k (f other)
  have h := congrArg read pole
  change Value.mask (Value.not (Value.nonzero (Value.add (some (-c)) (some c)))) (read row) =
    Value.mask (Value.not (Value.nonzero (Value.add (some (-c)) (some c)))) (some (w * f other)) at h
  have hp : Value.not (Value.nonzero (Value.add (some (-c)) (some c))) = some true := by
    simp [Value.not, Value.nonzero, Value.add]
  rw [hp] at h
  exact ⟨w * f other,h⟩

#qsym_check_axioms scored_except

end QSym.Distribution
