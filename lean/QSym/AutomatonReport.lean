import QSym.AutomatonPower
import QSym.DistributionBindObservation

/-! Transport a terminal law through the success/failure markers. Only
total tests of the reported value are available to this argument. -/
noncomputable section
namespace QSym.Distribution.Automaton

variable {α : Type} {a b : Option (D α)} {d : Option (D (D α))}

private theorem observeMarked (x : Option (D α)) (t : D α → ℝ) :
    (withFailure x 0).bind (fun m => integrate m (fun y => some (t y))) =
      Value.add (x.bind fun m => integrate m (fun y => some (t (.dirac y)))) (some (0 * t .zero)) := by
  rw [withFailure, integrate_addValue]
  apply congrArg (fun v => Value.add v (some (0 * t .zero)))
  cases x with
  | none => rfl
  | some x => exact integrate_bind x (fun y => some (.dirac (.dirac y))) (fun y => some (t y))

theorem report_raw (h : TotalEq a b) (source : TotalEq d (withFailure a 0)) :
    TotalEq d (withFailure b 0) := by
  intro t
  rw [source t, observeMarked, observeMarked, h (fun y => t (.dirac y))]

theorem report (h : TotalEq a b) (source : Normalized d (withFailure a 0)) :
    Normalized d (withFailure b 0) := by
  obtain ⟨z, hz, mass, eq⟩ := source
  exact ⟨z, hz, mass, report_raw h eq⟩

#qsym_check_axioms report
#qsym_check_axioms report_raw

end QSym.Distribution.Automaton
