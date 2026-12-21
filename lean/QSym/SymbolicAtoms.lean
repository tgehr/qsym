import QSym.Relative
import QSym.Statistics

/-! Finite symbolic likelihoods on checked paths. Successful atoms and
empty markers share one positive normalizer. Probe both the checked tree
and its projection before erasing zero-weight branches. -/
namespace QSym.Distribution.SymbolicAtoms

def Observed {α : Type} (e : ℝ) (d : Option (D (D α))) (p : Option (D α)) : Prop :=
  Normalized d (withFailure p e) ∧
  TotalEq (normalizeAgainst d (bindValue d (some some))) p ∧
  FailureShare d (bindValue d (some some)) e

theorem observed {α : Type} {d : Option (D (D α))} {p : Option (D α)}
    (s e : ℝ) (hs : 0 < s) (he : 0 ≤ e)
    (all : massValue d = some (s+e)) (live : massValue (bindValue d (some some)) = some s)
    (checked : TotalEq (scaleValue (some (s+e)⁻¹) d) (withFailure p ((s+e)⁻¹*e)))
    (success : TotalEq (scaleValue (some (s+e)⁻¹) (bindValue d (some some))) p) :
    Observed ((s+e)⁻¹*e) d p := by
  have h := add_pos_of_pos_of_nonneg hs he
  refine ⟨⟨s+e,h,all,checked⟩, ?_, s+e, s, all, live, hs.le, le_add_of_nonneg_right he, ?_⟩
  · simpa [normalizeAgainst, all, h.ne'] using success
  · rw [if_neg h.ne']
    field_simp

macro "qsym_symbolic_atoms " s:term:arg e:term:arg : tactic => `(tactic| (
  qsym_eval_factor
  refine observed $s $e (by positivity) (by positivity) ?_ ?_ ?_ ?_
  · qsym_relative_sum <;> norm_num <;> ring! <;> simp
  · qsym_relative_sum <;> norm_num <;> ring! <;> simp
  · intro f
    qsym_relative_sum <;> norm_num <;> ring! <;> simp
  · intro f
    qsym_relative_sum <;> norm_num <;> ring! <;> simp
))

end QSym.Distribution.SymbolicAtoms
