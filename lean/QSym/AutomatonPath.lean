import QSym.AutomatonRun
import QSym.Ballot

/-! A path scan uses an integer register for the height. The abstract
state is `none` once the guard fails and the whole loop returns false.
Verify the transitions for an arbitrary reachable height, without
bounding it by the input length. -/
noncomputable section
namespace QSym.Distribution.Automaton
open IndependentProduct

/-- Shift the register by the walk's lower barrier. The ballot laws use
nonnegative distances from this barrier throughout. -/
def pathState (barrier : ℤ) (i : ℕ) (s : Option ℕ) : Fin 2 → ℤ := ![i, barrier + (s.getD 0 : ℕ)]

macro "qsym_verify_path " start:term:max step:term:max accept:term:max barrier:term:max : tactic =>
  `(tactic| (
    intro xs h
    simp [row, castInt, Tensor.getValue, consSome, Tensor.pairValue, Tensor.nilValue, massValue,
      integrate, Binding.conditionalValue, Value.nonzero, Value.not, BinaryWalk.point_bind]
    refine scan_eq xs $step $accept Option.isNone (some $start)
      (pathState $barrier) rfl (by intro s b hs; cases s <;> first | rfl | contradiction) ?_ ?_
    · intro g s hs
      rcases s with _|j
      · contradiction
      dsimp only [Option.some_bind, pathState, Matrix.cons_val_zero, Matrix.cons_val_one]
      conv_lhs =>
        arg 1
        simp (disch := omega) only [mulLength, castInt, addLength, false_ltZ, false_leZ]
      norm_num [Functions.leN, Functions.ltN, Functions.castNZ, Functions.addZ,
        Functions.nonzeroN, Functions.nonzeroZ, Functions.eqB, Functions.mulZ,
        Function1.apply, Function2.apply, Ballot.accept] <;> omega
    · intro g i b s hs hi hb
      rcases s with _|j
      · contradiction
      dsimp only [Option.some_bind, pathState, Matrix.cons_val_zero, Matrix.cons_val_one]
      simp (disch := omega) only [true_ltZ, true_leZ, castInt, addLength, mulLength, ltNatScan,
        indexNumber, indexDomain xs i hi, addInt, consSome, hb, if_true, Option.some_bind]
      cases b <;> cases j <;>
        norm_num [Option.map, integrate, BinaryWalk.point_bind, Functions.addN,
          Functions.leN, Functions.ltN, Functions.mulN, Functions.castNZ, Functions.addZ,
          Functions.leZ, Functions.ltZ, Functions.nonzeroN, Functions.nonzeroZ,
          Functions.mulZ, Functions.subN, Functions.eqB, Function1.apply, Function2.apply,
          Ballot.step, Ballot.accept, Binding.guardValue, Option.getD]
      all_goals first | rfl | (split <;> first | rfl | omega | simp [add_assoc]) | simp [add_assoc]
      all_goals rfl
  ))

macro "qsym_path_steps " n:term:max q:term:max p:term:max start:term:max step:term:max accept:term:max barrier:term:max : tactic =>
  `(tactic| (
    qsym_rows_steps $n $q $p (fun xs => $accept (xs.foldl $step (some $start)))
    qsym_verify_path $start $step $accept $barrier
  ))

macro "qsym_path_report " result:term:max : tactic =>
  `(tactic| first | apply report_raw $result | apply report_marked $result (by norm_num))

macro "qsym_path_scan_at " n:term:max q:term:max p:term:max start:term:max finish:term:max barrier:term:max : tactic =>
  `(tactic| (
    have result := Ballot.law $n $start $finish $q $p (by norm_num)
    first
    | (rw [Ballot.probability_balanced] at result; qsym_path_report result)
    | qsym_path_report result
    qsym_path_steps $n $q $p $start Ballot.step (Ballot.accept $finish) $barrier
  ))

macro "qsym_path_scan " n:term:max q:term:max p:term:max start:term:max finish:term:max : tactic =>
  `(tactic| qsym_path_scan_at $n $q $p $start $finish 0)

macro "qsym_path_scan_flip_at " n:term:max q:term:max p:term:max start:term:max finish:term:max barrier:term:max : tactic =>
  `(tactic| (
    have result := Ballot.law_flip $n $start $finish $q $p (by norm_num)
    first
    | (rw [Ballot.probability_balanced] at result; qsym_path_report result)
    | qsym_path_report result
    qsym_path_steps $n $q $p $start (fun s b => Ballot.step s (!b)) (Ballot.accept $finish) $barrier
  ))

macro "qsym_path_scan_flip " n:term:max q:term:max p:term:max start:term:max finish:term:max : tactic =>
  `(tactic| qsym_path_scan_flip_at $n $q $p $start $finish 0)

macro "qsym_path_survive_at " n:term:max q:term:max p:term:max start:term:max barrier:term:max : tactic =>
  `(tactic| (
    qsym_path_report (Ballot.law_survive $n)
    qsym_path_steps $n $q $p $start Ballot.step Option.isSome $barrier
  ))

macro "qsym_path_survive " n:term:max q:term:max p:term:max start:term:max : tactic =>
  `(tactic| qsym_path_survive_at $n $q $p $start 0)

macro "qsym_path_survive_flip_at " n:term:max q:term:max p:term:max start:term:max barrier:term:max : tactic =>
  `(tactic| (
    qsym_path_report (Ballot.law_survive_flip $n)
    qsym_path_steps $n $q $p $start (fun s b => Ballot.step s (!b)) Option.isSome $barrier
  ))

macro "qsym_path_survive_flip " n:term:max q:term:max p:term:max start:term:max : tactic =>
  `(tactic| qsym_path_survive_flip_at $n $q $p $start 0)

end QSym.Distribution.Automaton
