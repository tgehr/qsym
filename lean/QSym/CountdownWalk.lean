import QSym.RowProduct

/-! A pair of naturals carries the remaining rank and the current register.
    Reindex by elapsed steps so the existing affine transition law applies. -/

namespace QSym.Distribution.BinaryWalk

open QSym.Distribution.IndependentProduct

def countdownState (n m a i x : ℕ) : Fin 2 → ℕ :=
  Fin.cases (n-i) (Fin.cases (walkValue m a i x) Fin.elim0)

private theorem second (i x : ℕ) :
    Fin.cases (motive := fun _ : Fin 2 => ℕ) i (fun j => Fin.cases x Fin.elim0 j) 1 = x := rfl

macro "qsym_countdown_finish" : tactic => `(tactic| (
    intro g x
    norm_num [countdownState, Tensor.getValue, consSome, Tensor.nilValue,
      Functions.castNZ, Functions.nonzeroZ, Function1.apply, Value.not, Binding.conditionalValue] <;> rfl
))

macro "qsym_countdown_step " n:term:max : tactic => `(tactic| (
    intro g i x hi
    have h : 1 ≤ ($n : ℕ)-i := Nat.sub_pos_of_lt hi
    have hz : ($n : ℕ)-i ≠ 0 := Nat.ne_of_gt h
    unfold countdownState orderedAdd
    norm_num [second, Tensor.getValue, consSome, Tensor.nilValue,
      Functions.castNZ, Functions.nonzeroZ, Functions.subN, Function1.apply, Function2.apply,
      Binding.conditionalValue, Value.not, h, hz, Nat.sub_sub, walkValue_eq, shift, shift_zero]
    try simp only [h, hz, if_true, if_false, Nat.sub_sub, consSome, Option.some_bind]
))

macro "qsym_countdown_walk_using " s:term:max m:term:max a:term:max flip:term:max
    b:term:max p:term:max n:term:max weights:term:max : tactic =>
  `(tactic| (
    qsym_loop_evaluate
    first
    | refine BinaryWalk.forward $s $m $b $p $n
        (countdownState $n $m $a) (walkValue $m $a $n) $flip $weights ?_ ?_
    | refine markedForward $s $m $b $p $n
        (countdownState $n $m $a) (walkValue $m $a $n) $flip $weights (by norm_num) ?_ ?_
    · qsym_countdown_finish
    · qsym_countdown_step $n
      all_goals norm_num [countdownState, walkValue_eq, shift, shift_zero, second, consSome, Functions.mulN, Functions.addN, Function2.apply,
        Value.mul, Value.add, Nat.mul_comm, Nat.add_comm] <;> first | rfl | (ring_nf <;> rfl)
  ))

macro "qsym_checked_countdown_walk " s:term:max m:term:max a:term:max b:term:max p:term:max
    n:term:max weights:term:max : tactic =>
  `(tactic| (
    qsym_loop_evaluate
    refine BinaryWalk.checkedForward $s $m $b $p $n
      (countdownState $n $m $a) (walkValue $m $a $n) false $weights ?_ ?_
    · qsym_countdown_finish
    · qsym_countdown_step $n
      qsym_checked_affine_step $p
  ))

end QSym.Distribution.BinaryWalk
