import QSym.AutomatonSearch

/-! A loop reading one bit at a time can be checked against a finite
transition table by verifying just the initial state, one step and the
exit. Terminating early in a state that absorbs both transitions gives
the same result as running over the remaining suffix. -/
noncomputable section
namespace QSym.Distribution.Automaton
open IndependentProduct

variable {S ι : Type}

/-- Keep a finite iteration folded while simplifying its body and inputs.
In particular, a large literal fuel does not unroll the loop in the proof. -/
def stages {α : Type} (step : α → α) (n : ℕ) (seed : α) : α := step^[n] seed

theorem wrapStages {α : Type} (step : α → α) (n : ℕ) (seed : α) :
    step^[n] seed = stages step n seed := rfl

/-- State `s` at position `i` is represented by `encode i s` in the
kernel. Only active states need to correspond to actual loop inputs.
This allows a transition to return immediately, including when the
last symbol of a pattern is encountered. -/
theorem scan_staged_eq {α : Type} (xs : List Bool) (step : S → Bool → S) (accept : S → α) (stop : S → Bool)
    (start : S) (encode : ℕ → S → ι) {F : (ι → Option (D (D α))) → ι → Option (D (D α))}
    {seed : ι → Option (D (D α))} {fuel : ℕ} (enough : xs.length < fuel)
    (initial : stop start = false)
    (sink : ∀ s b, stop s = true → step s b = s)
    (exit : ∀ g s, stop s = false →
      F g (encode xs.length s) = some (.dirac (.dirac (accept s))))
    (advance : ∀ g (i : ℕ) b s, stop s = false → i < xs.length → xs[i]? = some b →
      F g (encode i s) =
        if stop (step s b) then some (.dirac (.dirac (accept (step s b))))
        else g (encode (i+1) (step s b))) :
    stages F fuel seed (encode 0 start) =
      some (.dirac (.dirac (accept (xs.foldl step start)))) := by
  have done (s : S) (h : stop s = true) (ys : List Bool) : ys.foldl step s = s := by
    induction ys with
    | nil => rfl
    | cons b _ ih => rw [List.foldl_cons, sink _ b h, ih]
  have loop (j i : ℕ) (s : S) (active : stop s = false)
      (hi : i ≤ xs.length) (hj : xs.length - i < j) :
      F^[j] seed (encode i s) =
        some (.dirac (.dirac (accept ((xs.drop i).foldl step s)))) := by
    induction j generalizing i s with
    | zero => omega
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      by_cases h : i = xs.length
      · subst i
        rw [List.drop_length, List.foldl_nil]
        exact exit _ s active
      · have lt : i < xs.length := by omega
        rw [advance _ i xs[i] s active lt (List.getElem?_eq_getElem lt),
          List.drop_eq_getElem_cons lt, List.foldl_cons]
        split
        · next hs => rw [done _ hs]
        · next hs => exact ih (i+1) _ (by simpa using hs) lt (by omega)
  exact loop fuel 0 start initial (by omega) (by omega)

#qsym_check_axioms scan_staged_eq

theorem scan_eq {α : Type} (xs : List Bool) (step : S → Bool → S) (accept : S → α) (stop : S → Bool)
    (start : S) (encode : ℕ → S → ι) {F : BinaryWalk.Body ι (D α)}
    (initial : stop start = false)
    (sink : ∀ s b, stop s = true → step s b = s)
    (exit : ∀ g s, stop s = false →
      (F g).bind (· (encode xs.length s)) = some (.dirac (.dirac (accept s))))
    (advance : ∀ g (i : ℕ) b s, stop s = false → i < xs.length → xs[i]? = some b →
      (F g).bind (· (encode i s)) =
        if stop (step s b) then some (.dirac (.dirac (accept (step s b))))
        else g (encode (i+1) (step s b))) :
    ((Atomic.functionValue (some F)).bind fun f => f (encode 0 start)) =
      some (.dirac (.dirac (accept (xs.foldl step start)))) := by
  have unfold_iter (j : ℕ) : Recursion.iterate F j =
      stages (fun g x => (F g).bind (· x)) j (fun _ => none) := by
    unfold stages
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', Recursion.iterate, ih]
  change (Recursion.settle (fun j => Recursion.iterate F j (encode 0 start))).orElse
    (fun _ => Atomic.kernelValueAt (fun k y => (F k).bind (· y)) (encode 0 start)) = _
  rw [Recursion.settle_eq_some (xs.length+1)
    (fun j hj => by
      rw [unfold_iter]
      exact scan_staged_eq xs step accept stop start encode (by omega) initial sink exit advance)]
  rfl

#qsym_check_axioms scan_eq

def scanState {k : ℕ} {α : Type} (codes : Fin k → α) (i : ℕ) (s : Fin k) : ℤ × (Fin 1 → α) :=
  (i, Fin.cases (motive := fun _ : Fin 1 => α) (codes s) Fin.elim0)

/-- Homogeneous loop state packs both the index and the register into
the same integer vector. -/
def scanIntState {k : ℕ} (codes : Fin k → ℤ) (i : ℕ) (s : Fin k) : Fin 2 → ℤ :=
  ![i, codes s]

theorem ltNatScan (i j : ℕ) (h : i<j) : Functions.ltN.apply (some i) (some j) = some true := by
  simp [Function2.apply, Functions.ltN, h]

/-- The split loop carries just the unread suffix. Both orders of the two
registers occur when the first assignment in the loop changes. -/
def splitState {α : Type} (xs : List Bool) (current : ℕ → S → α) (i : ℕ) (s : S) :
    ℤ × Row × (Fin 1 → α) :=
  (i, row (xs.drop i), Fin.cases (current i s) Fin.elim0)

def splitStateRev {α : Type} (xs : List Bool) (current : ℕ → S → α) (i : ℕ) (s : S) :
    ℤ × α × (Fin 1 → Row) :=
  (i, current i s, Fin.cases (row (xs.drop i)) Fin.elim0)

theorem splitExhausted :
    Option.map not (Functions.nonzeroZ.apply (some ((0 : ℕ) : ℤ))) = some true := by
  simp [Functions.nonzeroZ, Function1.apply]

theorem splitExhaustedNat :
    Option.map not (Functions.nonzeroN.apply (some 0)) = some true := by
  simp [Functions.nonzeroN, Function1.apply]

theorem splitNonzero (xs : List Bool) (i : ℕ) (hi : i < xs.length) :
    Functions.nonzeroN.apply (some (xs.drop i).length) = some true := by
  simp [Functions.nonzeroN, Function1.apply]
  omega

theorem splitHead (xs : List Bool) (i : ℕ) :
    (xs.drop i)[0]? = xs[i]? := by simp

theorem splitLength (xs : List Bool) (i : ℕ) (hi : i < xs.length) :
    Functions.leN.apply (some 1) (some (xs.drop i).length) = some true := by
  simp [Functions.leN, Function2.apply]
  omega

theorem splitPred (xs : List Bool) (i : ℕ) (hi : i < xs.length) :
    Functions.subN.apply (some (xs.drop i).length) (some 1) =
      some (xs.drop (i+1)).length := by
  simp [Functions.subN, Function2.apply, Nat.sub_sub]
  omega

/-- The staged loop uses a conditional while the kernel may already
contain the corresponding partial guard. -/
theorem guardPartial {α : Type} (p : Option Bool) (x : Option α) :
    (p.bind fun b => if b = true then x else none) = (if p = some true then x else none) := by
  rcases p with _|(_|_) <;> rfl

/-- Include the undefined values past the end. The offset may have
been written either way around. -/
theorem splitLookup (xs : List Bool) (i j k : ℕ) (hk : k = 1+j) :
    (if Functions.ltN.apply (some j) (some (xs.drop (i+1)).length) = some true
      then (xs.drop i)[k]? else none) = (xs.drop (i+1))[j]? := by
  simp [Functions.ltN, Function2.apply, Nat.add_assoc, hk]
  omega

#qsym_check_axioms splitLookup
#qsym_check_axioms splitPred
#qsym_check_axioms guardPartial

/-- Evaluate the surrounding bind and expose a possible staged callback
before unfolding basic scalar operations. -/
macro "qsym_loop_open" : tactic => `(tactic| (
  try simp only [Option.map_some, Option.some_bind, Tensor.pairValue, consSome, Tensor.nilValue,
    checked_point, callback, wrapStages]
  simp [row, castInt, Tensor.getValue, consSome, Tensor.pairValue, Tensor.nilValue, massValue,
    integrate, Binding.guardValue, Binding.conditionalValue, Value.nonzero, Value.not, BinaryWalk.point_bind, addLength]
))

/-- The same local obligations certify direct indexing, a staged
split, and a split under the kernel fixed point. -/
macro "qsym_verify_loop " xs:term:max step:term:max accept:term:max stop:term:max start:term:max
    indexed:term:max current:term:max initial:term:max sink:term:max : tactic =>
  `(tactic| first
    | refine scan_eq $xs $step $accept $stop $start $indexed $initial $sink ?_ ?_
    | refine scan_staged_eq $xs $step $accept $stop $start (splitState $xs $current)
        (by omega) $initial $sink ?_ ?_
    | refine scan_staged_eq $xs $step $accept $stop $start (splitStateRev $xs $current)
        (by omega) $initial $sink ?_ ?_
    | refine scan_eq $xs $step $accept $stop $start (splitState $xs $current) $initial $sink ?_ ?_
    | refine scan_eq $xs $step $accept $stop $start (splitStateRev $xs $current) $initial $sink ?_ ?_)

macro "qsym_loop_exit " _xs:term:max : tactic => `(tactic| (
  try dsimp only [Option.some_bind, scanState, scanIntState, BinaryWalk.walkState,
    splitState, splitStateRev, row, Matrix.cons_val_zero, Matrix.cons_val_one]
  conv_lhs =>
    arg 1
    simp (disch := omega) only [mulLength, castInt, addLength, false_ltZ, false_leZ]
  conv_lhs =>
    try simp only [Option.some_bind, Bool.false_eq_true, if_false, List.drop_length,
      List.length_nil, splitExhausted, splitExhaustedNat, if_true, Fin.cases_zero]
))

macro "qsym_loop_advance " xs:term:max i:term:max b:term:max hi:term:max hb:term:max : tactic =>
  `(tactic| (
    try dsimp only [Option.some_bind, scanState, scanIntState, BinaryWalk.walkState,
      splitState, splitStateRev, row, Matrix.cons_val_zero, Matrix.cons_val_one]
    simp (disch := omega) only [true_ltZ, true_leZ, castInt, addLength, mulLength, ltNatScan,
      indexNumber, indexDomain $xs $i $hi, addInt, consSome, ($hb : _ = some $b), if_true, Option.some_bind,
      Fin.cases_zero, splitLength $xs $i $hi, splitNonzero $xs $i $hi, splitHead, splitPred $xs $i $hi, guardPartial, splitLookup]
  ))

end QSym.Distribution.Automaton
