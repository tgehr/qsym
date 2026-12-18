import QSym.IndependentProduct
noncomputable section
namespace QSym.Distribution.IndependentProduct
open scoped Distribution

/-- A runtime length and one lookup function, with undefined entries outside the row. -/
abbrev Row := ℕ × (Fin 1 → ℕ → Option Bool)
def row (xs : List Bool) : Row :=
  (xs.length, Fin.cases (motive := fun _ : Fin 1 => ℕ → Option Bool) (fun i => xs[i]?) Fin.elim0)
def state (xs : List Bool) : ℤ × (Fin 1 → Row) :=
  (xs.length, Fin.cases (motive := fun _ : Fin 1 => Row) (row xs) Fin.elim0)
def fields (n : ℕ) (xs : List Bool) := fun i : Fin n => xs[i.val]?.getD false

/-- A scalar parameter may be used as a size only after proving its domain.
    The fallback is unreachable in a certified product law. -/
def scalarLength (ξ : Env) (t : Expr .natural) : ℕ := (t.eval ξ).getD 0

theorem eval_scalarLength (ξ : Env) (t : Expr .natural) (h : t.Defined ξ) :
    t.eval ξ = some (scalarLength ξ t) := by
  obtain ⟨n, hn⟩ := h
  simp [scalarLength, hn]

theorem initial : Functions.castNZ.apply (some 0) = some 0 := by
  simp [Function1.apply, Functions.castNZ]

/-- Only open a tuple constructor once both inputs are present. Unfolding
the intermediate binds duplicates pending tests under each remaining field. -/
theorem consSome {α : Type} {n : ℕ} (x : α) (xs : Fin n → α) :
    Tensor.consValue (some x) (some xs) =
      some (Fin.cases (motive := fun _ : Fin (n+1) => α) x xs) := rfl

theorem fieldAt {xs : List Bool} {n : ℕ} (h : xs.length = n) (i : ℕ) (hi : i < n) :
    xs[i]? = some (fields n xs ⟨i,hi⟩) := by
  have hi' : i < xs.length := by omega
  simp [fields, List.getElem?_eq_getElem hi']

theorem or_false (x : Option Bool) : Value.or x (some false) = x := by
  rcases x with _|(_|_) <;> rfl

/-- Check all three cases of concatenating a singleton, including a read beyond the new end. -/
theorem appendLookup (xs : List Bool) (v : Bool) (x : ℕ) :
    (if x < xs.length + 1 then
      Value.or (Value.and (some (decide (x < xs.length))) (if x < xs.length then xs[x]? else none))
        (Value.and (some !decide (x < xs.length))
          (if
              ((if xs.length ≤ x then some (x - xs.length) else none).bind fun a =>
                  some (decide (a = 0))) =
                some true then
            (if xs.length ≤ x then some (x - xs.length) else none).bind fun a =>
              if h : a = 0 then some (Fin.cases (motive := fun _ : Fin 1 => Bool) v Fin.elim0 ⟨a, by omega⟩) else none
          else none))
    else none) = (xs ++ [v])[x]? := by
  rcases lt_trichotomy x xs.length with h|h|h
  · simp [h, List.getElem?_append_left h, show x < xs.length+1 by omega, Value.and, or_false]
  · subst x
    simp [List.getElem?_append, Value.or, Value.and]
  · have ge : (xs ++ [v]).length ≤ x := by simp; omega
    simp [show ¬x < xs.length+1 by omega, List.getElem?_eq_none ge]

#qsym_check_axioms appendLookup
#qsym_check_axioms fieldAt

/-- Expose total arithmetic when both arguments are available. This also
evaluates lengths in loop bounds and row lookups before checking a scan. -/
theorem addLength (i j : ℕ) : Functions.addN.apply (some i) (some j) = some (i+j) := by
  simp [Function2.apply, Functions.addN]

theorem mulLength (i j : ℕ) : Functions.mulN.apply (some i) (some j) = some (i*j) := by
  simp [Function2.apply, Functions.mulN]

theorem powLength (i j : ℕ) : Functions.powNN.apply (some i) (some j) = some (i^j) := by
  simp [Function2.apply, Functions.powNN]

theorem divLength (i j : ℕ) (h : j ≠ 0) :
    Functions.divN.apply (some i) (some j) = some (i / j) := by
  simp [Function2.apply, Functions.divN, h]
  rfl

#qsym_check_axioms divLength
#qsym_check_axioms eval_scalarLength
#qsym_check_axioms addLength
#qsym_check_axioms mulLength
#qsym_check_axioms powLength

macro "qsym_loop_evaluate" : tactic => `(tactic| (
  simp only [Readable.vector, eval_addZ, eval_mulZ, eval_addN, eval_mulN, Binding.Expr.evalDirect_eq,
    Binding.Expr.eval, Binding.Env.cons, Expr.eval]
  try qsym_uniform_eval
  try simp (disch := positivity) only [initial, addLength, mulLength, powLength, divLength]
))

macro "qsym_materialize_fields " h:ident : tactic => `(tactic| (
  simp (disch := decide) [fieldAt $h, consSome]
  funext i
  fin_cases i <;> first
  | rfl
  | simp (disch := omega) [fields, List.getElem?_eq_getElem] <;> rfl
))

macro "qsym_loop_transition" : tactic => `(tactic| (
  intro g xs h
  norm_num [state, row, Tensor.getValue, consSome, Tensor.pairValue, Tensor.nilValue,
    Functions.addN, Functions.addZ, Functions.castNZ, Functions.mulZ, Functions.ltZ,
    Functions.nonzeroZ, Function1.apply, Function2.apply, Value.not, Binding.conditionalValue,
    h, Value.add, Value.mul, Functions.subN, Functions.ltN, Functions.nonzeroN, appendLookup] <;>
    first
    | rfl
    | intro hn
      have hc := (Nat.cast_lt (α := ℤ)).mpr h
      norm_num at hc
      exact (not_lt.mpr hn hc).elim
    | qsym_materialize_fields h
))

macro "qsym_loop_product " n:term:max q:term:max p:term:max : tactic => `(tactic| (
  qsym_loop_evaluate
  first
  | refine forward_raw $n $q $p false true state row ?_ ?_
  | refine forward $n $q $p false true state row (by norm_num) ?_ ?_
  all_goals qsym_loop_transition
))

macro "qsym_loop_fields " n:term:max q:term:max p:term:max : tactic => `(tactic| (
  qsym_loop_evaluate
  first
  | refine forward_raw $n $q $p false true state (fields $n) ?_ ?_
  | refine forward $n $q $p false true state (fields $n) (by norm_num) ?_ ?_
  all_goals qsym_loop_transition
))

macro "qsym_row_projection" : tactic => `(tactic| (
  intro xs h
  simp [row, Tensor.getValue, consSome, Tensor.pairValue, Tensor.nilValue, massValue,
    integrate, Binding.conditionalValue, Value.nonzero, Value.not, BinaryWalk.point_bind]
  all_goals qsym_materialize_fields h
))

macro "qsym_loop_bind " n:term:max q:term:max p:term:max : tactic => `(tactic| (
  qsym_loop_evaluate
  first
  | refine forward_bind_raw $n $q $p false true state row (fields $n) ?_ ?_ ?_
  | refine forward_bind $n $q $p false true state row (fields $n) (by norm_num) ?_ ?_ ?_
  · qsym_loop_transition
  · qsym_loop_transition
  · qsym_row_projection
))

end QSym.Distribution.IndependentProduct

namespace QSym.Distribution.BinaryWalk
open QSym.Distribution.IndependentProduct

/-- The bound may originate in a checked expression even though the
transition weights are fixed constants. Preserve the success marker and
discharge the probability check once, independently of the bound. -/
theorem markedForward {ι : Type} (s m b : ℕ) (p : ℝ) (n : ℕ) (σ : ℕ → ℕ → ι)
    {F : Body ι (D ℕ)} {N : ℕ} {w : ℕ → ℝ} {v : ℕ → ℕ}
    (weights : ∀ t, moments s m b p n t = ∑ k ∈ Finset.range N, w k * t (v k))
    (hp : 0 ≤ p ∧ p ≤ 1)
    (finish : ∀ g x, (F g).bind (· (σ n x)) = some (.dirac (.dirac x)))
    (step : ∀ g i x, i < n → (F g).bind (· (σ i x)) = addValue
      (scaleValue (some (1-p)) (g (σ (i+1) (m*x))))
      (scaleValue (some p) (g (σ (i+1) (m*x+b))))) :
    Marked 0 ((Atomic.functionValue (some F)).bind (fun f => (some (σ 0 s)).bind f))
      (atoms N w v) := by
  have h : valid p n := Or.inr hp
  simpa only [if_pos h] using checkedForward s m b p n σ weights finish
    (by simpa only [if_pos hp] using step)

#qsym_check_axioms markedForward

macro "qsym_forward_finish" : tactic => `(tactic| (
    intro g x
    norm_num [Tensor.pairValue, Tensor.getValue, consSome, Tensor.nilValue,
        Functions.castNZ, Functions.ltZ, Function2.apply, Function1.apply, Binding.conditionalValue] <;> rfl
))

macro "qsym_forward_walk " s:term:max m:term:max b:term:max p:term:max n:term:max weights:term:max : tactic =>
  `(tactic| (
    qsym_loop_evaluate
    first
    | refine BinaryWalk.forward $s $m $b $p $n
        (fun i x => ((i : ℤ),Fin.cases (motive := fun _ : Fin 1 => ℕ) x (Fin.elim0 : Fin 0 → ℕ)))
        $weights ?_ ?_
    | refine markedForward $s $m $b $p $n
        (fun i x => ((i : ℤ),Fin.cases (motive := fun _ : Fin 1 => ℕ) x (Fin.elim0 : Fin 0 → ℕ)))
        $weights (by norm_num) ?_ ?_
    · qsym_forward_finish
    · intro g i x hi
      norm_num [Tensor.pairValue, Tensor.getValue, consSome, Tensor.nilValue,
        Functions.castNZ, Functions.ltZ, Functions.addZ, Functions.mulN, Functions.addN,
        Function1.apply, Function2.apply, Binding.conditionalValue, hi, Value.mul, Value.add, Nat.mul_comm, Nat.add_comm] <;>
        first
        | rfl
        | intro hn
          have hc := (Nat.cast_lt (α := ℤ)).mpr hi
          norm_num at hc
          exact (not_lt.mpr hn hc).elim
  ))

macro "qsym_checked_forward_walk " s:term:max m:term:max b:term:max p:term:max n:term:max weights:term:max : tactic =>
  `(tactic| (
    qsym_loop_evaluate
    refine BinaryWalk.checkedForward $s $m $b $p $n
      (fun i x => ((i : ℤ),Fin.cases (motive := fun _ : Fin 1 => ℕ) x (Fin.elim0 : Fin 0 → ℕ)))
      $weights ?_ ?_
    · qsym_forward_finish
    · intro g i x hi
      have hc := (Nat.cast_lt (α := ℤ)).mpr hi
      norm_num at hc
      by_cases hp : 0 ≤ $p ∧ $p ≤ 1
      · norm_num [Tensor.pairValue, Tensor.getValue, consSome, Tensor.nilValue,
          Functions.castNZ, Functions.ltZ, Functions.addZ, Functions.mulN, Functions.addN,
          Function1.apply, Function2.apply, Binding.conditionalValue, hi, hc, Value.mul, Value.add,
          Nat.add_comm, Nat.mul_comm, Value.le, Value.and, Value.nonzero, Value.not, Value.mask, massValue, integrate,
          bindValue, Distribution.bind, addValue, scaleValue, hp, hp.1, hp.2, sub_eq_add_neg] <;> rfl
      · by_cases hl : 0 ≤ $p <;>
          norm_num [Tensor.pairValue, Tensor.getValue, consSome, Tensor.nilValue,
            Functions.castNZ, Functions.ltZ, Function1.apply, Function2.apply, Binding.conditionalValue,
            hi, hc, Value.le, Value.and, Value.nonzero, Value.not, massValue, integrate, bindValue,
            Distribution.bind, zeroValue, hp, hl, show 0 ≤ $p → ¬ $p ≤ 1 from fun a b => hp ⟨a,b⟩] <;> rfl
  ))

end QSym.Distribution.BinaryWalk
