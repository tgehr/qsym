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

/-- The order-normalized variant when the conjunction has discharged
the domain guard on the old lookup. -/
theorem appendReduced (xs : List Bool) (v : Bool) (x : ℕ) :
    (if x < xs.length + 1 then
      Value.or (Value.and (some (decide (x < xs.length))) xs[x]?)
        (Value.and (some (decide (xs.length ≤ x)))
          (if
              ((if xs.length ≤ x then some (x - xs.length) else none).bind fun a =>
                  some (decide (a = 0))) =
                some true then
            (if xs.length ≤ x then some (x - xs.length) else none).bind fun a =>
              if h : a = 0 then some (Fin.cases (motive := fun _ : Fin 1 => Bool) v Fin.elim0 ⟨a, by omega⟩) else none
          else none))
    else none) = (xs ++ [v])[x]? := by
  rw [← appendLookup]
  by_cases h : x < xs.length
  · simp [h, not_le.mpr h]
  · simp [h, not_lt.mp h, Value.and]

#qsym_check_axioms appendReduced
#qsym_check_axioms appendLookup
#qsym_check_axioms fieldAt

#qsym_check_axioms eval_scalarLength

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
    h, Value.add, Value.mul, Functions.subN, Functions.ltN, Functions.leN, Functions.nonzeroN, appendLookup, appendReduced] <;>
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
