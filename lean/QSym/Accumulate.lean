import QSym.RecursionPeel
import QSym.Tensor
import QSym.AxiomCheck

/-!
Tail recursions on a counter and an accumulator: `f(0, s) = B(s)` and
`f(n+1, s) = f(n, W(s))`, where the step `W` does not read the counter. The
value at `(n, s)` is the base at the accumulator after `n` steps of `W` from
`s`, which the recursion `T(0) = s`, `T(m+1) = W(T(m))` on one index counts
up to: `f(n, s) = B(T(n))`. The state is read through a constructor from the
counter and the accumulator, which every state is made by.
-/

set_option linter.unusedSectionVars false
namespace QSym.Accumulate
open QSym

section Semantics
variable {α S R : Type}

/-- Iterating `W` from `W s` is iterating it from `s` once more. -/
theorem iterate_comm (W : S → Option S) (T : S → ℕ → Option S)
    (hT0 : ∀ s, T s 0 = some s) (hTs : ∀ s m, T s (m+1) = (T s m).bind W) (n : ℕ) :
    ∀ s, (W s).bind (fun w => T w n) = (T s n).bind W := by
  induction n with
  | zero => intro s; simp [hT0]
  | succ n ih =>
    intro s
    simp only [hTs]
    rw [← Option.bind_assoc, ih]

theorem solve_at (p : Recursion.Program α R R) (mk : ℕ → S → α) (B : S → Option R) (W : S → Option S)
    (T : S → ℕ → Option S)
    (h0 : ∀ g s, p.eval g (mk 0 s) = B s)
    (hs : ∀ g n s, p.eval g (mk (n+1) s) = (W s).bind (fun w => g (mk n w)))
    (hT0 : ∀ s, T s 0 = some s) (hTs : ∀ s m, T s (m+1) = (T s m).bind W) (n : ℕ) :
    ∀ s, FixedPoint.value p.functional (mk n s) = (T s n).bind B := by
  induction n with
  | zero => intro s; rw [Recursion.value_unfold, h0, hT0]; rfl
  | succ n ih =>
    intro s
    rw [Recursion.value_unfold, hs]
    have h : (fun w => FixedPoint.value p.functional (mk n w)) = fun w => (T w n).bind B := funext ih
    rw [h, ← Option.bind_assoc, iterate_comm W T hT0 hTs n s, hTs]

/-- The recursion is the base at the accumulator that the recursion on one
index reaches from it in as many steps as the counter. -/
theorem solve (p : Recursion.Program α R R) (mk : ℕ → S → α) (cnt : α → ℕ) (acc : α → S)
    (hmk : ∀ x, mk (cnt x) (acc x) = x) (B : S → Option R) (W : S → Option S) (T : S → ℕ → Option S)
    (h0 : ∀ g s, p.eval g (mk 0 s) = B s)
    (hs : ∀ g n s, p.eval g (mk (n+1) s) = (W s).bind (fun w => g (mk n w)))
    (hT0 : ∀ s, T s 0 = some s) (hTs : ∀ s m, T s (m+1) = (T s m).bind W) :
    FixedPoint.value p.functional = fun x => (T (acc x) (cnt x)).bind B := by
  funext x
  calc FixedPoint.value p.functional x = FixedPoint.value p.functional (mk (cnt x) (acc x)) := by rw [hmk x]
    _ = (T (acc x) (cnt x)).bind B := solve_at p mk B W T h0 hs hT0 hTs (cnt x) (acc x)

/-- A step that is undefined where its operand is reads it through a bind. -/
theorem strict_bind (f : Option S → Option S) (h : f none = none) (o : Option S) :
    f o = o.bind (fun s => f (some s)) := by
  cases o with
  | none => exact h
  | some s => rfl

end Semantics

section States
variable {S : Type}

/-- A counter and an accumulator in `ℕ × S`, as a pair with a vector of one. -/
def pairState (n : ℕ) (s : S) : ℕ × (Fin 1 → S) := (n, Fin.cases s Fin.elim0)

theorem pair_state (x : ℕ × (Fin 1 → S)) : pairState x.1 (x.2 ⟨0, Nat.zero_lt_one⟩) = x := by
  obtain ⟨n, v⟩ := x
  simp only [pairState, Prod.mk.injEq, true_and]
  funext i
  refine Fin.cases ?_ (fun j => Fin.elim0 j) i
  rfl

/-- The same in `ℕ²`, as a vector of two. -/
def vectorState (n s : ℕ) : Fin 2 → ℕ := Fin.cases n (Fin.cases s Fin.elim0)

theorem vector_state (x : Fin 2 → ℕ) : vectorState (x ⟨0, Nat.zero_lt_two⟩) (x ⟨1, Nat.one_lt_two⟩) = x := by
  funext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => Fin.elim0 k) j) i <;> rfl

/-- The call of the step at the counter one down and the next accumulator,
in either state. -/
theorem call_pair {R : Type} (g : ℕ × (Fin 1 → S) → Option R) (n : ℕ) (w : Option S) :
    (Tensor.pairValue (Functions.subN.apply (some (n+1)) (some 1)) (Tensor.consValue w Tensor.nilValue)).bind g =
      w.bind (fun w' => g (pairState n w')) := by
  cases w <;> simp [Tensor.pairValue, Tensor.consValue, Tensor.nilValue, Function2.apply, Functions.subN, pairState]

theorem call_vector {R : Type} (g : (Fin 2 → ℕ) → Option R) (n : ℕ) (w : Option ℕ) :
    (Tensor.consValue (Functions.subN.apply (some (n+1)) (some 1)) (Tensor.consValue w Tensor.nilValue)).bind g =
      w.bind (fun w' => g (vectorState n w')) := by
  cases w with
  | none => simp [Tensor.consValue]
  | some w => simp [Tensor.consValue, Tensor.nilValue, Function2.apply, Functions.subN]; rfl

/-- The base row at the state with counter zero and the accumulator that the
recursion on one index reaches. -/
theorem read_pair {R : Type} (B : ℕ × (Fin 1 → S) → Option R) (t : Option S) :
    (Tensor.pairValue (some 0) (Tensor.consValue t Tensor.nilValue)).bind B = t.bind (fun w => B (pairState 0 w)) := by
  cases t <;> rfl

theorem read_vector {R : Type} (B : (Fin 2 → ℕ) → Option R) (t : Option ℕ) :
    (Tensor.consValue (some 0) (Tensor.consValue t Tensor.nilValue)).bind B = t.bind (fun w => B (vectorState 0 w)) := by
  cases t <;> rfl

end States

/-- The value at the predecessor of a successor. -/
theorem sub_one {S : Type} (g : ℕ → Option S) (m : ℕ) : (Functions.subN.apply (some (m+1)) (some 1)).bind g = g m := by
  simp [Function2.apply, Functions.subN]

/-- At counter zero the base test holds, and above it the step is taken. -/
theorem zero_test : Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply (some 0))) = some true := by
  simp [Function1.apply, Functions.nonzeroZ, Functions.castNZ, Value.not]

theorem nonzero_zero : Functions.nonzeroZ.apply (Functions.castNZ.apply (some 0)) = some false := by
  simp [Function1.apply, Functions.nonzeroZ, Functions.castNZ]

theorem nonzero_step (n : ℕ) : Functions.nonzeroZ.apply (Functions.castNZ.apply (some (n+1))) = some true := by
  simp [Function1.apply, Functions.nonzeroZ, Functions.castNZ]
  omega

theorem step_test (n : ℕ) : Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply (some (n+1)))) = some false := by
  simp [Function1.apply, Functions.nonzeroZ, Functions.castNZ, Value.not]
  omega

section Moves
variable {Γ Δ : List Binding.Ty}

/-- The base row of the recursion, which reads the state and not the
recursive function, in the context of the state alone. -/
def baseSubst {s g : Binding.Ty} : Binding.Substitution (s :: Γ) (s :: g :: Γ)
  | _, .here => .var .here
  | _, .there v => .var (.there (.there v))

theorem base_moved {s g τ : Binding.Ty} (e : Binding.Expr (s :: Γ) τ) (ξ : QSym.Env)
    (x : Option s.denote) (gv : Option g.denote) (ρ : Binding.Env Γ) :
    (e.subst baseSubst).eval ξ (Binding.Env.cons x (Binding.Env.cons gv ρ)) =
      e.eval ξ (Binding.Env.cons x ρ) := by
  rw [Binding.Expr.eval_subst]
  congr 1
  funext τ v
  cases v with
  | here => rfl
  | there v => rfl

/-- The update of the accumulator, read at another value of it: the
accumulator is the expression `e`, and the other variables are those of the
context it is moved to, past the binders `w` skips. -/
def headSubst {s : Binding.Ty} (e : Binding.Expr Δ s) (w : {a : Binding.Ty} → Binding.Var Γ a → Binding.Var Δ a) :
    Binding.Substitution (s :: Γ) Δ
  | _, .here => e
  | _, .there v => .var (w v)

theorem head_moved {s τ : Binding.Ty} (u : Binding.Expr (s :: Γ) τ) (e : Binding.Expr Δ s)
    (w : {a : Binding.Ty} → Binding.Var Γ a → Binding.Var Δ a) (ξ : QSym.Env) (ρ : Binding.Env Δ) :
    (u.subst (headSubst e w)).eval ξ ρ = u.eval ξ (Binding.Env.cons (e.eval ξ ρ) (fun v => ρ (w v))) := by
  rw [Binding.Expr.eval_subst]
  congr 1
  funext τ v
  cases v with
  | here => rfl
  | there v => rfl

/-- Past the state and the recursive function of a recursion. -/
def skip2 {b c a : Binding.Ty} (v : Binding.Var Γ a) : Binding.Var (b :: c :: Γ) a := .there (.there v)

/-- Past the index, the recursive function and the start of the recursion on
one index. -/
def skip3 {b c d a : Binding.Ty} (v : Binding.Var Γ a) : Binding.Var (b :: c :: d :: Γ) a := .there (.there (.there v))

end Moves

#qsym_check_axioms solve
#qsym_check_axioms strict_bind
#qsym_check_axioms pair_state
#qsym_check_axioms vector_state
#qsym_check_axioms base_moved
#qsym_check_axioms head_moved
#qsym_check_axioms call_pair
#qsym_check_axioms call_vector
#qsym_check_axioms read_pair
#qsym_check_axioms read_vector
#qsym_check_axioms zero_test
#qsym_check_axioms sub_one
#qsym_check_axioms step_test
#qsym_check_axioms nonzero_zero
#qsym_check_axioms nonzero_step

end QSym.Accumulate
