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

/-- A climb of the counter up to a bound `N`: below it the step calls the
recursion at the counter one up and the next accumulator, which may read the
counter, and from `N` on the base row is taken. Steps from `i` once more are
a step at `i` and then steps from `i+1`. -/
theorem shift_steps (W : ℕ → S → Option S) (T : ℕ → S → ℕ → Option S)
    (hT0 : ∀ i s, T i s 0 = some s) (hTs : ∀ i s j, T i s (j+1) = (T i s j).bind (W (i+j))) (j : ℕ) :
    ∀ i s, T i s (j+1) = (W i s).bind (fun w => T (i+1) w j) := by
  induction j with
  | zero => intro i s; rw [hTs, hT0]; simp [hT0]
  | succ j ih =>
    intro i s
    rw [hTs, ih, Option.bind_assoc]
    congr 1
    funext w
    rw [hTs, show i + (j+1) = i + 1 + j by omega]

theorem ascend_at (p : Recursion.Program α R R) (mk : ℕ → S → α) (cnt : α → ℕ) (hcnt : ∀ n s, cnt (mk n s) = n)
    (N : ℕ) (B : α → Option R) (W : ℕ → S → Option S) (T : ℕ → S → ℕ → Option S)
    (hb : ∀ g x, N ≤ cnt x → p.eval g x = B x)
    (hs : ∀ g i s, i < N → p.eval g (mk i s) = (W i s).bind (fun w => g (mk (i+1) w)))
    (hT0 : ∀ i s, T i s 0 = some s) (hTs : ∀ i s j, T i s (j+1) = (T i s j).bind (W (i+j))) (k : ℕ) :
    ∀ i s, i + k = N → FixedPoint.value p.functional (mk i s) = (T i s k).bind (fun w => B (mk N w)) := by
  induction k with
  | zero =>
    intro i s h
    rw [Recursion.value_unfold, hb _ _ (by rw [hcnt]; omega), hT0]
    simp only [Option.some_bind]
    rw [show i = N by omega]
  | succ k ih =>
    intro i s h
    rw [Recursion.value_unfold, hs _ i s (by omega), shift_steps W T hT0 hTs k i s, Option.bind_assoc]
    congr 1
    funext w
    exact ih (i+1) w (by omega)

/-- The value of a climb: the base row from `N` on, and below it the base
row at counter `N` and the accumulator that `N - i` steps reach. -/
theorem ascend (p : Recursion.Program α R R) (mk : ℕ → S → α) (cnt : α → ℕ) (acc : α → S)
    (hmk : ∀ x, mk (cnt x) (acc x) = x) (hcnt : ∀ n s, cnt (mk n s) = n)
    (N : ℕ) (B : α → Option R) (W : ℕ → S → Option S) (T : ℕ → S → ℕ → Option S)
    (hb : ∀ g x, N ≤ cnt x → p.eval g x = B x)
    (hs : ∀ g i s, i < N → p.eval g (mk i s) = (W i s).bind (fun w => g (mk (i+1) w)))
    (hT0 : ∀ i s, T i s 0 = some s) (hTs : ∀ i s j, T i s (j+1) = (T i s j).bind (W (i+j))) :
    FixedPoint.value p.functional = fun x =>
      if N ≤ cnt x then B x else (T (cnt x) (acc x) (N - cnt x)).bind (fun w => B (mk N w)) := by
  funext x
  by_cases h : N ≤ cnt x
  · rw [if_pos h, Recursion.value_unfold, hb _ x h]
  · rw [if_neg h]
    calc FixedPoint.value p.functional x = FixedPoint.value p.functional (mk (cnt x) (acc x)) := by rw [hmk x]
      _ = _ := ascend_at p mk cnt hcnt N B W T hb hs hT0 hTs (N - cnt x) (cnt x) (acc x) (by omega)

/-- The value of a climb whose bound may be undefined: undefined where it is,
and otherwise the value that `ascend` gives. -/
theorem climb (p : Recursion.Program α R R) (mk : ℕ → S → α) (cnt : α → ℕ) (acc : α → S)
    (hmk : ∀ x, mk (cnt x) (acc x) = x) (hcnt : ∀ n s, cnt (mk n s) = n)
    (oN : Option ℕ) (B : α → Option R) (W : ℕ → S → Option S) (T : ℕ → S → ℕ → Option S)
    (hn : oN = none → ∀ g x, p.eval g x = none)
    (hb : ∀ N, oN = some N → ∀ g x, N ≤ cnt x → p.eval g x = B x)
    (hs : ∀ N, oN = some N → ∀ g i s, i < N → p.eval g (mk i s) = (W i s).bind (fun w => g (mk (i+1) w)))
    (hT0 : ∀ i s, T i s 0 = some s) (hTs : ∀ i s j, T i s (j+1) = (T i s j).bind (W (i+j))) :
    FixedPoint.value p.functional = fun x =>
      oN.bind (fun N => if N ≤ cnt x then B x else (T (cnt x) (acc x) (N - cnt x)).bind (fun w => B (mk N w))) := by
  cases oN with
  | none =>
    funext x
    rw [Recursion.value_unfold, hn rfl]
    rfl
  | some N =>
    rw [ascend p mk cnt acc hmk hcnt N B W T (hb N rfl) (hs N rfl) hT0 hTs]
    rfl

/-- Where the test of a recursion is undefined, so is its row. -/
theorem select_none {R : Type} [Add R] [Zero R] (add : Option R → Option R → Option R) (ha : add=Value.add)
    {p : Option Bool} (x y : Option R) (hp : p=none) :
    add (Value.mask p x) (Value.mask (Value.not p) y) = none := by
  subst add; subst p; rfl

theorem select_rev_none {R : Type} [Add R] [Zero R] (add : Option R → Option R → Option R) (ha : add=Value.add)
    {p : Option Bool} (x y : Option R) (hp : p=none) :
    add (Value.mask (Value.not p) y) (Value.mask p x) = none := by
  subst add; subst p; rfl

/-- A countdown to a threshold `K`: up to `K` the base row is taken, above it
the step calls the recursion at the counter one down. From `K` on it is the
countdown to zero `q` on the counter less `K`, whose base row is the row at
`K` and whose step reads the counter `K` higher. -/
theorem threshold_at (p q : Recursion.Program α R R) (mk : ℕ → S → α) (K : ℕ) (B : S → Option R)
    (W : ℕ → S → Option S)
    (hb : ∀ g s, p.eval g (mk K s) = B s) (q0 : ∀ g s, q.eval g (mk 0 s) = B s)
    (hs : ∀ g n s, p.eval g (mk (n+K+1) s) = (W (n+K+1) s).bind (fun w => g (mk (n+K) w)))
    (qs : ∀ g n s, q.eval g (mk (n+1) s) = (W (n+1+K) s).bind (fun w => g (mk n w))) (n : ℕ) :
    ∀ s, FixedPoint.value p.functional (mk (n+K) s) = FixedPoint.value q.functional (mk n s) := by
  induction n with
  | zero =>
    intro s
    rw [Nat.zero_add, Recursion.value_unfold, hb, Recursion.value_unfold, q0]
  | succ n ih =>
    intro s
    rw [show n+1+K = n+K+1 by omega, Recursion.value_unfold, hs, Recursion.value_unfold, qs,
      show n+1+K = n+K+1 by omega]
    congr 1; funext w; exact ih w

theorem threshold (p q : Recursion.Program α R R) (mk : ℕ → S → α) (cnt : α → ℕ) (acc : α → S)
    (hmk : ∀ x, mk (cnt x) (acc x) = x) (hcnt : ∀ n s, cnt (mk n s) = n) (K : ℕ) (C : α → Option R)
    (W : ℕ → S → Option S)
    (hc : ∀ g x, cnt x ≤ K → p.eval g x = C x) (q0 : ∀ g s, q.eval g (mk 0 s) = C (mk K s))
    (hs : ∀ g n s, p.eval g (mk (n+K+1) s) = (W (n+K+1) s).bind (fun w => g (mk (n+K) w)))
    (qs : ∀ g n s, q.eval g (mk (n+1) s) = (W (n+1+K) s).bind (fun w => g (mk n w))) :
    FixedPoint.value p.functional = fun x =>
      if cnt x ≤ K then C x else FixedPoint.value q.functional (mk (cnt x - K) (acc x)) := by
  funext x
  by_cases h : cnt x ≤ K
  · rw [if_pos h, Recursion.value_unfold, hc _ x h]
  · rw [if_neg h]
    have hb : ∀ g s, p.eval g (mk K s) = C (mk K s) := fun g s => hc g (mk K s) (by rw [hcnt])
    calc FixedPoint.value p.functional x = FixedPoint.value p.functional (mk (cnt x) (acc x)) := by rw [hmk x]
      _ = FixedPoint.value p.functional (mk ((cnt x - K) + K) (acc x)) := by rw [Nat.sub_add_cancel (by omega)]
      _ = _ := threshold_at p q mk K (fun s => C (mk K s)) W hb q0 hs qs (cnt x - K) (acc x)

end Semantics

section StrictStep
variable {Γ : List Binding.Ty} {a b c : Binding.Ty}
    {ξ : Env} {ρ : Binding.Env Γ} {x : Binding.Expr Γ a} {y : Binding.Expr Γ b}
    {op : Option a.denote → Option b.denote → Option c.denote}

theorem binary_strict_left (h : ∀ v, op none v = none) (hx : x.eval ξ ρ = none) :
    (Binding.Expr.binary op x y).eval ξ ρ = none := by
  rw [Binding.Expr.eval, hx, h]

theorem binary_strict_right (h : ∀ u, op u none = none) (hy : y.eval ξ ρ = none) :
    (Binding.Expr.binary op x y).eval ξ ρ = none := by
  rw [Binding.Expr.eval, hy, h]

-- A match on the other operand can block reduction even for a literal
-- coefficient. Prove strictness of the operation on the selected side
-- before following that operand back to the missing accumulator.
syntax "qsym_strict_step" : tactic
macro_rules | `(tactic| qsym_strict_step) => `(tactic| (
  first
  | rfl
  | apply binary_strict_left
    · intro v; cases v <;> rfl
    qsym_strict_step
  | apply binary_strict_right
    · intro v; cases v <;> rfl
    qsym_strict_step
))

end StrictStep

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

theorem pair_counter (n : ℕ) (s : S) : (pairState n s).1 = n := rfl
theorem vector_counter (n s : ℕ) : vectorState n s ⟨0, Nat.zero_lt_two⟩ = n := rfl

/-- The call of the step of a climb at the counter one up. -/
theorem up_pair {R : Type} (g : ℕ × (Fin 1 → S) → Option R) (i : ℕ) (w : Option S) :
    (Tensor.pairValue (Functions.addN.apply (some i) (some 1)) (Tensor.consValue w Tensor.nilValue)).bind g =
      w.bind (fun w' => g (pairState (i+1) w')) := by
  cases w <;> simp [Tensor.pairValue, Tensor.consValue, Tensor.nilValue, Function2.apply, Functions.addN, pairState]

theorem up_vector {R : Type} (g : (Fin 2 → ℕ) → Option R) (i : ℕ) (w : Option ℕ) :
    (Tensor.consValue (Functions.addN.apply (some i) (some 1)) (Tensor.consValue w Tensor.nilValue)).bind g =
      w.bind (fun w' => g (vectorState (i+1) w')) := by
  cases w with
  | none => simp [Tensor.consValue]
  | some w => simp [Tensor.consValue, Tensor.nilValue, Function2.apply, Functions.addN]; rfl

/-- The value of a climb read through the test of its bound: undefined where
the bound is, the base row from the bound on, and below it the base row at the
state with counter `N` and the accumulator that the recursion on one index
reaches in `N - i` steps. -/
theorem climb_pair {R : Type} (oN : Option ℕ) (i : ℕ) (a : Option R) (B : ℕ × (Fin 1 → S) → Option R) (t : ℕ → Option S) :
    Binding.conditionalValue (Functions.leN.apply oN (some i)) a
      ((Tensor.pairValue oN (Tensor.consValue ((Functions.subN.apply oN (some i)).bind t) Tensor.nilValue)).bind B) =
      oN.bind (fun N => if N ≤ i then a else (t (N - i)).bind (fun w => B (pairState N w))) := by
  cases oN with
  | none => rfl
  | some N =>
    by_cases h : N ≤ i
    · simp [Binding.conditionalValue, Function2.apply, Functions.leN, h]
    · have hs : i ≤ N := by omega
      simp only [Binding.conditionalValue, Function2.apply, Functions.leN, Functions.subN, h, hs, Option.some_bind,
        decide_false, if_true, if_false, Bool.false_eq_true]
      cases t (N - i) <;> rfl

theorem climb_vector {R : Type} (oN : Option ℕ) (i : ℕ) (a : Option R) (B : (Fin 2 → ℕ) → Option R) (t : ℕ → Option ℕ) :
    Binding.conditionalValue (Functions.leN.apply oN (some i)) a
      ((Tensor.consValue oN (Tensor.consValue ((Functions.subN.apply oN (some i)).bind t) Tensor.nilValue)).bind B) =
      oN.bind (fun N => if N ≤ i then a else (t (N - i)).bind (fun w => B (vectorState N w))) := by
  cases oN with
  | none => rfl
  | some N =>
    by_cases h : N ≤ i
    · simp [Binding.conditionalValue, Function2.apply, Functions.leN, h]
    · have hs : i ≤ N := by omega
      simp only [Binding.conditionalValue, Function2.apply, Functions.leN, Functions.subN, h, hs, Option.some_bind,
        decide_false, if_true, if_false, Bool.false_eq_true]
      cases t (N - i) <;> rfl

/-- The value of a countdown to a threshold `K` read through the test of the
threshold: the base row up to `K`, and above it the countdown to zero at the
counter less `K`. -/
theorem threshold_pair {R : Type} (K i : ℕ) (s : S) (a : Option R) (G : ℕ × (Fin 1 → S) → Option R) :
    Binding.conditionalValue (Functions.leN.apply (some i) (some K)) a
      ((Tensor.pairValue (Functions.subN.apply (some i) (some K)) (Tensor.consValue (some s) Tensor.nilValue)).bind G) =
      if i ≤ K then a else G (pairState (i - K) s) := by
  by_cases h : i ≤ K
  · simp [Binding.conditionalValue, Function2.apply, Functions.leN, h]
  · have hs : K ≤ i := by omega
    simp only [Binding.conditionalValue, Function2.apply, Functions.leN, Functions.subN, h, hs, Option.some_bind,
      decide_false, if_true, if_false, Bool.false_eq_true]
    rfl

theorem threshold_vector {R : Type} (K i s : ℕ) (a : Option R) (G : (Fin 2 → ℕ) → Option R) :
    Binding.conditionalValue (Functions.leN.apply (some i) (some K)) a
      ((Tensor.consValue (Functions.subN.apply (some i) (some K)) (Tensor.consValue (some s) Tensor.nilValue)).bind G) =
      if i ≤ K then a else G (vectorState (i - K) s) := by
  by_cases h : i ≤ K
  · simp [Binding.conditionalValue, Function2.apply, Functions.leN, h]
  · have hs : K ≤ i := by omega
    simp only [Binding.conditionalValue, Function2.apply, Functions.leN, Functions.subN, h, hs, Option.some_bind,
      decide_false, if_true, if_false, Bool.false_eq_true]
    rfl

/-- The state of a countdown to zero at its start, read at the threshold. -/
theorem threshold_state_pair (K : ℕ) (s : S) :
    Tensor.pairValue (Functions.addN.apply (some 0) (some K)) (some (pairState 0 s).2) = some (pairState K s) := by
  simp [Function2.apply, Functions.addN, Tensor.pairValue, pairState]

theorem threshold_state_vector (K s : ℕ) :
    Tensor.consValue (Functions.addN.apply (some 0) (some K)) (Tensor.consValue (some s) Tensor.nilValue) =
      some (vectorState K s) := by
  simp only [Function2.apply, Functions.addN, Nat.zero_add, Tensor.consValue, Tensor.nilValue, Option.some_bind, Option.map_some',
    if_true]
  rfl

end States

/-- The tests of a threshold `K` of a countdown, up to it and above it: `c≤K`,
`c<K+1`, `K<c` and `K+1≤c`. -/
theorem le_up_to {i K : ℕ} (h : i ≤ K) : Functions.leN.apply (some i) (some K) = some true := by
  simp [Function2.apply, Functions.leN, h]

theorem le_above (n K : ℕ) : Functions.leN.apply (some (n+K+1)) (some K) = some false := by
  simp [Function2.apply, Functions.leN]; omega

theorem lt_up_to {i K : ℕ} (h : i ≤ K) : Functions.ltN.apply (some i) (some (K+1)) = some true := by
  simp [Function2.apply, Functions.ltN]; omega

theorem lt_above (n K : ℕ) : Functions.ltN.apply (some (n+K+1)) (some (K+1)) = some false := by
  simp [Function2.apply, Functions.ltN]

theorem gt_up_to {i K : ℕ} (h : i ≤ K) : Functions.ltN.apply (some K) (some i) = some false := by
  simp [Function2.apply, Functions.ltN]; omega

theorem gt_above (n K : ℕ) : Functions.ltN.apply (some K) (some (n+K+1)) = some true := by
  simp [Function2.apply, Functions.ltN]; omega

theorem ge_up_to {i K : ℕ} (h : i ≤ K) : Functions.leN.apply (some (K+1)) (some i) = some false := by
  simp [Function2.apply, Functions.leN]; omega

theorem ge_above (n K : ℕ) : Functions.leN.apply (some (K+1)) (some (n+K+1)) = some true := by
  simp [Function2.apply, Functions.leN]


/-- The tests of the bound of a climb, where it is defined and where not. -/
theorem le_bound {oN : Option ℕ} {N i : ℕ} (hN : oN = some N) (h : N ≤ i) : Functions.leN.apply oN (some i) = some true := by
  subst hN; simp [Function2.apply, Functions.leN, h]

theorem le_below {oN : Option ℕ} {N i : ℕ} (hN : oN = some N) (h : i < N) : Functions.leN.apply oN (some i) = some false := by
  subst hN; simp [Function2.apply, Functions.leN]; omega

theorem lt_bound {oN : Option ℕ} {N i : ℕ} (hN : oN = some N) (h : N ≤ i) : Functions.ltN.apply (some i) oN = some false := by
  subst hN; simp [Function2.apply, Functions.ltN]; omega

theorem lt_below {oN : Option ℕ} {N i : ℕ} (hN : oN = some N) (h : i < N) : Functions.ltN.apply (some i) oN = some true := by
  subst hN; simp [Function2.apply, Functions.ltN, h]

theorem le_none {oN : Option ℕ} (o : Option ℕ) (h : oN = none) : Functions.leN.apply oN o = none := by
  subst h; rfl

theorem lt_none {oN : Option ℕ} (o : Option ℕ) (h : oN = none) : Functions.ltN.apply o oN = none := by
  subst h; cases o <;> rfl

/-- The counter `i + (j+1) - 1` at the step `j+1` of the recursion on one index. -/
theorem counter_step (i j : ℕ) : Functions.addN.apply (some i) (Functions.subN.apply (some (j+1)) (some 1)) = some (i+j) := by
  simp [Function2.apply, Functions.addN, Functions.subN]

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

/-- The update of the accumulator of a climb, which reads the counter too:
both are expressions of the context it is moved to. -/
def head2Subst {s t : Binding.Ty} (e : Binding.Expr Δ s) (c : Binding.Expr Δ t)
    (w : {a : Binding.Ty} → Binding.Var Γ a → Binding.Var Δ a) : Binding.Substitution (s :: t :: Γ) Δ
  | _, .here => e
  | _, .there .here => c
  | _, .there (.there v) => .var (w v)

theorem head2_moved {s t τ : Binding.Ty} (u : Binding.Expr (s :: t :: Γ) τ) (e : Binding.Expr Δ s) (c : Binding.Expr Δ t)
    (w : {a : Binding.Ty} → Binding.Var Γ a → Binding.Var Δ a) (ξ : QSym.Env) (ρ : Binding.Env Δ) :
    (u.subst (head2Subst e c w)).eval ξ ρ =
      u.eval ξ (Binding.Env.cons (e.eval ξ ρ) (Binding.Env.cons (c.eval ξ ρ) (fun v => ρ (w v)))) := by
  rw [Binding.Expr.eval_subst]
  congr 1
  funext τ v
  cases v with
  | here => rfl
  | there v => cases v with
    | here => rfl
    | there v => rfl

/-- Past the index, the recursive function, the start and the counter of
the recursion on one index of a climb. -/
def skip4 {b c d e a : Binding.Ty} (v : Binding.Var Γ a) : Binding.Var (b :: c :: d :: e :: Γ) a := .there (.there (.there (.there v)))

/-- Past the state and the recursive function of a recursion. -/
def skip2 {b c a : Binding.Ty} (v : Binding.Var Γ a) : Binding.Var (b :: c :: Γ) a := .there (.there v)

/-- Past the index, the recursive function and the start of the recursion on
one index. -/
def skip3 {b c d a : Binding.Ty} (v : Binding.Var Γ a) : Binding.Var (b :: c :: d :: Γ) a := .there (.there (.there v))

end Moves

section Affine
variable {α S R : Type} [CommSemiring S]

/-- A countdown whose update is affine in the accumulator, with coefficients
that read the counter: `f(0, s) = B(s)` and `f(n+1, s) = f(n, a(n+1)·s+b(n+1))`.
Its value at `(n, s)` is the base row at `A(n)·s+D(n)`, for the product
`A(n) = A(n-1)·a(n)` from `A(0) = 1` and the sum `D(n) = D(n-1)+A(n-1)·b(n)`
from `D(0) = 0`, which recursions on one index count up to. -/
theorem countdown_at (p : Recursion.Program α R R) (mk : ℕ → S → α) (add mul : Option S → Option S → Option S)
    (ha : add = Value.add) (hm : mul = Value.mul) (B : S → Option R) (W : ℕ → S → Option S)
    (a b A D : ℕ → Option S)
    (h0 : ∀ g s, p.eval g (mk 0 s) = B s)
    (hs : ∀ g n s, p.eval g (mk (n+1) s) = (W (n+1) s).bind (fun w => g (mk n w)))
    (hW : ∀ k s, W k s = add (mul (a k) (some s)) (b k))
    (hA0 : A 0 = some 1) (hAs : ∀ n, A (n+1) = mul (A n) (a (n+1)))
    (hD0 : D 0 = some 0) (hDs : ∀ n, D (n+1) = add (D n) (mul (A n) (b (n+1)))) (n : ℕ) :
    ∀ s, FixedPoint.value p.functional (mk n s) = (add (mul (A n) (some s)) (D n)).bind B := by
  subst ha hm
  induction n with
  | zero =>
    intro s
    rw [Recursion.value_unfold, h0, hA0, hD0]
    simp [Value.add, Value.mul]
  | succ n ih =>
    intro s
    rw [Recursion.value_unfold, hs, hW, hAs, hDs]
    have h : (fun w => FixedPoint.value p.functional (mk n w)) = fun w => (Value.add (Value.mul (A n) (some w)) (D n)).bind B :=
      funext ih
    rw [h]
    cases a (n+1) <;> cases b (n+1) <;> cases A n <;> cases D n <;> simp [Value.add, Value.mul]
    congr 1
    ring

theorem countdown (p : Recursion.Program α R R) (mk : ℕ → S → α) (cnt : α → ℕ) (acc : α → S)
    (hmk : ∀ x, mk (cnt x) (acc x) = x) (add mul : Option S → Option S → Option S)
    (ha : add = Value.add) (hm : mul = Value.mul) (B : S → Option R) (W : ℕ → S → Option S)
    (a b A D : ℕ → Option S)
    (h0 : ∀ g s, p.eval g (mk 0 s) = B s)
    (hs : ∀ g n s, p.eval g (mk (n+1) s) = (W (n+1) s).bind (fun w => g (mk n w)))
    (hW : ∀ k s, W k s = add (mul (a k) (some s)) (b k))
    (hA0 : A 0 = some 1) (hAs : ∀ n, A (n+1) = mul (A n) (a (n+1)))
    (hD0 : D 0 = some 0) (hDs : ∀ n, D (n+1) = add (D n) (mul (A n) (b (n+1)))) :
    FixedPoint.value p.functional = fun x => (add (mul (A (cnt x)) (some (acc x))) (D (cnt x))).bind B := by
  funext x
  calc FixedPoint.value p.functional x = FixedPoint.value p.functional (mk (cnt x) (acc x)) := by rw [hmk x]
    _ = _ := countdown_at p mk add mul ha hm B W a b A D h0 hs hW hA0 hAs hD0 hDs (cnt x) (acc x)

/-- The affine form of an update in its accumulator `s`, term by term. -/
theorem affine_read (add mul : Option S → Option S → Option S) (ha : add = Value.add) (hm : mul = Value.mul)
    (one zero : Option S) (h1 : one = some 1) (h0 : zero = some 0) (s : S) :
    some s = add (mul one (some s)) zero := by
  subst ha hm h1 h0; simp [Value.add, Value.mul]

theorem affine_const (add mul : Option S → Option S → Option S) (ha : add = Value.add) (hm : mul = Value.mul)
    (zero : Option S) (h0 : zero = some 0) (s : S) (e : Option S) :
    e = add (mul zero (some s)) e := by
  subst ha hm h0; cases e <;> simp [Value.add, Value.mul]

theorem affine_add (add mul : Option S → Option S → Option S) (ha : add = Value.add) (hm : mul = Value.mul)
    {s : S} {u v a b c d : Option S}
    (hu : u = add (mul a (some s)) b) (hv : v = add (mul c (some s)) d) :
    add u v = add (mul (add a c) (some s)) (add b d) := by
  subst ha hm hu hv
  cases a <;> cases b <;> cases c <;> cases d <;> simp [Value.add, Value.mul]
  ring

theorem affine_mul_left (add mul : Option S → Option S → Option S) (ha : add = Value.add) (hm : mul = Value.mul)
    {s : S} {u a b : Option S} (e : Option S) (hu : u = add (mul a (some s)) b) :
    mul e u = add (mul (mul e a) (some s)) (mul e b) := by
  subst ha hm hu
  cases e <;> cases a <;> cases b <;> simp [Value.add, Value.mul]
  ring

theorem affine_mul_right (add mul : Option S → Option S → Option S) (ha : add = Value.add) (hm : mul = Value.mul)
    {s : S} {u a b : Option S} (e : Option S) (hu : u = add (mul a (some s)) b) :
    mul u e = add (mul (mul a e) (some s)) (mul b e) := by
  subst ha hm hu
  cases e <;> cases a <;> cases b <;> simp [Value.add, Value.mul]
  ring

theorem affine_mask (add mul : Option S → Option S → Option S) (ha : add = Value.add) (hm : mul = Value.mul)
    {s : S} {u a b : Option S} (q : Option Bool) (hu : u = add (mul a (some s)) b) :
    Value.mask q u = add (mul (Value.mask q a) (some s)) (Value.mask q b) := by
  subst ha hm hu
  cases q with
  | none => simp [Value.mask, Value.add]
  | some q => cases q <;> cases a <;> cases b <;> simp [Value.mask, Value.add, Value.mul]

end Affine

/-- A state of a counter and several accumulators, as a pair. -/
theorem call_prod {S R : Type} (g : ℕ × S → Option R) (n : ℕ) (w : Option S) :
    (Tensor.pairValue (Functions.subN.apply (some (n+1)) (some 1)) w).bind g = w.bind (fun w' => g (n, w')) := by
  cases w <;> simp [Tensor.pairValue, Function2.apply, Functions.subN]

theorem read_prod {S R : Type} (B : ℕ × S → Option R) (t : Option S) :
    (Tensor.pairValue (some 0) t).bind B = t.bind (fun w => B (0, w)) := by
  cases t <;> rfl

/-- A choice by a test with a known value. -/
theorem cond_select {α : Type} {p : Option Bool} (b : Bool) (x y : Option α) (hp : p = some b) :
    Binding.conditionalValue p x y = if b then x else y := by
  subst hp; cases b <;> rfl

/-- The steps of a climb counted from its first update: the start, and then
the values of the recursion on one index whose base is the first update. -/
def shiftStart {S : Type} (s : S) (h : ℕ → Option S) : ℕ → Option S
  | 0 => some s
  | j+1 => h j

theorem shifted_steps {S : Type} (W : ℕ → S → Option S) (H : ℕ → S → ℕ → Option S)
    (hH0 : ∀ i s, H i s 0 = W i s) (hHs : ∀ i s j, H i s (j+1) = (H i s j).bind (W (i+(j+1)))) :
    ∀ i s j, shiftStart s (H i s) (j+1) = (shiftStart s (H i s) j).bind (W (i+j)) := by
  intro i s j
  cases j with
  | zero => simp [shiftStart, hH0]
  | succ j => simp only [shiftStart]; rw [hHs]

theorem add_some (i k : ℕ) : Functions.addN.apply (some i) (some k) = some (i+k) := by
  simp [Function2.apply, Functions.addN]

theorem climb_pair_from {S R : Type} (oN : Option ℕ) (i : ℕ) (a : Option R) (B : ℕ × (Fin 1 → S) → Option R) (s : S) (h : ℕ → Option S) :
    Binding.conditionalValue (Functions.leN.apply oN (some i)) a
      ((Tensor.pairValue oN (Tensor.consValue ((Functions.subN.apply (Functions.subN.apply oN (some i)) (some 1)).bind h) Tensor.nilValue)).bind B) =
      oN.bind (fun N => if N ≤ i then a else (shiftStart s h (N - i)).bind (fun w => B (pairState N w))) := by
  cases oN with
  | none => rfl
  | some N =>
    by_cases hle : N ≤ i
    · simp [Binding.conditionalValue, Function2.apply, Functions.leN, hle]
    · obtain ⟨d, hd⟩ : ∃ d, N - i = d + 1 := ⟨N - i - 1, by omega⟩
      have hs : i ≤ N := by omega
      simp only [Binding.conditionalValue, Function2.apply, Functions.leN, Functions.subN, hle, hs, Option.some_bind,
        decide_false, if_true, if_false, Bool.false_eq_true, hd, shiftStart, Nat.add_sub_cancel, Nat.le_add_left]
      cases h d <;> rfl

theorem climb_vector_from {R : Type} (oN : Option ℕ) (i : ℕ) (a : Option R) (B : (Fin 2 → ℕ) → Option R) (s : ℕ) (h : ℕ → Option ℕ) :
    Binding.conditionalValue (Functions.leN.apply oN (some i)) a
      ((Tensor.consValue oN (Tensor.consValue ((Functions.subN.apply (Functions.subN.apply oN (some i)) (some 1)).bind h) Tensor.nilValue)).bind B) =
      oN.bind (fun N => if N ≤ i then a else (shiftStart s h (N - i)).bind (fun w => B (vectorState N w))) := by
  cases oN with
  | none => rfl
  | some N =>
    by_cases hle : N ≤ i
    · simp [Binding.conditionalValue, Function2.apply, Functions.leN, hle]
    · obtain ⟨d, hd⟩ : ∃ d, N - i = d + 1 := ⟨N - i - 1, by omega⟩
      have hs : i ≤ N := by omega
      simp only [Binding.conditionalValue, Function2.apply, Functions.leN, Functions.subN, hle, hs, Option.some_bind,
        decide_false, if_true, if_false, Bool.false_eq_true, hd, shiftStart, Nat.add_sub_cancel, Nat.le_add_left]
      cases h d <;> rfl

/-- An application of a function and an argument that are defined. -/
theorem app_some {Γ : List Binding.Ty} {a b : Binding.Ty} (f : Binding.Expr Γ (.arrow a b)) (x : Binding.Expr Γ a)
    (ξ : QSym.Env) (ρ : Binding.Env Γ) {fv : a.denote → Option b.denote} {xv : a.denote}
    (hf : f.eval ξ ρ = some fv) (hx : x.eval ξ ρ = some xv) : (Binding.Expr.app f x).eval ξ ρ = fv xv := by
  simp [Binding.Expr.eval, hf, hx]

/-- A coefficient of the update, which reads the counter and not the
accumulator, in the context of the sum, past its function and the product. -/
def base2Subst {Γ : List Binding.Ty} {s g h : Binding.Ty} : Binding.Substitution (s :: Γ) (s :: g :: h :: Γ)
  | _, .here => .var .here
  | _, .there v => .var (.there (.there (.there v)))

theorem base2_moved {Γ : List Binding.Ty} {s g h τ : Binding.Ty} (e : Binding.Expr (s :: Γ) τ) (ξ : QSym.Env)
    (x : Option s.denote) (gv : Option g.denote) (hv : Option h.denote) (ρ : Binding.Env Γ) :
    (e.subst base2Subst).eval ξ (Binding.Env.cons x (Binding.Env.cons gv (Binding.Env.cons hv ρ))) =
      e.eval ξ (Binding.Env.cons x ρ) := by
  rw [Binding.Expr.eval_subst]
  congr 1
  funext τ v
  cases v with
  | here => rfl
  | there v => rfl

/-- The rational zero. -/
theorem zeroQ : some ((0) / (1) : ℚ) = some (0 : ℚ) := by simp

#qsym_check_axioms solve
#qsym_check_axioms countdown
#qsym_check_axioms affine_read
#qsym_check_axioms affine_const
#qsym_check_axioms affine_add
#qsym_check_axioms affine_mul_left
#qsym_check_axioms affine_mul_right
#qsym_check_axioms affine_mask
#qsym_check_axioms app_some
#qsym_check_axioms base2_moved
#qsym_check_axioms zeroQ
#qsym_check_axioms call_prod
#qsym_check_axioms read_prod
#qsym_check_axioms cond_select
#qsym_check_axioms threshold
#qsym_check_axioms threshold_pair
#qsym_check_axioms threshold_vector
#qsym_check_axioms threshold_state_pair
#qsym_check_axioms threshold_state_vector
#qsym_check_axioms le_up_to
#qsym_check_axioms le_above
#qsym_check_axioms lt_up_to
#qsym_check_axioms lt_above
#qsym_check_axioms gt_up_to
#qsym_check_axioms gt_above
#qsym_check_axioms ge_up_to
#qsym_check_axioms ge_above
#qsym_check_axioms shifted_steps
#qsym_check_axioms add_some
#qsym_check_axioms climb_pair_from
#qsym_check_axioms climb_vector_from
#qsym_check_axioms ascend
#qsym_check_axioms climb
#qsym_check_axioms select_none
#qsym_check_axioms select_rev_none
#qsym_check_axioms le_none
#qsym_check_axioms lt_none
#qsym_check_axioms pair_counter
#qsym_check_axioms vector_counter
#qsym_check_axioms up_pair
#qsym_check_axioms up_vector
#qsym_check_axioms climb_pair
#qsym_check_axioms climb_vector
#qsym_check_axioms le_bound
#qsym_check_axioms le_below
#qsym_check_axioms lt_bound
#qsym_check_axioms lt_below
#qsym_check_axioms counter_step
#qsym_check_axioms head2_moved
#qsym_check_axioms strict_bind
#qsym_check_axioms binary_strict_left
#qsym_check_axioms binary_strict_right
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
