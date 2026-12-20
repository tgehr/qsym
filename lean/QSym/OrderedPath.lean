import QSym.Readable
import QSym.BindingIndependent
import QSym.AxiomCheck

/-!
A ranked kernel is a finite ordered product of transition operators.
The identity below preserves the complete distribution value, including
partial inputs, missing outputs and the presentation of its measures.
It can therefore be used under arbitrary surrounding operators.
-/
noncomputable section
namespace QSym.Distribution.OrderedPath

variable {κ β α δ : Type}

abbrev Body (κ β α : Type) :=
  (κ × β → Option (D α)) → Option (κ × β → Option (D α))

/-- Start with the stopping row and prepend one transition for each
remaining time index. Continuations see only the carried state, because
the preceding rank is already fixed by the product index. -/
def product (F : Body κ β α) (rank : ℕ → κ) (n : ℕ) : β → Option (D α) :=
  Nat.rec (motive := fun _ => β → Option (D α))
    (fun x => (F (fun _ => none)).bind (· (rank 0, x)))
    (fun i prev x => (F (fun y => prev y.2)).bind (· (rank (i+1), x))) n

/-- At rank zero the continuation is ignored. At rank `i+1` the
transition can only read the preceding rank, with arbitrary carried state.
Ranks above `n` need satisfy no condition. -/
structure Ranked (F : Body κ β α) (rank : ℕ → κ) (n : ℕ) : Prop where
  stop : ∀ g x, (F g).bind (· (rank 0, x)) =
    (F (fun _ => none)).bind (· (rank 0, x))
  step : ∀ i, i < n → ∀ x g h, (∀ y, g (rank i, y) = h (rank i, y)) →
    (F g).bind (· (rank (i+1), x)) = (F h).bind (· (rank (i+1), x))

variable {F : Body κ β α} {rank : ℕ → κ} {n : ℕ}

/-- The choice of initial approximant becomes irrelevant after crossing
the stopping row. Use this for both zero and undefined initial values. -/
theorem Ranked.stable (h : Ranked F rank n)
    (s : ℕ → κ × β → Option (D α))
    (hs : ∀ j t, s (j+1) t = (F (s j)).bind (· t))
    (i : ℕ) (hi : i ≤ n) (x : β) (j : ℕ) (hj : i < j) :
    s j (rank i, x) = product F rank i x := by
  induction i generalizing x j with
  | zero =>
    cases j with
    | zero => omega
    | succ j => rw [hs]; exact h.stop _ _
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [hs]
      exact h.step i hi x (s j) (fun y => product F rank i y.2)
        (fun y => ih (by omega) y j (by omega))

/-- At a missing result the fallback to the atomic limit must also fail.
A missing approximant in its chain suffices. -/
private theorem result_of_stable (F : Body κ β α) (x : κ × β) (N : ℕ)
    (v : Option (D α))
    (hs : ∀ j, N ≤ j → Recursion.iterate F j x = v)
    (hs₀ : Atomic.iterateKernel (fun k y => (F k).bind (· y)) N x = v) :
    (Atomic.functionValue (some F)).bind (· x) = v := by
  change (Recursion.settle (fun j => Recursion.iterate F j x)).orElse
    (fun _ => Atomic.kernelValueAt (fun k y => (F k).bind (· y)) x) = v
  cases v with
  | some d => rw [Recursion.settle_eq_some N hs]; rfl
  | none =>
    rw [Recursion.settle_eq_none]
    · exact Atomic.limitValue_missing (v := fun j =>
        Atomic.iterateKernel (fun k y => (F k).bind (· y)) j x) hs₀
    · rintro ⟨d, m, hm⟩
      exact Option.noConfusion ((hs (max m N) (le_max_right _ _)).symm.trans
        (hm (max m N) (le_max_left _ _)))

/-- Exact equality, including when the finite product is undefined. -/
theorem Ranked.exact (h : Ranked F rank n) (x : β) :
    (Atomic.functionValue (some F)).bind (· (rank n, x)) = product F rank n x :=
  result_of_stable F _ (n+1) _
    (fun j hj => h.stable (Recursion.iterate F) (fun _ _ => rfl) n le_rfl x j hj)
    (h.stable (Atomic.iterateKernel (fun k y => (F k).bind (· y)))
      (fun _ _ => rfl) n le_rfl x (n+1) (Nat.lt_succ_self n))

theorem Ranked.iterate (h : Ranked F rank n) (x : β) :
    product F rank n x = Recursion.iterate F (n+1) (rank n, x) :=
  (h.stable (Recursion.iterate F) (fun _ _ => rfl) n le_rfl x (n+1) (Nat.lt_succ_self n)).symm

theorem Ranked.value (h : Ranked F rank n) (x : β) :
    (Atomic.functionValue (some F)).bind (· (rank n, x)) =
      Recursion.iterate F (n+1) (rank n, x) :=
  (h.exact x).trans (h.iterate x)

/-- From `(n, x)`, execute the rows indexed by `n, …, 1` and stop at zero. -/
def downValue (f : Option (Body ℕ β α)) (input : Option (ℕ × β)) : Option (D α) :=
  f.bind fun body => input.bind fun p => product body id p.1 p.2

/-- The input stores the integer end bound. Start at zero and stop at
the first index at or above the bound, immediately for a negative one. -/
def upValue (f : Option (Body ℤ β α)) (input : Option (ℤ × β)) : Option (D α) :=
  f.bind fun body => input.bind fun p =>
    product body (fun i => (p.1.toNat : ℤ) - i) p.1.toNat p.2

/-- Pointwise obligations are checked on the original body without
unfolding the transition or the stopping kernel. -/
private theorem down_transition (f : Option (Body ℕ β α)) (input : Option (ℕ × β))
    (terminal : ℕ × β → Option (D α))
    (row : ℕ × β → (ℕ × β → Option (D α)) → Option (D α))
    (reads : ∀ t g k, (∀ y : Option β,
      (Tensor.pairValue (Functions.subN.apply (some t.1) (some 1)) y).bind g =
      (Tensor.pairValue (Functions.subN.apply (some t.1) (some 1)) y).bind k) → row t g = row t k)
    (body : ∀ g t, (f.bind (· g)).bind (· t) =
      Binding.conditionalValue
        (Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply (some t.1))))
        (terminal t)
        (row t g)) :
    (Atomic.functionValue f).bind (fun k => input.bind k) = downValue f input := by
  cases f with
  | none => rfl
  | some F =>
    cases input with
    | none => rfl
    | some p =>
      simp only [Option.some_bind] at body
      have h : Ranked F id p.1 := by
        constructor
        · intro g x
          rw [body, body]
          simp [Functions.castNZ, Functions.nonzeroZ, Value.not, Function1.apply,
            Binding.conditionalValue]
        · intro i hi x g k he
          rw [body, body]
          simp [Functions.castNZ, Functions.nonzeroZ, Value.not, Function1.apply,
            Functions.subN, Function2.apply, Binding.conditionalValue, Tensor.pairValue]
          apply reads
          intro y'
          simp [Functions.subN, Function2.apply, Tensor.pairValue]
          cases y' with
          | none => rfl
          | some v => exact he v
      exact h.exact p.2

theorem down_apply (f : Option (Body ℕ β α)) (input : Option (ℕ × β))
    (terminal : ℕ × β → Option (D α))
    (step : ℕ × β → Option (δ → Option (D α)) → Option (D α))
    (next : ℕ × β → δ → Option β)
    (body : ∀ g t, (f.bind (· g)).bind (· t) =
      Binding.conditionalValue
        (Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply (some t.1))))
        (terminal t)
        (step t (some fun y =>
          (Tensor.pairValue (Functions.subN.apply (some t.1) (some 1)) (next t y)).bind g))) :
    (Atomic.functionValue f).bind (fun k => input.bind k) = downValue f input := by
  refine down_transition _ _ terminal (fun t g => step t (some fun y =>
    (Tensor.pairValue (Functions.subN.apply (some t.1) (some 1)) (next t y)).bind g)) ?_ body
  intro t g k he
  exact congrArg (step t) (congrArg some (funext fun y => he (next t y)))

private theorem up_transition (f : Option (Body ℤ β α)) (count : Option ℤ) (seed : Option β)
    (terminal : ℤ × β → Option (D α))
    (row : ℤ × β → (ℤ × β → Option (D α)) → Option (D α))
    (reads : ∀ t g k, (∀ y : Option β,
      (Tensor.pairValue (Functions.addZ.apply (some t.1) (some 1)) y).bind g =
      (Tensor.pairValue (Functions.addZ.apply (some t.1) (some 1)) y).bind k) → row t g = row t k)
    (body : ∀ g t, (f.bind (· g)).bind (· t) =
      Binding.conditionalValue
        (Functions.ltZ.apply (some t.1) count)
        (row t g)
        (terminal t))
    {zero : Option ℤ} (hz : zero = some 0) :
    (Atomic.functionValue f).bind (fun k => (Tensor.pairValue zero seed).bind k) =
      upValue f (Tensor.pairValue count seed) := by
  subst zero
  cases f with
  | none => rfl
  | some F =>
    cases seed with
    | none =>
      simp [Tensor.pairValue, upValue]
    | some x =>
      simp only [Option.some_bind] at body
      cases count with
      | none =>
        have fail (g) (t) : (F g).bind (· t) = none := by
          rw [body]; simp [Functions.ltZ, Function2.apply, Binding.conditionalValue]
        apply result_of_stable F (0, x) 1 none
        · rintro (_ | j) hj
          · omega
          · exact fail _ _
        · exact fail _ _
      | some m =>
        let n := m.toNat
        have h : Ranked F (fun i => (n : ℤ)-i) n := by
          constructor
          · intro g y
            rw [body, body]
            have ge : m ≤ (n : ℤ) := by dsimp [n]; omega
            simp [Functions.ltZ, Function2.apply, Binding.conditionalValue, not_lt.mpr ge]
          · intro i hi y g k he
            rw [body, body]
            have lt : (n : ℤ)-(i+1:ℕ) < m := by dsimp [n] at *; omega
            have eq : (n : ℤ)-(i+1:ℕ)+1 = n-i := by omega
            simp only [Functions.ltZ, Functions.addZ,
              Function2.apply, if_true, Option.some_bind, lt, decide_true, eq,
              Binding.conditionalValue, Tensor.pairValue]
            apply reads
            intro y'
            simp only [Functions.addZ, Function2.apply, if_true, Option.some_bind, eq, Tensor.pairValue]
            cases y' with
            | none => rfl
            | some v => exact he v
        have e := h.exact x
        rw [sub_self] at e
        exact e

theorem up_apply (f : Option (Body ℤ β α)) (count : Option ℤ) (seed : Option β)
    (terminal : ℤ × β → Option (D α))
    (step : ℤ × β → Option (δ → Option (D α)) → Option (D α))
    (next : ℤ × β → δ → Option β)
    (body : ∀ g t, (f.bind (· g)).bind (· t) =
      Binding.conditionalValue
        (Functions.ltZ.apply (some t.1) count)
        (step t (some fun y =>
          (Tensor.pairValue (Functions.addZ.apply (some t.1) (some 1)) (next t y)).bind g))
        (terminal t))
    {zero : Option ℤ} (hz : zero = some 0) :
    (Atomic.functionValue f).bind (fun k => (Tensor.pairValue zero seed).bind k) =
      upValue f (Tensor.pairValue count seed) := by
  refine up_transition _ _ _ terminal (fun t g => step t (some fun y =>
    (Tensor.pairValue (Functions.addZ.apply (some t.1) (some 1)) (next t y)).bind g)) ?_ body hz
  intro t g k he
  exact congrArg (step t) (congrArg some (funext fun y => he (next t y)))

/- The certificate checks the rank discipline without expanding the body
of a transition as a measure. Independence is decided on binding terms,
so checking it requires no distributional simplification. -/
section Certificate
open Binding
variable {Γ : List Binding.Ty} {a b c : Binding.Ty}

private abbrev State (z : QSym.Ty) (b : Binding.Ty) := Binding.Ty.pair (.scalar z) b
private abbrev Kernel (z : QSym.Ty) (b a : Binding.Ty) :=
  Binding.Ty.arrow (State z b) (.distribution a)
private abbrev Under (z : QSym.Ty) (b a : Binding.Ty) (Γ : List Binding.Ty) :=
  State z b :: Kernel z b a :: Γ
private abbrev atRow {z : QSym.Ty} (ρ : Binding.Env Γ)
    (g : (Kernel z b a).denote) (t : (State z b).denote) :
    Binding.Env (Under z b a Γ) :=
  Binding.Env.cons (some t) (Binding.Env.cons (some g) ρ)

/-- Two environments agree away from the recursive slot. A row relation
then records equality at one particular term. Under a binder the slot
moves one position, while the two environments receive the same draw. -/
def Row {s : Binding.Ty} (ξ : QSym.Env) (d : ℕ) (ρ θ : Binding.Env Γ)
    (e : Binding.Expr Γ s) : Prop :=
  (∀ {t : Binding.Ty} (u : Binding.Expr Γ t), u.reads d = false → u.eval ξ ρ = u.eval ξ θ) →
    e.eval ξ ρ = e.eval ξ θ

namespace Row
variable {s : Binding.Ty} {ξ : QSym.Env} {d : ℕ} {ρ θ : Binding.Env Γ}

theorem free (x : Binding.Expr Γ a) (hx : x.reads d = false) : Row ξ d ρ θ x :=
  fun h => h x hx

theorem binary (x : Binding.Expr Γ a) (y : Binding.Expr Γ b)
    (op : Option a.denote → Option b.denote → Option c.denote)
    (hx : Row ξ d ρ θ x) (hy : Row ξ d ρ θ y) :
    Row ξ d ρ θ (.binary op x y : Binding.Expr Γ c) :=
  fun h => congrArg₂ op (hx h) (hy h)

theorem branch (p : Binding.Expr Γ (.scalar .bool)) (x y : Binding.Expr Γ a)
    (hp : p.reads d = false) (hx : Row ξ d ρ θ x) (hy : Row ξ d ρ θ y) :
    Row ξ d ρ θ (.conditional p x y) :=
  fun h => Binding.conditional_congr (h p hp) (hx h) (hy h)

theorem lam (x : Binding.Expr (a :: Γ) b)
    (hx : ∀ v, Row ξ (d+1) (ρ.cons (some v)) (θ.cons (some v)) x) :
    Row ξ d ρ θ (.lam x) := by
  intro h
  apply congrArg some
  funext v
  apply hx v
  intro t u hu
  exact congrFun (Option.some.inj (h (.lam u) hu)) v

theorem call {z : QSym.Ty} (fn : Binding.Expr Γ (Kernel z b a))
    (index : Binding.Expr Γ (.scalar z)) (next : Binding.Expr Γ b)
    {g k : (Kernel z b a).denote} {r : Option z.denote}
    (agrees : ∀ y : Option b.denote, (Tensor.pairValue r y).bind g = (Tensor.pairValue r y).bind k)
    (hg : fn.eval ξ ρ = some g) (hk : fn.eval ξ θ = some k)
    (hr : index.eval ξ ρ = r) (hi : index.reads d = false) (hn : next.reads d = false) :
    Row ξ d ρ θ (.app fn (.binary Tensor.pairValue index next)) := by
  intro h
  simp only [Binding.Expr.eval, hg, hk, ← h index hi, ← h next hn, hr, Option.some_bind]
  exact agrees _

end Row

theorem down_rows (ξ : QSym.Env) (ρ : Binding.Env Γ)
    (f : Binding.Expr Γ (.arrow (Kernel .natural b a) (Kernel .natural b a)))
    (input : Binding.Expr Γ (State .natural b))
    (terminal : Binding.Expr (Under .natural b a Γ) (.distribution a))
    (row : Binding.Expr (Under .natural b a Γ) (.distribution a))
    (ht : terminal.reads 1 = false)
    (body : ∀ g t, ((f.eval ξ ρ).bind (· g)).bind (· t) =
      Binding.conditionalValue
        (Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply (some t.1))))
        (terminal.eval ξ (atRow ρ g t))
        (row.eval ξ (atRow ρ g t)))
    (reads : ∀ t g k, (∀ y : Option b.denote,
      (Tensor.pairValue (Functions.subN.apply (some t.1) (some 1)) y).bind g =
      (Tensor.pairValue (Functions.subN.apply (some t.1) (some 1)) y).bind k) →
      Row ξ 1 (atRow ρ g t) (atRow ρ k t) row) :
    (Atomic.functionValue (f.eval ξ ρ)).bind (fun k => (input.eval ξ ρ).bind k) =
      downValue (f.eval ξ ρ) (input.eval ξ ρ) := by
  let k : (Kernel .natural b a).denote := fun _ => none
  refine down_transition _ _ (fun t => terminal.eval ξ (atRow ρ k t))
    (fun t g => row.eval ξ (atRow ρ g t)) ?_ ?_
  · intro t g h he
    exact reads t g h he (fun u hu => u.eval_unused_recursion hu ξ ρ g h t)
  · intro g t
    rw [body]
    exact Binding.conditional_congr rfl (terminal.eval_unused_recursion ht ξ ρ g k t) rfl

theorem up_rows (ξ : QSym.Env) (ρ : Binding.Env Γ)
    (f : Binding.Expr Γ (.arrow (Kernel .integer b a) (Kernel .integer b a)))
    (count : Binding.Expr Γ (.scalar .integer))
    (seed : Binding.Expr Γ b)
    (terminal : Binding.Expr (Under .integer b a Γ) (.distribution a))
    (row : Binding.Expr (Under .integer b a Γ) (.distribution a))
    (ht : terminal.reads 1 = false)
    (body : ∀ g t, ((f.eval ξ ρ).bind (· g)).bind (· t) =
      Binding.conditionalValue
        (Functions.ltZ.apply (some t.1) (count.eval ξ ρ))
        (row.eval ξ (atRow ρ g t))
        (terminal.eval ξ (atRow ρ g t)))
    (reads : ∀ t g k, (∀ y : Option b.denote,
      (Tensor.pairValue (Functions.addZ.apply (some t.1) (some 1)) y).bind g =
      (Tensor.pairValue (Functions.addZ.apply (some t.1) (some 1)) y).bind k) →
      Row ξ 1 (atRow ρ g t) (atRow ρ k t) row)
    {zero : Option ℤ} (hz : zero = some 0) :
    (Atomic.functionValue (f.eval ξ ρ)).bind
      (fun k => (Tensor.pairValue zero (seed.eval ξ ρ)).bind k) =
      upValue (f.eval ξ ρ) (Tensor.pairValue (count.eval ξ ρ) (seed.eval ξ ρ)) := by
  let k : (Kernel .integer b a).denote := fun _ => none
  refine up_transition _ _ _ (fun t => terminal.eval ξ (atRow ρ k t))
    (fun t g => row.eval ξ (atRow ρ g t)) ?_ ?_ hz
  · intro t g h he
    exact reads t g h he (fun u hu => u.eval_unused_recursion hu ξ ρ g h t)
  · intro g t
    rw [body]
    exact Binding.conditional_congr rfl rfl (terminal.eval_unused_recursion ht ξ ρ g k t)

private theorem next_independent {z : QSym.Ty} (ξ : QSym.Env) (ρ : Binding.Env Γ)
    (next : Binding.Expr (c :: Under z b a Γ) b)
    (hn : next.reads 2 = false) (g k : (Kernel z b a).denote) (t : (State z b).denote)
    (y : c.denote) :
    next.eval ξ (Binding.Env.cons (some y) (atRow ρ g t)) =
    next.eval ξ (Binding.Env.cons (some y) (atRow ρ k t)) :=
  congrFun (Option.some.inj ((Binding.Expr.lam next).eval_unused_recursion hn ξ ρ g k t)) y

theorem down_cert (ξ : QSym.Env) (ρ : Binding.Env Γ)
    (f : Binding.Expr Γ (.arrow (Kernel .natural b a) (Kernel .natural b a)))
    (input : Binding.Expr Γ (State .natural b))
    (terminal : Binding.Expr (Under .natural b a Γ) (.distribution a))
    (step : Binding.Expr (Under .natural b a Γ) (.distribution c))
    (next : Binding.Expr (c :: Under .natural b a Γ) b)
    (op : Option (D c.denote) → Option (c.denote → Option (D a.denote)) → Option (D a.denote))
    (ht : terminal.reads 1 = false) (hs : step.reads 1 = false) (hn : next.reads 2 = false)
    (body : ∀ g t, ((f.eval ξ ρ).bind (· g)).bind (· t) =
      Binding.conditionalValue
        (Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply (some t.1))))
        (terminal.eval ξ (atRow ρ g t))
        (op (step.eval ξ (atRow ρ g t)) (some fun y =>
          (Tensor.pairValue (Functions.subN.apply (some t.1) (some 1))
            (next.eval ξ (Binding.Env.cons (some y) (atRow ρ g t)))).bind g))) :
    (Atomic.functionValue (f.eval ξ ρ)).bind (fun k => (input.eval ξ ρ).bind k) =
      downValue (f.eval ξ ρ) (input.eval ξ ρ) := by
  let k : (Kernel .natural b a).denote := fun _ => none
  refine down_apply _ _ (fun t => terminal.eval ξ (atRow ρ k t))
    (fun t => op (step.eval ξ (atRow ρ k t)))
    (fun t y => next.eval ξ (Binding.Env.cons (some y) (atRow ρ k t))) ?_
  intro g t
  rw [body]
  refine Binding.conditional_congr rfl (terminal.eval_unused_recursion ht ξ ρ g k t)
    (congrArg₂ op (step.eval_unused_recursion hs ξ ρ g k t) (congrArg some (funext ?_)))
  intro y
  rw [next_independent ξ ρ next hn g k t y]

theorem up_cert (ξ : QSym.Env) (ρ : Binding.Env Γ)
    (f : Binding.Expr Γ (.arrow (Kernel .integer b a) (Kernel .integer b a)))
    (count : Binding.Expr Γ (.scalar .integer))
    (seed : Binding.Expr Γ b)
    (terminal : Binding.Expr (Under .integer b a Γ) (.distribution a))
    (step : Binding.Expr (Under .integer b a Γ) (.distribution c))
    (next : Binding.Expr (c :: Under .integer b a Γ) b)
    (op : Option (D c.denote) → Option (c.denote → Option (D a.denote)) → Option (D a.denote))
    (ht : terminal.reads 1 = false) (hs : step.reads 1 = false) (hn : next.reads 2 = false)
    (body : ∀ g t, ((f.eval ξ ρ).bind (· g)).bind (· t) =
      Binding.conditionalValue
        (Functions.ltZ.apply (some t.1) (count.eval ξ ρ))
        (op (step.eval ξ (atRow ρ g t)) (some fun y =>
          (Tensor.pairValue (Functions.addZ.apply (some t.1) (some 1))
            (next.eval ξ (Binding.Env.cons (some y) (atRow ρ g t)))).bind g))
        (terminal.eval ξ (atRow ρ g t)))
    {zero : Option ℤ} (hz : zero = some 0) :
    (Atomic.functionValue (f.eval ξ ρ)).bind
      (fun k => (Tensor.pairValue zero (seed.eval ξ ρ)).bind k) =
      upValue (f.eval ξ ρ) (Tensor.pairValue (count.eval ξ ρ) (seed.eval ξ ρ)) := by
  let k : (Kernel .integer b a).denote := fun _ => none
  refine up_apply _ _ _ (fun t => terminal.eval ξ (atRow ρ k t))
    (fun t => op (step.eval ξ (atRow ρ k t)))
    (fun t y => next.eval ξ (Binding.Env.cons (some y) (atRow ρ k t))) ?_ hz
  intro g t
  rw [body]
  refine Binding.conditional_congr rfl
    (congrArg₂ op (step.eval_unused_recursion hs ξ ρ g k t) (congrArg some (funext ?_)))
    (terminal.eval_unused_recursion ht ξ ρ g k t)
  intro y
  rw [next_independent ξ ρ next hn g k t y]

end Certificate

#qsym_check_axioms Ranked.exact
#qsym_check_axioms Ranked.value
#qsym_check_axioms down_rows
#qsym_check_axioms up_rows
#qsym_check_axioms down_cert
#qsym_check_axioms up_cert
end QSym.Distribution.OrderedPath

namespace QSym.Readable
variable {Γ : List Binding.Ty} {a b : Binding.Ty}

abbrev pathDownD (f : Binding.Expr Γ
    (.arrow (.arrow (.pair (.scalar .natural) b) (.distribution a))
            (.arrow (.pair (.scalar .natural) b) (.distribution a))))
    (input : Binding.Expr Γ (.pair (.scalar .natural) b)) : Binding.Expr Γ (.distribution a) :=
  .binary Distribution.OrderedPath.downValue f input

abbrev pathUpD (f : Binding.Expr Γ
    (.arrow (.arrow (.pair (.scalar .integer) b) (.distribution a))
            (.arrow (.pair (.scalar .integer) b) (.distribution a))))
    (input : Binding.Expr Γ (.pair (.scalar .integer) b)) : Binding.Expr Γ (.distribution a) :=
  .binary Distribution.OrderedPath.upValue f input
end QSym.Readable

namespace QSym.Distribution.OrderedPath

/- Homogeneous tuples use vector cons rather than pair. Transport the
kernel along the split into rank and suffix, preserving both chains. -/
variable {ι τ α : Type}
private abbrev Operator (ι α : Type) :=
  (ι → Option (D α)) → Option (ι → Option (D α))

private def reindex (e : ι ≃ τ) (F : Operator ι α) : Operator τ α :=
  fun g => some (fun t => (F (g ∘ e)).bind (· (e.symm t)))

private theorem reindex_eq (e : ι ≃ τ) (f : Option (Operator ι α)) (x : Option ι) :
    (Atomic.functionValue f).bind (fun g => x.bind g) =
    (Atomic.functionValue (f.map (reindex e))).bind (fun g => (x.map e).bind g) := by
  cases f with
  | none => rfl
  | some F =>
    cases x with
    | none => rfl
    | some v =>
      have chain (s : ℕ → ι → Option (D α)) (t : ℕ → τ → Option (D α))
          (h₀ : ∀ y, s 0 y = t 0 (e y))
          (hs : ∀ j y, s (j+1) y = (F (s j)).bind (· y))
          (ht : ∀ j y, t (j+1) y = (reindex e F (t j)).bind (· y))
          (j : ℕ) (y : ι) : s j y = t j (e y) := by
        induction j generalizing y with
        | zero => exact h₀ y
        | succ j ih =>
          have hj : s j = t j ∘ e := funext ih
          rw [hs, ht, hj]
          simp [reindex]
      let iterate₀ {σ : Type} (p : Operator σ α) :=
        Atomic.iterateKernel (fun k y => (p k).bind (· y))
      change (Recursion.settle (fun j => Recursion.iterate F j v)).orElse
        (fun _ => Atomic.limitValue (fun j => iterate₀ F j v)) =
        (Recursion.settle (fun j => Recursion.iterate (reindex e F) j (e v))).orElse
        (fun _ => Atomic.limitValue (fun j => iterate₀ (reindex e F) j (e v)))
      exact congrArg₂ Option.orElse
        (congrArg Recursion.settle (funext fun j => chain (Recursion.iterate F)
          (Recursion.iterate (reindex e F)) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) j v))
        (funext fun _ => congrArg Atomic.limitValue (funext fun j => chain (iterate₀ F)
          (iterate₀ (reindex e F)) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) j v))

variable {n : ℕ}

private def split : (Fin (n+1) → ℕ) ≃ ℕ × (Fin n → ℕ) where
  toFun v := (v 0, fun i => v i.succ)
  invFun p := Fin.cases p.1 p.2
  left_inv v := by funext i; cases i using Fin.cases <;> rfl
  right_inv p := rfl

def vectorDownValue (f : Option (Operator (Fin (n+1) → ℕ) α))
    (x : Option (Fin (n+1) → ℕ)) : Option (D α) :=
  downValue (f.map (reindex split)) (x.map split)

variable {Γ : List Binding.Ty} {a : Binding.Ty}

private abbrev Vec (n : ℕ) := Binding.Ty.vector (.scalar .natural) n
private abbrev VK (n : ℕ) (a : Binding.Ty) :=
  Binding.Ty.arrow (Vec (n+1)) (.distribution a)
private abbrev atVec (ρ : Binding.Env Γ)
    (g : (VK n a).denote) (t : (Vec (n+1)).denote) :
    Binding.Env (Vec (n+1) :: VK n a :: Γ) :=
  Binding.Env.cons (some t) (Binding.Env.cons (some g) ρ)

theorem Row.vectorCall {ξ : QSym.Env} {d : ℕ} {ρ θ : Binding.Env Γ}
    (fn : Binding.Expr Γ (VK n a)) (index : Binding.Expr Γ (.scalar .natural))
    (next : Binding.Expr Γ (Vec n))
    {g k : (VK n a).denote} {r : Option ℕ}
    (agrees : ∀ y : Option (Fin n → ℕ), (Tensor.consValue r y).bind g = (Tensor.consValue r y).bind k)
    (hg : fn.eval ξ ρ = some g) (hk : fn.eval ξ θ = some k)
    (hr : index.eval ξ ρ = r) (hi : index.reads d = false) (hn : next.reads d = false) :
    Row ξ d ρ θ (.app fn (.binary Tensor.consValue index next)) := by
  intro h
  simp only [Binding.Expr.eval, hg, hk, ← h index hi, ← h next hn, hr, Option.some_bind]
  exact agrees _

theorem vectorDown_rows (ξ : QSym.Env) (ρ : Binding.Env Γ)
    (f : Binding.Expr Γ (.arrow (VK n a) (VK n a))) (input : Binding.Expr Γ (Vec (n+1)))
    (terminal row : Binding.Expr (Vec (n+1) :: VK n a :: Γ) (.distribution a))
    (ht : terminal.reads 1 = false)
    (body : ∀ g t, ((f.eval ξ ρ).bind (· g)).bind (· t) =
      Binding.conditionalValue
        (Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply (Tensor.getValue (some t) (some 0)))))
        (terminal.eval ξ (atVec ρ g t))
        (row.eval ξ (atVec ρ g t)))
    (reads : ∀ t g k, (∀ y : Option (Fin n → ℕ),
      (Tensor.consValue (Functions.subN.apply (Tensor.getValue (some t) (some 0)) (some 1)) y).bind g =
      (Tensor.consValue (Functions.subN.apply (Tensor.getValue (some t) (some 0)) (some 1)) y).bind k) →
      Row ξ 1 (atVec ρ g t) (atVec ρ k t) row) :
    (Atomic.functionValue (f.eval ξ ρ)).bind (fun k => (input.eval ξ ρ).bind k) =
      vectorDownValue (f.eval ξ ρ) (input.eval ξ ρ) := by
  refine (reindex_eq split _ _).trans ?_
  let k : (VK n a).denote := fun _ => none
  have get (t : ℕ × (Fin n → ℕ)) :
      Tensor.getValue (some (split.symm t)) (some 0) = some t.1 := by
    simp [Tensor.getValue, split]
  refine down_transition _ _
    (fun t => terminal.eval ξ (atVec ρ k (split.symm t)))
    (fun t g => row.eval ξ (atVec ρ (g ∘ split) (split.symm t))) ?_ ?_
  · intro t g h he
    apply reads (split.symm t) (g ∘ split) (h ∘ split) ?_
      (fun u hu => u.eval_unused_recursion hu ξ ρ (g ∘ split) (h ∘ split) (split.symm t))
    intro y
    rw [get]
    specialize he y
    generalize Functions.subN.apply (some t.1) (some 1) = r at he ⊢
    cases r <;> cases y <;> first | rfl | exact he
  · intro g t
    have hh := body (g ∘ split) (split.symm t)
    rw [get] at hh
    refine Eq.trans ?_ (hh.trans (Binding.conditional_congr rfl
      (terminal.eval_unused_recursion ht ξ ρ (g ∘ split) k (split.symm t)) rfl))
    cases f.eval ξ ρ <;> rfl

#qsym_check_axioms vectorDown_rows
end QSym.Distribution.OrderedPath

namespace QSym.Readable
abbrev pathVectorDownD {Γ : List Binding.Ty} {a : Binding.Ty} {n : ℕ}
    (f : Binding.Expr Γ
      (.arrow (.arrow (.vector (.scalar .natural) (n+1)) (.distribution a))
              (.arrow (.vector (.scalar .natural) (n+1)) (.distribution a))))
    (input : Binding.Expr Γ (.vector (.scalar .natural) (n+1))) : Binding.Expr Γ (.distribution a) :=
  .binary Distribution.OrderedPath.vectorDownValue f input
end QSym.Readable
