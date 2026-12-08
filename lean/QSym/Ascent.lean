import QSym.DistributionTerminalRetry
import QSym.DistributionProjection
import QSym.Binding
import QSym.AxiomCheck

/-! Recursions on ℕ that climb to a literal ceiling. At or above the ceiling
the body returns without calls; below it, the body reads the value at the
successor only. Measuring the distance to the ceiling turns the climb into a
countdown to zero: below the ceiling the value is the countdown read at the
distance. The countdown has the leaves of the climb with the state replaced
by the distance, a test of zero, and calls at the predecessor. -/
namespace QSym.Ascent
open QSym.Distribution.Atomic (ascentValue)

variable {α : Type}

/-- A literal ceiling and a test of zero agree on related states. -/
theorem threshold (stop : Bool) {c a b : ℕ} (h : a + b = c) :
    ascentValue stop c a = ascentValue (!stop) 1 b := by
  cases stop <;> simp only [ascentValue, Bool.not_true, Bool.not_false] <;> split_ifs <;> first | rfl | omega

theorem not_ascent (stop : Bool) (c x : ℕ) : Value.not (some (ascentValue stop c x)) = some (ascentValue (!stop) c x) := by
  cases stop <;> by_cases h : c ≤ x <;> simp [Value.not, ascentValue, h]

theorem distance {c a b : ℕ} (h : a + b = c) : Functions.subN.apply (some c) (some b) = some a := by
  simp [Function2.apply, Functions.subN]; omega

theorem next (x : ℕ) (one : Option ℕ) (h1 : one = some 1) : Functions.addN.apply (some x) one = some (x+1) := by
  subst h1; simp [Function2.apply, Functions.addN]

theorem pred (b : ℕ) (one : Option ℕ) (h1 : one = some 1) :
    Functions.subN.apply (some b) one = Functions.subN.apply (some b) (some 1) := by
  subst h1; rfl

/-! Rows of two programs evaluated at two states, compared node by node. -/

theorem constant_congr {γ : Type} {g g' : ℕ → Option α} {x y : ℕ} {u v : ℕ → Option γ} (h : u x = v y) :
    (Recursion.Program.constant (α := ℕ) (β := α) u).eval g x = (Recursion.Program.constant v).eval g' y := h

theorem unary_congr {γ δ : Type} {g g' : ℕ → Option α} {x y : ℕ} {f : Option γ → Option δ} {hn : f none = none}
    {A A' : Recursion.Program ℕ α γ} (h : A.eval g x = A'.eval g' y) :
    (Recursion.Program.unary f hn A).eval g x = (Recursion.Program.unary f hn A').eval g' y := congrArg f h

theorem binary_congr {γ δ ε : Type} {g g' : ℕ → Option α} {x y : ℕ} {f : Option γ → Option δ → Option ε}
    {hl : ∀ b, f none b = none} {hr : ∀ a, f a none = none}
    {A A' : Recursion.Program ℕ α γ} {B B' : Recursion.Program ℕ α δ} (ha : A.eval g x = A'.eval g' y) (hb : B.eval g x = B'.eval g' y) :
    (Recursion.Program.binary f hl hr A B).eval g x = (Recursion.Program.binary f hl hr A' B').eval g' y := congrArg₂ f ha hb

theorem branch_congr {γ : Type} {g g' : ℕ → Option α} {x y : ℕ} {p p' : Recursion.Program ℕ α Bool}
    {A A' B B' : Recursion.Program ℕ α γ} (hp : p.eval g x = p'.eval g' y) (ha : A.eval g x = A'.eval g' y) (hb : B.eval g x = B'.eval g' y) :
    (Recursion.Program.branch p A B).eval g x = (Recursion.Program.branch p' A' B').eval g' y := by
  simp only [Recursion.Program.eval, hp, ha, hb]

/-- Below the ceiling the climb reads the successor. -/
theorem step_call {g k : ℕ → Option α} {x : ℕ} {u : ℕ → Option ℕ} (hu : u x = some (x+1)) (e : g (x+1) = k (x+1)) :
    (Recursion.Program.call (α := ℕ) (β := α) (.constant u)).eval g x = (Recursion.Program.call (.constant u)).eval k x := by
  simp only [Recursion.Program.eval, hu, Option.some_bind, e]

/-- The successor call of the climb and the predecessor call of the countdown
read related states, including at the top, where both are missing. -/
theorem call {L : ℕ → Option α} {c a b : ℕ} (h : a + b = c) {u v : ℕ → Option ℕ}
    (hu : u a = some (a+1)) (hv : v b = Functions.subN.apply (some b) (some 1)) :
    (Recursion.Program.call (α := ℕ) (β := α) (.constant u)).eval (fun y => (Functions.subN.apply (some c) (some y)).bind L) a =
      (Recursion.Program.call (.constant v)).eval L b := by
  simp only [Recursion.Program.eval, hu, hv, Option.some_bind]
  cases b with
  | zero =>
    have hc : Functions.subN.apply (some c) (some (a+1)) = none := by simp [Function2.apply, Functions.subN]; omega
    have hz : Functions.subN.apply (some 0) (some 1) = none := by simp [Function2.apply, Functions.subN]
    rw [hc, hz]
  | succ b =>
    rw [distance (show b + (a+1) = c by omega), distance (show b + 1 = b + 1 from rfl)]

/-- A bound of a natural by a literal implies a weaker bound. -/
theorem le_weaken_right (x a b : Option ℕ) (i j : ℕ) (ha : a = some i) (hb : b = some j) (hij : i ≤ j)
    (h : Functions.leN.apply x a = some true) : Functions.leN.apply x b = some true := by
  subst ha hb
  cases x with
  | none => simp [Function2.apply] at h
  | some x => simp [Function2.apply, Functions.leN] at h ⊢; omega

/-- A natural at least a positive literal is nonzero. -/
theorem nonzero_of_bound (a b : Option ℕ) (c : ℕ) (hb : b = some c) (hc : 0 < c)
    (h : Functions.leN.apply b a = some true) : Functions.nonzeroN.apply a = some true := by
  subst hb
  cases a with
  | none => simp [Function2.apply] at h
  | some a => simp [Function2.apply, Function1.apply, Functions.leN, Functions.nonzeroN] at h ⊢; omega

theorem le_weaken_left (x a b : Option ℕ) (i j : ℕ) (ha : a = some i) (hb : b = some j) (hij : j ≤ i)
    (h : Functions.leN.apply a x = some true) : Functions.leN.apply b x = some true := by
  subst ha hb
  cases x with
  | none => simp [Function2.apply] at h
  | some x => simp [Function2.apply, Functions.leN] at h ⊢; omega

/-- Comparisons of naturals that hold imply a bound b ≤ a. -/
theorem bound_le (a b : Option ℕ) (h : Functions.leN.apply b a = some true) : Functions.leN.apply b a = some true := h

theorem bound_lt (a b : Option ℕ) (h : Functions.ltN.apply b a = some true) : Functions.leN.apply b a = some true := by
  cases a <;> cases b <;> simp_all [Function2.apply, Functions.ltN, Functions.leN]; omega

theorem bound_not_le (a b : Option ℕ) (h : Value.not (Functions.leN.apply a b) = some true) : Functions.leN.apply b a = some true := by
  cases a <;> cases b <;> simp_all [Function2.apply, Functions.leN, Value.not]; omega

theorem bound_not_lt (a b : Option ℕ) (h : Value.not (Functions.ltN.apply a b) = some true) : Functions.leN.apply b a = some true := by
  cases a <;> cases b <;> simp_all [Function2.apply, Functions.ltN, Functions.leN, Value.not]

/-- A guard by a conjunction whose one conjunct holds is the guard by the other. -/
theorem guard_and_left {α : Type} {p : Option Bool} (q : Option Bool) (v : Option α) (h : p = some true) :
    Binding.guardValue (Value.and p q) v = Binding.guardValue q v := by
  subst h; rfl

theorem guard_and_right {α : Type} {q : Option Bool} (p : Option Bool) (v : Option α) (h : q = some true) :
    Binding.guardValue (Value.and p q) v = Binding.guardValue p v := by
  subst h; cases p with
  | none => rfl
  | some b => cases b <;> rfl

/-- A conjunction or disjunction of a predicate with itself is the predicate. -/
theorem and_self (p : Option Bool) : Value.and p p = p := by
  cases p with
  | none => rfl
  | some b => cases b <;> rfl

theorem or_self (p : Option Bool) : Value.or p p = p := by
  cases p with
  | none => rfl
  | some b => cases b <;> rfl

/-- A guard by the definedness of a value that the guarded value is
undefined without is redundant, also as a conjunct. -/
theorem guard_none {α : Type} (p : Option Bool) : Binding.guardValue p (none : Option α) = none := by
  unfold Binding.guardValue; split <;> rfl

theorem guard_defined {α β : Type} (x : Option α) (e : Option β) (h : x = none → e = none) :
    Binding.guardValue (Binding.definedValue x) e = e := by
  cases x with
  | none => rw [h rfl]; rfl
  | some v => rfl

/-- A guard by the test that a natural is nonzero on a value that is missing
where the reciprocal of its embedding in ℝ is: the value alone. -/
theorem guard_nonzero_reciprocal_real {β : Type} (n : Option ℕ) (e : Option β)
    (h : Value.inv (Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply n))) = none → e = none) :
    Binding.guardValue (Functions.nonzeroN.apply n) e = e := by
  rcases n with _ | _ | k
  · rw [h (by simp [Function1.apply, Value.inv])]; rfl
  · rw [h (by simp [Function1.apply, Functions.castNZ, Functions.castZQ, Functions.castQR, Value.inv])]
    simp [Binding.guardValue, Function1.apply, Functions.nonzeroN]
  · simp [Binding.guardValue, Function1.apply, Functions.nonzeroN]

/-- The same with the reciprocal of its embedding in ℚ. -/
theorem guard_nonzero_reciprocal_rational {β : Type} (n : Option ℕ) (e : Option β)
    (h : Functions.invQ.apply (Functions.castZQ.apply (Functions.castNZ.apply n)) = none → e = none) :
    Binding.guardValue (Functions.nonzeroN.apply n) e = e := by
  rcases n with _ | _ | k
  · rw [h (by simp [Function1.apply])]; rfl
  · rw [h (by simp [Function1.apply, Functions.castNZ, Functions.castZQ, Functions.invQ])]
    simp [Binding.guardValue, Function1.apply, Functions.nonzeroN]
  · simp [Binding.guardValue, Function1.apply, Functions.nonzeroN]

/-- A mask that discards a payload guard that its predicate entails, as an
operand of a binary operation. -/
theorem mask_guard_implication_left {α β γ δ : Type} [Zero β] (f : Option β → Option γ → Option δ)
    (p q : α → Option Bool) (v : α → Option β) (w : α → Option γ)
    (h : some (fun x => Value.or (Value.not (p x)) (q x)) = some (fun _ : α => some true)) :
    some (fun x => f (Value.mask (p x) (Binding.guardValue (q x) (v x))) (w x)) =
      some (fun x => f (Value.mask (p x) (v x)) (w x)) :=
  congrArg some (funext fun x => congrArg (fun m => f m (w x))
    (congrFun (Option.some.inj (Binding.mask_guard_implication p q v h)) x))

theorem mask_guard_implication_right {α β γ δ : Type} [Zero β] (f : Option γ → Option β → Option δ)
    (p q : α → Option Bool) (v : α → Option β) (w : α → Option γ)
    (h : some (fun x => Value.or (Value.not (p x)) (q x)) = some (fun _ : α => some true)) :
    some (fun x => f (w x) (Value.mask (p x) (Binding.guardValue (q x) (v x)))) =
      some (fun x => f (w x) (Value.mask (p x) (v x))) :=
  congrArg some (funext fun x => congrArg (fun m => f (w x) m)
    (congrFun (Option.some.inj (Binding.mask_guard_implication p q v h)) x))

/-- A guard by the definedness of a value on one operand of an operation that
is undefined without the other operand, which is undefined without that value:
the operand alone. -/
theorem guard_operand_left {α β γ δ : Type} (f : Option α → Option β → Option γ) (hf : ∀ c, f c none = none)
    (x : Option δ) (a : Option α) (b : Option β) (h : x = none → b = none) :
    f (Binding.guardValue (Binding.definedValue x) a) b = f a b := by
  cases x with
  | none => rw [h rfl, hf, hf]
  | some v => rfl

theorem guard_operand_right {α β γ δ : Type} (f : Option α → Option β → Option γ) (hf : ∀ c, f none c = none)
    (x : Option δ) (a : Option α) (b : Option β) (h : x = none → a = none) :
    f a (Binding.guardValue (Binding.definedValue x) b) = f a b := by
  cases x with
  | none => rw [h rfl, hf, hf]
  | some v => rfl

/-- An operand that is the same where a value is defined, of an operation that
is undefined without the other operand, which is undefined without that
value: either operand reads alike. -/
theorem absorb_left {α β γ δ : Type} (f : Option α → Option β → Option γ) (hf : ∀ c, f c none = none)
    (x : Option δ) (a a' : Option α) (b : Option β) (h : x = none → b = none)
    (ha : ∀ v, x = some v → a = a') : f a b = f a' b := by
  cases hx : x with
  | none => rw [h hx, hf, hf]
  | some v => rw [ha v hx]

theorem absorb_right {α β γ δ : Type} (f : Option α → Option β → Option γ) (hf : ∀ c, f none c = none)
    (x : Option δ) (a : Option α) (b b' : Option β) (h : x = none → a = none)
    (hb : ∀ v, x = some v → b = b') : f a b = f a b' := by
  cases hx : x with
  | none => rw [h hx, hf, hf]
  | some v => rw [hb v hx]

/-- A guard by the membership of an argument in the domain of a function
that is defined there holds. -/
theorem guard_member_some {α β γ : Type} (f : Option (α → Option β)) (y : Option α) {v : β}
    (hv : f.bind (fun g => y.bind g) = some v) (e : Option γ) :
    Binding.guardValue (Binding.memberValue (Binding.inputDomain f) y) e = e := by
  cases f with
  | none => exact Option.noConfusion hv
  | some g =>
    cases y with
    | none => exact Option.noConfusion hv
    | some u =>
      have hu : g u = some v := hv
      simp [Binding.guardValue, Binding.memberValue, Binding.inputDomain, hu]

theorem guard_and_defined_left {α β : Type} (x : Option α) (q : Option Bool) (e : Option β) (h : x = none → e = none) :
    Binding.guardValue (Value.and (Binding.definedValue x) q) e = Binding.guardValue q e := by
  cases x with
  | none => rw [h rfl, guard_none, guard_none]
  | some v => rfl

theorem guard_and_defined_right {α β : Type} (x : Option α) (q : Option Bool) (e : Option β) (h : x = none → e = none) :
    Binding.guardValue (Value.and q (Binding.definedValue x)) e = Binding.guardValue q e := by
  cases x with
  | none => rw [h rfl, guard_none, guard_none]
  | some v =>
    cases q with
    | none => rfl
    | some b => cases b <;> rfl

/-- A bound b ≤ a makes a and b defined. -/
theorem bound_defined {a b : Option ℕ} (h : Functions.leN.apply b a = some true) :
    Binding.definedValue a = some true ∧ Binding.definedValue b = some true := by
  cases a <;> cases b <;> simp_all [Function2.apply, Functions.leN, Binding.definedValue]

/-- A bound b ≤ a makes a - b and a + 1 - b defined. -/
theorem sub_defined {a b : Option ℕ} (h : Functions.leN.apply b a = some true) :
    Binding.definedValue (Functions.subN.apply a b) = some true := by
  cases a <;> cases b <;> simp_all [Function2.apply, Functions.leN, Functions.subN, Binding.definedValue]

theorem succ_sub_defined (a b one : Option ℕ) (h1 : one = some 1) (h : Binding.definedValue (Functions.subN.apply a b) = some true) :
    Binding.definedValue (Functions.subN.apply (Functions.addN.apply a one) b) = some true := by
  subst h1
  cases a <;> cases b <;> simp_all [Function2.apply, Functions.addN, Functions.subN, Binding.definedValue]; omega

/-- The state of a leaf replaced by the distance to the ceiling. -/
def reflectState {Γ : List Binding.Ty} (s : Binding.Expr (.scalar .natural :: Γ) (.scalar .natural)) :
    Binding.Substitution (.scalar .natural :: Γ) (.scalar .natural :: Γ)
  | _, .here => s
  | _, .there v => .var (.there v)

theorem leaf {Γ : List Binding.Ty} {τ : Binding.Ty} (e : Binding.Expr (.scalar .natural :: Γ) τ)
    (s : Binding.Expr (.scalar .natural :: Γ) (.scalar .natural))
    (ξ : QSym.Env) (R : Binding.Env Γ) (a b : ℕ) (hs : s.eval ξ (Binding.Env.cons (some b) R) = some a) :
    e.eval ξ (Binding.Env.cons (some a) R) = (e.subst (reflectState s)).eval ξ (Binding.Env.cons (some b) R) := by
  rw [Binding.Expr.eval_subst]
  congr 1
  funext τ v
  cases v with
  | here => exact hs.symm
  | there v => rfl

theorem zero_left [AddZeroClass α] (op : Option α → Option α → Option α)
    (ha : ∀ a b, op a b = a.bind (fun a => b.map (fun b => a+b))) (v : Option α) : op (some 0) v = v := by
  rw [ha]; cases v <;> simp

theorem zero_right [AddZeroClass α] (op : Option α → Option α → Option α)
    (ha : ∀ a b, op a b = a.bind (fun a => b.map (fun b => a+b))) (v : Option α) : op v (some 0) = v := by
  rw [ha]; cases v <;> simp

/-- The recursive function as a variable that a term does not read. -/
def dropCall {Γ : List Binding.Ty} {a f : Binding.Ty} : Binding.Substitution (a :: f :: Γ) (a :: f :: Γ)
  | _, .here => .var .here
  | _, .there .here => .constant none
  | _, .there (.there v) => .var (.there (.there v))

theorem irrelevant {Γ : List Binding.Ty} {a f τ : Binding.Ty} (e : Binding.Expr (a :: f :: Γ) τ)
    (he : e.subst dropCall = e) (ξ : QSym.Env) (x : Option a.denote) (g g' : Option f.denote) (R : Binding.Env Γ) :
    e.eval ξ (Binding.Env.cons x (Binding.Env.cons g R)) = e.eval ξ (Binding.Env.cons x (Binding.Env.cons g' R)) := by
  rw [← he, Binding.Expr.eval_subst, Binding.Expr.eval_subst]
  congr 1
  funext τ v
  cases v with
  | here => rfl
  | there v => cases v with
    | here => rfl
    | there v => rfl

/-- A climb to the ceiling c whose terminal mask and climbing mask are the
two rows of a sum. Its value is the countdown read at the distance below the
ceiling and the terminal row at or above it. -/
theorem solve [Zero α] (op : Option α → Option α → Option α)
    (zl : ∀ v, op (some 0) v = v) (zr : ∀ v, op v (some 0) = v) (rev : Bool)
    (p q : Recursion.Program ℕ α α) (c : ℕ)
    (tcond cond : ℕ → Option Bool) (B : ℕ → Option α) (T : Recursion.Program ℕ α α)
    (hp : ∀ g x, p.eval g x = if rev then op ((cond x).bind (fun b => if b then T.eval g x else some 0)) (Value.mask (tcond x) (B x))
      else op (Value.mask (tcond x) (B x)) ((cond x).bind (fun b => if b then T.eval g x else some 0)))
    (htc : ∀ x, tcond x = some (ascentValue true c x)) (hc : ∀ x, cond x = some (ascentValue false c x))
    (hT : ∀ g h x, x < c → g (x+1) = h (x+1) → T.eval g x = T.eval h x)
    (rows : ∀ L a b, a + b = c → p.eval (fun y => (Functions.subN.apply (some c) (some y)).bind L) a = q.eval L b)
    (k : ℕ → Option α)
    (hk : ∀ x, k x = if rev then op (Value.mask (cond x) ((Functions.subN.apply (some c) (some x)).bind (FixedPoint.value q.functional)))
      (Value.mask (tcond x) (B x)) else op (Value.mask (tcond x) (B x))
        (Value.mask (cond x) ((Functions.subN.apply (some c) (some x)).bind (FixedPoint.value q.functional)))) :
    FixedPoint.value p.functional = k := by
  have local_ : ∀ g h x, (x < c → g (x+1) = h (x+1)) → p.eval g x = p.eval h x := by
    intro g h x e
    rw [hp, hp, hc]
    by_cases hx : c ≤ x
    · simp only [ascentValue, if_pos hx, Option.some_bind, Bool.false_eq_true, ite_false]
    · simp only [ascentValue, if_neg hx, Option.some_bind, ite_true]
      rw [hT g h x (by omega) (e (by omega))]
  have related : ∀ k l, (∀ a b, a + b = c → k a = l b) → ∀ a b, a + b = c → p.eval k a = q.eval l b := by
    intro k l hkl a b hab
    rw [← rows l a b hab]
    apply local_
    intro ha
    show k (a+1) = (Functions.subN.apply (some c) (some (a+1))).bind l
    rw [distance (show (b-1) + (a+1) = c by omega), Option.some_bind]
    exact hkl (a+1) (b-1) (by omega)
  funext x
  by_cases hx : c ≤ x
  · rw [← p.unfold x, hp, hk, hc, htc]
    simp only [ascentValue, if_pos hx, Option.some_bind, Bool.false_eq_true, ite_false]
    cases rev <;> rfl
  · have value := Recursion.Program.value_related p q (fun a b => a + b = c) related (show x + (c-x) = c by omega)
    rw [hk, hc, htc, distance (show (c-x) + x = c by omega), Option.some_bind, ← value]
    simp only [ascentValue, if_neg hx]
    cases rev
    · exact (zl _).symm.trans rfl
    · exact (zr _).symm.trans rfl

/-- A ceiling read from a term: a bound s, missing or a natural, and the
ceiling s + off. A missing bound leaves the tests and the climb missing. -/
theorem solve_ceiling [Zero α] (op : Option α → Option α → Option α)
    (zl : ∀ v, op (some 0) v = v) (zr : ∀ v, op v (some 0) = v) (rev : Bool)
    (p q : Recursion.Program ℕ α α) (sv : Option ℕ) (off : ℕ) (cw : Option ℕ)
    (hcw : ∀ s, sv = some s → cw = some (s + off))
    (tcond cond : ℕ → Option Bool) (B : ℕ → Option α) (T : Recursion.Program ℕ α α)
    (hp : ∀ g x, p.eval g x = if rev then op ((cond x).bind (fun b => if b then T.eval g x else some 0)) (Value.mask (tcond x) (B x))
      else op (Value.mask (tcond x) (B x)) ((cond x).bind (fun b => if b then T.eval g x else some 0)))
    (htc : ∀ s, sv = some s → ∀ x, tcond x = some (ascentValue true (s + off) x))
    (hc : ∀ s, sv = some s → ∀ x, cond x = some (ascentValue false (s + off) x))
    (htn : sv = none → ∀ x, tcond x = none) (hcn : sv = none → ∀ x, cond x = none)
    (hT : ∀ s, sv = some s → ∀ g h x, x < s + off → g (x+1) = h (x+1) → T.eval g x = T.eval h x)
    (rows : ∀ s, sv = some s → ∀ L a b, a + b = s + off →
      p.eval (fun y => (Functions.subN.apply (some (s + off)) (some y)).bind L) a = q.eval L b)
    (k : ℕ → Option α)
    (hk : ∀ x, k x = if rev then op (Value.mask (cond x) ((Functions.subN.apply cw (some x)).bind (FixedPoint.value q.functional)))
      (Value.mask (tcond x) (B x)) else op (Value.mask (tcond x) (B x))
        (Value.mask (cond x) ((Functions.subN.apply cw (some x)).bind (FixedPoint.value q.functional)))) :
    FixedPoint.value p.functional = k := by
  cases hs : sv with
  | none =>
    funext x
    rw [← p.unfold x, hp, hk, htn hs x, hcn hs x]
    cases rev <;> rfl
  | some s =>
    apply solve op zl zr rev p q (s + off) tcond cond B T hp (htc s hs) (hc s hs) (hT s hs) (rows s hs) k
    intro x
    rw [hk, hcw s hs]

/-! A test of the state against a literal k up to the ceiling, read on the
distance: below k is above the ceiling less k, and above k below it. -/

section
variable {sv kv Lv : Option ℕ} {s S off a b k L : ℕ}

theorem lt_distance (hs : sv = some s) (hS : sv = some S) (hk : kv = some k) (hL : Lv = some L)
    (h : a + b = s + off) (hkL : L + k = S + off) :
    Functions.ltN.apply (some a) kv = Functions.ltN.apply Lv (some b) := by
  have e : s = S := Option.some.inj (hs.symm.trans hS)
  subst e; subst hk; subst hL; simp [Function2.apply, Functions.ltN]; omega
theorem le_distance (hs : sv = some s) (hS : sv = some S) (hk : kv = some k) (hL : Lv = some L)
    (h : a + b = s + off) (hkL : L + k = S + off) :
    Functions.leN.apply (some a) kv = Functions.leN.apply Lv (some b) := by
  have e : s = S := Option.some.inj (hs.symm.trans hS)
  subst e; subst hk; subst hL; simp [Function2.apply, Functions.leN]; omega
theorem ge_distance (hs : sv = some s) (hS : sv = some S) (hk : kv = some k) (hL : Lv = some L)
    (h : a + b = s + off) (hkL : L + k = S + off) :
    Functions.leN.apply kv (some a) = Functions.leN.apply (some b) Lv := by
  have e : s = S := Option.some.inj (hs.symm.trans hS)
  subst e; subst hk; subst hL; simp [Function2.apply, Functions.leN]; omega
theorem gt_distance (hs : sv = some s) (hS : sv = some S) (hk : kv = some k) (hL : Lv = some L)
    (h : a + b = s + off) (hkL : L + k = S + off) :
    Functions.ltN.apply kv (some a) = Functions.ltN.apply (some b) Lv := by
  have e : s = S := Option.some.inj (hs.symm.trans hS)
  subst e; subst hk; subst hL; simp [Function2.apply, Functions.ltN]; omega

/-! Beyond the ceiling the test holds or fails at every state up to it. -/

theorem lt_beyond (hs : sv = some s) (hS : sv = some S) (hk : kv = some k) (hL : Lv = some 0)
    (h : a + b = s + off) (hkL : S + off < k) :
    Functions.ltN.apply (some a) kv = Functions.leN.apply Lv (some b) := by
  have e : s = S := Option.some.inj (hs.symm.trans hS)
  subst e; subst hk; subst hL; simp [Function2.apply, Functions.ltN, Functions.leN]; omega
theorem le_beyond (hs : sv = some s) (hS : sv = some S) (hk : kv = some k) (hL : Lv = some 0)
    (h : a + b = s + off) (hkL : S + off < k) :
    Functions.leN.apply (some a) kv = Functions.leN.apply Lv (some b) := by
  have e : s = S := Option.some.inj (hs.symm.trans hS)
  subst e; subst hk; subst hL; simp [Function2.apply, Functions.leN]; omega
theorem ge_beyond (hs : sv = some s) (hS : sv = some S) (hk : kv = some k) (hL : Lv = some 0)
    (h : a + b = s + off) (hkL : S + off < k) :
    Functions.leN.apply kv (some a) = Functions.ltN.apply (some b) Lv := by
  have e : s = S := Option.some.inj (hs.symm.trans hS)
  subst e; subst hk; subst hL; simp [Function2.apply, Functions.ltN, Functions.leN]; omega
theorem gt_beyond (hs : sv = some s) (hS : sv = some S) (hk : kv = some k) (hL : Lv = some 0)
    (h : a + b = s + off) (hkL : S + off < k) :
    Functions.ltN.apply kv (some a) = Functions.ltN.apply (some b) Lv := by
  have e : s = S := Option.some.inj (hs.symm.trans hS)
  subst e; subst hk; subst hL; simp [Function2.apply, Functions.ltN]; omega
end

/-! The cast to ℤ of a polynomial of the state up to the ceiling, read on the
distance: the same polynomial of c - b on ℤ, as casts move into sums and
products. -/

section
variable {sv : Option ℕ} {cv mv : Option ℤ} {s S off a b : ℕ} {C : ℤ}

theorem cast_distance (hs : sv = some s) (hS : sv = some S) (hc : cv = some C) (hm : mv = some (-1))
    (h : a + b = s + off) (hC : C = ((S + off : ℕ) : ℤ)) :
    Functions.castNZ.apply (some a) = Functions.addZ.apply cv (Functions.mulZ.apply mv (Functions.castNZ.apply (some b))) := by
  have e : s = S := Option.some.inj (hs.symm.trans hS)
  subst e; subst hc; subst hm; subst hC
  simp [Function1.apply, Function2.apply, Functions.castNZ, Functions.addZ, Functions.mulZ]; omega
end

theorem cast_add (x y : Option ℕ) :
    Functions.castNZ.apply (Functions.addN.apply x y) = Functions.addZ.apply (Functions.castNZ.apply x) (Functions.castNZ.apply y) := by
  cases x <;> cases y <;> simp [Function1.apply, Function2.apply, Functions.castNZ, Functions.addN, Functions.addZ]

theorem cast_mul (x y : Option ℕ) :
    Functions.castNZ.apply (Functions.mulN.apply x y) = Functions.mulZ.apply (Functions.castNZ.apply x) (Functions.castNZ.apply y) := by
  cases x <;> cases y <;> simp [Function1.apply, Function2.apply, Functions.castNZ, Functions.mulN, Functions.mulZ]

theorem cast_literal {kv : Option ℕ} {Kv : Option ℤ} {k : ℕ} (hk : kv = some k) (hK : Kv = some (k : ℤ)) :
    Functions.castNZ.apply kv = Kv := by
  subst hk; subst hK; simp [Function1.apply, Functions.castNZ]

#qsym_check_axioms solve_ceiling
#qsym_check_axioms threshold
#qsym_check_axioms not_ascent
#qsym_check_axioms call
#qsym_check_axioms step_call
#qsym_check_axioms branch_congr
#qsym_check_axioms pred
#qsym_check_axioms leaf
#qsym_check_axioms solve
#qsym_check_axioms zero_left
#qsym_check_axioms zero_right
#qsym_check_axioms irrelevant
#qsym_check_axioms le_weaken_right
#qsym_check_axioms le_weaken_left
#qsym_check_axioms bound_lt
#qsym_check_axioms bound_not_le
#qsym_check_axioms bound_not_lt
#qsym_check_axioms sub_defined
#qsym_check_axioms succ_sub_defined
#qsym_check_axioms lt_distance
#qsym_check_axioms le_distance
#qsym_check_axioms ge_distance
#qsym_check_axioms gt_distance
#qsym_check_axioms lt_beyond
#qsym_check_axioms le_beyond
#qsym_check_axioms ge_beyond
#qsym_check_axioms gt_beyond
#qsym_check_axioms cast_distance
#qsym_check_axioms cast_add
#qsym_check_axioms cast_mul
#qsym_check_axioms cast_literal
#qsym_check_axioms guard_and_left
#qsym_check_axioms guard_and_right
#qsym_check_axioms and_self
#qsym_check_axioms or_self
#qsym_check_axioms bound_defined
#qsym_check_axioms guard_none
#qsym_check_axioms guard_defined
#qsym_check_axioms guard_operand_left
#qsym_check_axioms guard_operand_right
#qsym_check_axioms absorb_left
#qsym_check_axioms absorb_right
#qsym_check_axioms guard_member_some
#qsym_check_axioms guard_and_defined_left
#qsym_check_axioms guard_and_defined_right

end QSym.Ascent
