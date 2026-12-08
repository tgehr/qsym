import QSym.Expr
import QSym.Domain
import QSym.Recursion
import QSym.Distribution

namespace QSym.Binding

inductive Dimension where
  | literal : ℕ → Dimension
  | bound : ℕ → Dimension
  | add : Dimension → Dimension → Dimension
  | mul : Dimension → Dimension → Dimension
  | pow : Dimension → Dimension → Dimension
  deriving DecidableEq

def Dimension.eval (ρ : ℕ → ℕ) : Dimension → ℕ
  | .literal n => n
  | .bound i => ρ i
  | .add a b => a.eval ρ + b.eval ρ
  | .mul a b => a.eval ρ * b.eval ρ
  | .pow a b => a.eval ρ ^ b.eval ρ

inductive Family where
  | unit
  | scalar : QSym.Ty → Family
  | pair : Family → Family → Family
  | vector : Family → Dimension → Family
  | arrow : Family → Family → Family
  | piNat : Family → Family
  | set : Family → Family
  | distribution : Family → Family
  | type
  | empty
  deriving DecidableEq

inductive Ty where
  | unit
  | scalar : QSym.Ty → Ty
  | pair : Ty → Ty → Ty
  | vector : Ty → ℕ → Ty
  | arrow : Ty → Ty → Ty
  | piNat : Family → Ty
  | set : Ty → Ty
  | distribution : Ty → Ty
  | type
  | empty
  deriving DecidableEq

instance : Nonempty Ty := ⟨.unit⟩

abbrev Family.denote (ρ : ℕ → ℕ) : Family → Type
  | .empty => Empty
  | .unit => Unit
  | .scalar s => s.denote
  | .pair a b => a.denote ρ × b.denote ρ
  | .vector a n => Fin (n.eval ρ) → a.denote ρ
  | .arrow a b => a.denote ρ → Option (b.denote ρ)
  | .piNat b => (n : ℕ) → Option (b.denote (fun i => if i = 0 then n else ρ (i-1)))
  | .set a => Set (a.denote ρ)
  | .distribution a => Distribution.D (a.denote ρ)
  | .type => Ty

abbrev Ty.denote : Ty → Type
  | .empty => Empty
  | .unit => Unit
  | .scalar s => s.denote
  | .pair a b => a.denote × b.denote
  | .vector a n => Fin n → a.denote
  | .arrow a b => a.denote → Option b.denote
  | .piNat b => (n : ℕ) → Option (b.denote (fun _ => n))
  | .set a => Set a.denote
  | .distribution a => Distribution.D a.denote
  | .type => Ty

abbrev Globals := (a : Ty) → [Nonempty a.denote] → Nat → a.denote

noncomputable def Globals.choose : Globals := fun _ h _ => Classical.choice h

theorem bind_empty (v : Option Empty) (f : Empty → Option α) : v.bind f = none := by
  cases v with
  | none => rfl
  | some x => exact x.elim

inductive Var : List Ty → Ty → Type where
  | here : Var (a :: Γ) a
  | there : Var Γ a → Var (b :: Γ) a

abbrev Env (Γ : List Ty) := {a : Ty} → Var Γ a → Option a.denote

def Env.cons (x : Option a.denote) (ρ : Env Γ) : Env (a :: Γ)
  | _, .here => x
  | _, .there v => ρ v

-- Strict in the condition, with exactly one selected branch, for any result type.
def conditionalValue {α : Type} (p : Option Bool) (x y : Option α) : Option α :=
  p.bind (fun b => if b then x else y)

theorem conditional_congr {α : Type} {p q : Option Bool} {x x' y y' : Option α}
    (hp : p = q) (hx : x = x') (hy : y = y') :
    conditionalValue p x y = conditionalValue q x' y' := by
  cases hp; cases hx; cases hy; rfl

inductive Expr : List Ty → Ty → Type where
  | var : Var Γ a → Expr Γ a
  | scalar : QSym.Expr s → Expr Γ (.scalar s)
  | constant : Option a.denote → Expr Γ a
  | unary : (Option a.denote → Option b.denote) → Expr Γ a → Expr Γ b
  | binary : (Option a.denote → Option b.denote → Option c.denote) →
      Expr Γ a → Expr Γ b → Expr Γ c
  | conditional : Expr Γ (.scalar .bool) → Expr Γ a → Expr Γ a → Expr Γ a
  | lam : Expr (a :: Γ) b → Expr Γ (.arrow a b)
  | set : Expr (a :: Γ) (.scalar .bool) → Expr Γ (.set a)
  | app : Expr Γ (.arrow a b) → Expr Γ a → Expr Γ b
  | seq : Expr Γ a → Expr Γ b → Expr Γ b

noncomputable def Expr.eval (ξ : QSym.Env) (ρ : Env Γ) : Expr Γ a → Option a.denote
  | .var v => ρ v
  | .scalar term => term.eval ξ
  | .constant v => v
  | .unary f x => f (x.eval ξ ρ)
  | .binary f x y => f (x.eval ξ ρ) (y.eval ξ ρ)
  | .conditional p x y => conditionalValue (p.eval ξ ρ) (x.eval ξ ρ) (y.eval ξ ρ)
  | .lam b => some (fun x => b.eval ξ (ρ.cons (some x)))
  | .set p => some {x | p.eval ξ (ρ.cons (some x)) = some true}
  | .app f x => (f.eval ξ ρ).bind (fun g => (x.eval ξ ρ).bind g)
  | .seq x y => (x.eval ξ ρ).bind (fun _ => y.eval ξ ρ)

def definedValue {α : Type} (x : Option α) : Option Bool := some x.isSome

def holdsValue (p : Option Bool) : Option Bool := some (p == some true)

noncomputable def inputDomain {α β : Type} (f : Option (α → Option β)) : Option (Set α) :=
  some {x | (f.bind (fun g => g x)).isSome}

noncomputable def memberValue {α : Type} (s : Option (Set α)) (x : Option α) : Option Bool := by
  classical
  exact s.bind (fun p => x.map (fun v => decide (v ∈ p)))

noncomputable def subsetValue {α : Type} (s t : Option (Set α)) : Option Bool := by
  classical
  exact s.bind (fun a => t.map (fun b => decide (a ⊆ b)))

def guardValue {α : Type} (p : Option Bool) (x : Option α) : Option α :=
  if p == some true then x else none

theorem le_of_lt_true {a b : Option ℝ} (h : Value.lt a b = some true) : Value.le a b = some true := by
  cases a with
  | none => contradiction
  | some a =>
    cases b with
    | none => contradiction
    | some b =>
      have hab : a < b := by simpa [Value.lt] using h
      simp [Value.le, hab.le]

theorem defined_of_lt_true {a b : Option ℝ} (h : Value.lt a b = some true) :
    definedValue a = some true ∧ definedValue b = some true := by
  cases a <;> cases b <;> simp_all [Value.lt, definedValue]

theorem defined_of_le_true {a b : Option ℝ} (h : Value.le a b = some true) :
    definedValue a = some true ∧ definedValue b = some true := by
  cases a <;> cases b <;> simp_all [Value.le, definedValue]

private noncomputable abbrev apart (a b : Option ℝ) :=
  Value.nonzero (Value.add a (Value.mul (some ((-1:ℤ):ℝ)) b))

private theorem apart_some (x y : ℝ) : apart (some x) (some y) = some (decide (x ≠ y)) := by
  by_cases h : x = y
  · subst y; simp [apart, Value.nonzero, Value.add, Value.mul]
  · have ne : x + -y ≠ 0 := by simpa only [← sub_eq_add_neg] using sub_ne_zero.mpr h
    simp [apart, Value.nonzero, Value.add, Value.mul, h, ne]

theorem mask_closed_open {α : Type} [Zero α] (a b : Option ℝ) (v : Option α) :
    Value.mask (Value.le a b) (guardValue (Value.lt a b) v) =
      guardValue (apart a b) (Value.mask (Value.lt a b) v) := by
  cases a with
  | none => rfl
  | some x =>
    cases b with
    | none => rfl
    | some y =>
      rw [apart_some]
      rcases lt_trichotomy x y with h | rfl | h
      · simp [Value.le, Value.lt, guardValue, Value.mask, h, h.le, h.ne]
      · simp [Value.le, Value.lt, guardValue, Value.mask]
      · simp [Value.le, Value.lt, guardValue, Value.mask, not_le_of_gt h, not_lt_of_ge h.le, h.ne']

theorem mask_closed_open_zero (a b zero : Option ℝ) (hz : zero = some 0) :
    Value.mask (Value.le a b) (guardValue (Value.lt a b) zero) = guardValue (apart a b) zero := by
  rw [mask_closed_open, hz]
  cases a with
  | none => rfl
  | some x =>
    cases b with
    | none => rfl
    | some y => by_cases h : x < y <;> simp [Value.lt, h, Value.mask]

theorem guard_of_true {p : Option Bool} (v : Option α) (h : p = some true) : guardValue p v = v :=
  h ▸ rfl

/-- A mask can discard a payload guard when its predicate entails that guard
at each input. This also applies when the payload is partial. -/
theorem mask_guard_implication {α β : Type} [Zero β] (p q : α → Option Bool) (v : α → Option β)
    (h : some (fun x => Value.or (Value.not (p x)) (q x)) = some (fun _ : α => some true)) :
    some (fun x => Value.mask (p x) (guardValue (q x) (v x))) =
      some (fun x => Value.mask (p x) (v x)) := by
  apply congrArg some
  funext x
  apply Value.UnderMask.sound
  intro active
  apply guard_of_true
  simpa [active, Value.not, Value.or] using congrFun (Option.some.inj h) x

theorem atInput_guard (p : Option Bool) {x : α} {v : Option α} (h : Recursion.AtInput x v) :
    Recursion.AtInput x (guardValue p v) := by
  cases p with
  | none => exact .inl rfl
  | some b => cases b with
    | false => exact .inl rfl
    | true => exact h

theorem atInput_conditional (p : Option Bool) {x : α} {a b : Option α}
    (ha : Recursion.AtInput x a) (hb : Recursion.AtInput x b) :
    Recursion.AtInput x (conditionalValue p a b) := by
  cases p with
  | none => exact .inl rfl
  | some v => cases v with
    | false => exact hb
    | true => exact ha

theorem mask_choice_missing {α : Type} [AddZeroClass α] (add : Option α → Option α → Option α)
    (ha : add = Value.add) (p : Option Bool) (v : Option α) (swap neg : Bool) :
    let yes := if neg then Value.not p else p
    let no := if neg then p else Value.not p
    let live := Value.mask yes v
    let missing := Value.mask no (none : Option α)
    (if swap then add missing live else add live missing) = guardValue yes v := by
  subst add
  cases p with
  | none => cases swap <;> cases neg <;> rfl
  | some b => cases b <;> cases swap <;> cases neg <;> cases v <;>
      simp [Value.add, Value.not, Value.mask, guardValue]

theorem guard_branch {α : Type} (p : Option Bool) (x : Option α) :
    guardValue p x = p.bind (fun b => if b then x else none) := by
  cases p with
  | none => rfl
  | some b => cases b <;> rfl

def typeEqValue (x y : Option Ty) : Option Bool :=
  x.bind (fun a => y.map (fun b => decide (a = b)))

noncomputable def equalValue {α : Type} (x y : Option α) : Option Bool := by
  classical
  exact x.bind (fun a => y.map (fun b => decide (a = b)))

abbrev Expr.defined (x : Expr Γ a) : Expr Γ (.scalar .bool) := .unary definedValue x
abbrev Expr.holds (p : Expr Γ (.scalar .bool)) : Expr Γ (.scalar .bool) := .unary holdsValue p
noncomputable abbrev Expr.domain (f : Expr Γ (.arrow a b)) : Expr Γ (.set a) := .unary inputDomain f
noncomputable abbrev Expr.mem (s : Expr Γ (.set a)) (x : Expr Γ a) : Expr Γ (.scalar .bool) :=
  .binary memberValue s x
noncomputable abbrev Expr.subset (s t : Expr Γ (.set a)) : Expr Γ (.scalar .bool) :=
  .binary subsetValue s t
abbrev Expr.guard (p : Expr Γ (.scalar .bool)) (x : Expr Γ a) : Expr Γ a :=
  .binary guardValue p x

abbrev Renaming (Γ Δ : List Ty) := {a : Ty} → Var Γ a → Var Δ a

def Renaming.lift (r : Renaming Γ Δ) : Renaming (a :: Γ) (a :: Δ)
  | _, .here => .here
  | _, .there v => .there (r v)

def Expr.rename (r : Renaming Γ Δ) : Expr Γ a → Expr Δ a
  | .var v => .var (r v)
  | .scalar term => .scalar term
  | .constant v => .constant v
  | .unary f x => .unary f (x.rename r)
  | .binary f x y => .binary f (x.rename r) (y.rename r)
  | .conditional p x y => .conditional (p.rename r) (x.rename r) (y.rename r)
  | .lam b => .lam (b.rename r.lift)
  | .set p => .set (p.rename r.lift)
  | .app f x => .app (f.rename r) (x.rename r)
  | .seq x y => .seq (x.rename r) (y.rename r)

theorem Expr.eval_rename (e : Expr Γ a) (r : Renaming Γ Δ) (ξ : QSym.Env) (ρ : Env Δ) :
    (e.rename r).eval ξ ρ = e.eval ξ (fun v => ρ (r v)) := by
  induction e generalizing Δ with
  | var v => rfl
  | scalar term => rfl
  | constant v => rfl
  | unary f x ih => simp only [rename, eval, ih]
  | binary f x y ihx ihy => simp only [rename, eval, ihx, ihy]
  | conditional p x y ihp ihx ihy => simp only [rename, eval, ihp, ihx, ihy]
  | app f x ihf ihx => simp only [rename, eval, ihf, ihx]
  | seq x y ihx ihy => simp only [rename, eval, ihx, ihy]
  | lam b ih =>
    simp only [rename, eval]
    congr 1
    funext x
    rw [ih]
    congr 1
    funext s v
    cases v <;> rfl

  | set b ih =>
    simp only [rename, eval]
    congr 1
    funext x
    dsimp only [setOf]
    rw [ih]
    congr 2
    funext s v
    cases v <;> rfl

abbrev Substitution (Γ Δ : List Ty) := {a : Ty} → Var Γ a → Expr Δ a

def Substitution.lift (σ : Substitution Γ Δ) : Substitution (a :: Γ) (a :: Δ)
  | _, .here => .var .here
  | _, .there v => (σ v).rename Var.there

def Expr.subst (σ : Substitution Γ Δ) : Expr Γ a → Expr Δ a
  | .var v => σ v
  | .scalar term => .scalar term
  | .constant v => .constant v
  | .unary f x => .unary f (x.subst σ)
  | .binary f x y => .binary f (x.subst σ) (y.subst σ)
  | .conditional p x y => .conditional (p.subst σ) (x.subst σ) (y.subst σ)
  | .lam b => .lam (b.subst σ.lift)
  | .set p => .set (p.subst σ.lift)
  | .app f x => .app (f.subst σ) (x.subst σ)
  | .seq x y => .seq (x.subst σ) (y.subst σ)

theorem Expr.eval_subst (e : Expr Γ a) (σ : Substitution Γ Δ) (ξ : QSym.Env) (ρ : Env Δ) :
    (e.subst σ).eval ξ ρ = e.eval ξ (fun v => (σ v).eval ξ ρ) := by
  induction e generalizing Δ with
  | var v => rfl
  | scalar term => rfl
  | constant v => rfl
  | unary f x ih => simp only [subst, eval, ih]
  | binary f x y ihx ihy => simp only [subst, eval, ihx, ihy]
  | conditional p x y ihp ihx ihy => simp only [subst, eval, ihp, ihx, ihy]
  | app f x ihf ihx => simp only [subst, eval, ihf, ihx]
  | seq x y ihx ihy => simp only [subst, eval, ihx, ihy]
  | lam b ih =>
    simp only [subst, eval]
    congr 1
    funext x
    rw [ih]
    congr 1
    funext s v
    cases v with
    | here => rfl
    | there v => exact eval_rename (σ v) Var.there ξ (ρ.cons (some x))

  | set b ih =>
    simp only [subst, eval]
    congr 1
    funext x
    dsimp only [setOf]
    rw [ih]
    congr 2
    funext s v
    cases v with
    | here => rfl
    | there v => exact eval_rename (σ v) Var.there ξ (ρ.cons (some x))

def Substitution.single (x : Expr Γ a) : Substitution (a :: Γ) Γ
  | _, .here => x
  | _, .there v => .var v

def Expr.beta (b : Expr (a :: Γ) c) (x : Expr Γ a) : Expr Γ c :=
  .seq x (b.subst (Substitution.single x))

theorem Expr.eval_beta (b : Expr (a :: Γ) c) (x : Expr Γ a) (ξ : QSym.Env) (ρ : Env Γ) :
    (Expr.app (.lam b) x).eval ξ ρ = (b.beta x).eval ξ ρ := by
  change (x.eval ξ ρ).bind (fun v => b.eval ξ (ρ.cons (some v))) =
    (x.eval ξ ρ).bind (fun _ => (b.subst (Substitution.single x)).eval ξ ρ)
  rw [eval_subst]
  cases h : x.eval ξ ρ with
  | none => rfl
  | some v =>
    change b.eval ξ (ρ.cons (some v)) = b.eval ξ (fun w => (Substitution.single x w).eval ξ ρ)
    apply congrArg (fun (env : Env (a :: Γ)) => b.eval ξ env)
    funext s w
    cases w <;> simp [Env.cons, Substitution.single, eval, h]

/-- Apply the unfolding equation at the actual argument. Substituting both
binders before simplification keeps recursive calls in untaken branches lazy. -/
theorem Expr.eval_unroll_app (f : Expr Γ (.arrow a b)) (body : Expr (a :: .arrow a b :: Γ) b)
    (x : Expr Γ a) (ξ : QSym.Env) (ρ : Env Γ) {g : a.denote → Option b.denote}
    (hf : f.eval ξ ρ = some g)
    (hu : f.eval ξ ρ = (Expr.app (.lam (.lam body)) f).eval ξ ρ) :
    (Expr.app f x).eval ξ ρ = ((body.subst (Substitution.lift (Substitution.single f))).beta x).eval ξ ρ := by
  have he := hu.trans (Expr.eval_beta (.lam body) f ξ ρ)
  change f.eval ξ ρ = (f.eval ξ ρ).bind (fun _ =>
    (Expr.lam (body.subst (Substitution.lift (Substitution.single f)))).eval ξ ρ) at he
  rw [hf, Option.some_bind] at he
  exact (congrArg (fun k : Option (a.denote → Option b.denote) =>
    k.bind (fun v => (x.eval ξ ρ).bind v)) (hf.trans he)).trans
      (Expr.eval_beta (body.subst (Substitution.lift (Substitution.single f))) x ξ ρ)

theorem defined_unary_iff {x : Option α} {y : Option β} (h : Value.Defined y ↔ Value.Defined x) :
    definedValue y = definedValue x := by
  cases x <;> cases y <;> simp_all [Value.Defined, definedValue]

theorem defined_binary_iff {x : Option α} {y : Option β} {z : Option γ}
    (h : Value.Defined z ↔ Value.Defined x ∧ Value.Defined y) :
    definedValue z = Value.and (definedValue x) (definedValue y) := by
  cases x <;> cases y <;> cases z <;> simp_all [Value.Defined, definedValue, Value.and]

theorem defined_total_function1 (f : Function1 α β) (ht : ∀ a, f.domain a) (x : Option α) :
    definedValue (f.apply x) = definedValue x :=
  defined_unary_iff ⟨f.defined_arg x, f.total ht x⟩

theorem defined_total_function2 (f : Function2 α β γ) (ht : ∀ a b, f.domain a b) (x : Option α) (y : Option β) :
    definedValue (f.apply x y) = Value.and (definedValue x) (definedValue y) :=
  defined_binary_iff ⟨fun h => ⟨f.defined_left x y h, f.defined_right x y h⟩,
    fun h => f.total ht x y h.1 h.2⟩

/-- Forming a value may leave evaluation of its contents to a later observer. -/
theorem defined_unary_constructor (op : Option α → Option β) (absent : (op none).isSome = false)
    (present : ∀ x, (op (some x)).isSome = true) (x : Option α) :
    definedValue (op x) = definedValue x := by
  cases x with
  | none => exact congrArg some absent
  | some x => exact congrArg some (present x)

theorem defined_binary_constructor (op : Option α → Option β → Option γ)
    (left : ∀ y, (op none y).isSome = false) (right : ∀ x, (op (some x) none).isSome = false)
    (present : ∀ x y, (op (some x) (some y)).isSome = true) (x : Option α) (y : Option β) :
    definedValue (op x y) = Value.and (definedValue x) (definedValue y) := by
  cases x with
  | none => exact congrArg some (left y)
  | some x => cases y with
    | none => exact congrArg some (right x)
    | some y => exact congrArg some (present x y)

theorem defined_binary_data (op : α → β → γ) (a : Option α) (b : Option β) :
    definedValue (a.bind (fun x => b.map (op x))) = Value.and (definedValue a) (definedValue b) := by
  cases a <;> cases b <;> rfl

inductive Reduction : {Γ : List Ty} → {a : Ty} → Expr Γ a → Expr Γ a → Prop where
  | refl (e : Expr Γ a) : Reduction e e
  | ofEq {x y : Expr Γ a} : (∀ ξ ρ, x.eval ξ ρ = y.eval ξ ρ) → Reduction x y
  | trans {x y z : Expr Γ a} : Reduction x y → Reduction y z → Reduction x z
  | beta (b : Expr (a :: Γ) c) (x : Expr Γ a) : Reduction (.app (.lam b) x) (b.beta x)
  | unary {a b : Ty} {x y : Expr Γ a} (f : Option a.denote → Option b.denote) : Reduction x y →
      Reduction (.unary f x) (.unary f y)
  | binary {a b c : Ty} {x x' : Expr Γ a} {y y' : Expr Γ b}
      (f : Option a.denote → Option b.denote → Option c.denote) :
      Reduction x x' → Reduction y y' → Reduction (.binary f x y) (.binary f x' y')
  | conditional {p p' : Expr Γ (.scalar .bool)} {x x' y y' : Expr Γ a} :
      Reduction p p' → Reduction x x' → Reduction y y' →
      Reduction (.conditional p x y) (.conditional p' x' y')
  | lam {b b' : Expr (a :: Γ) c} : Reduction b b' → Reduction (.lam b) (.lam b')
  | set {p p' : Expr (a :: Γ) (.scalar .bool)} : Reduction p p' → Reduction (.set p) (.set p')
  | app {f f' : Expr Γ (.arrow a b)} {x x' : Expr Γ a} :
      Reduction f f' → Reduction x x' → Reduction (.app f x) (.app f' x')
  | seq {x x' : Expr Γ a} {y y' : Expr Γ b} :
      Reduction x x' → Reduction y y' → Reduction (.seq x y) (.seq x' y')
  | seqScalar (term : QSym.Expr s) (y : Expr Γ a)
      (h : ∀ ξ, Value.Defined (term.eval ξ)) : Reduction (.seq (.scalar term) y) y
  | seqLam (b : Expr (a :: Γ) c) (y : Expr Γ d) : Reduction (.seq (.lam b) y) y
  | seqSelf (x : Expr Γ a) : Reduction (.seq x x) x

theorem Reduction.sound {x y : Expr Γ a} (h : Reduction x y) (ξ : QSym.Env) (ρ : Env Γ) :
    x.eval ξ ρ = y.eval ξ ρ := by
  induction h with
  | refl => rfl
  | ofEq h => exact h ξ ρ
  | trans _ _ ih₁ ih₂ => exact (ih₁ ρ).trans (ih₂ ρ)
  | beta b x => exact Expr.eval_beta b x ξ ρ
  | unary f _ ih => exact congrArg f (ih ρ)
  | binary f _ _ ihx ihy => exact congrArg₂ f (ihx ρ) (ihy ρ)
  | conditional _ _ _ ihp ihx ihy => exact conditional_congr (ihp ρ) (ihx ρ) (ihy ρ)
  | lam _ ih => exact congrArg some (funext (fun x => ih (ρ.cons (some x))))
  | set _ ih =>
    simp only [Expr.eval]
    congr 1
    funext x
    dsimp only [setOf]
    rw [ih]
  | app _ _ ihf ihx => simp only [Expr.eval, ihf ρ, ihx ρ]
  | seq _ _ ihx ihy => simp only [Expr.eval, ihx ρ, ihy ρ]
  | seqScalar term y h =>
    obtain ⟨v, hv⟩ := h ξ
    simp only [Expr.eval, hv]
    rfl
  | seqLam => rfl
  | seqSelf x => cases h : x.eval ξ ρ <;> simp [Expr.eval, h]

theorem Reduction.defined {x y : Expr Γ a} (h : Reduction x y) (ξ : QSym.Env) (ρ : Env Γ) :
    Value.Defined (x.eval ξ ρ) ↔ Value.Defined (y.eval ξ ρ) :=
  (h.sound ξ ρ) ▸ Iff.rfl

theorem Expr.defined_lam (b : Expr (a :: Γ) c) (ξ : QSym.Env) (ρ : Env Γ) :
    Value.Defined ((Expr.lam b).eval ξ ρ) := ⟨_, rfl⟩

theorem Expr.defined_app (f : Expr Γ (.arrow a b)) (x : Expr Γ a) (ξ : QSym.Env) (ρ : Env Γ) :
    Value.Defined ((Expr.app f x).eval ξ ρ) ↔
      ∃ g v, f.eval ξ ρ = some g ∧ x.eval ξ ρ = some v ∧ Value.Defined (g v) := by
  cases hf : f.eval ξ ρ <;> cases hx : x.eval ξ ρ <;>
    simp [eval, hf, hx, Value.Defined]

theorem Reduction.domainLam (b : Expr (a :: Γ) c) :
    Reduction (.domain (.lam b)) (.set (.defined b)) := .ofEq (by
  intro ξ ρ
  simp only [Expr.eval, inputDomain, definedValue, Option.bind_some]
  congr 1
  ext x
  simp)

theorem Reduction.memberSet (p : Expr (a :: Γ) (.scalar .bool)) (x : Expr Γ a) :
    Reduction (.mem (.set p) x) (.seq x (.holds (p.subst (Substitution.single x)))) := .ofEq (by
  classical
  intro ξ ρ
  simp only [Expr.eval, memberValue, Option.bind_some, Expr.eval_subst]
  cases hx : x.eval ξ ρ with
  | none => rfl
  | some v =>
    have he : (fun {s} (w : Var (a :: Γ) s) => (Substitution.single x w).eval ξ ρ) =
        (fun {s} w => (ρ.cons (some v)) w) := by
      funext s w
      cases w <;> simp [Substitution.single, Expr.eval, Env.cons, hx]
    rw [he]
    simp only [holdsValue, Option.map_some, Option.bind_some, Option.some.injEq]
    simp only [Option.bind, Option.map]
    cases hp : p.eval ξ (ρ.cons (some v)) with
    | none => simp [hp]
    | some b => cases b <;> simp [hp])

theorem Reduction.seqMissing (x : Expr Γ a) :
    Reduction (.seq x (.constant (a := b) none)) (.constant none) := .ofEq (by
  intro ξ ρ
  cases h : x.eval ξ ρ <;> simp [Expr.eval, h])

theorem Reduction.guardMissing (p : Expr Γ (.scalar .bool)) :
    Reduction (.guard p (.constant (a := a) none)) (.constant none) := .ofEq (by
  intro ξ ρ
  change guardValue (p.eval ξ ρ) none = _
  cases p.eval ξ ρ with
  | none => rfl
  | some v => cases v <;> rfl)

/-- A literal right operand may determine the result, but the left operand
is still evaluated first. -/
theorem Reduction.boolRight (disjoin b : Bool) (p : Expr Γ (.scalar .bool)) :
    Reduction (.binary (if disjoin then Value.or else Value.and) p (.scalar (.bool b)))
      (if disjoin == b then .seq p (.scalar (.bool b)) else p) := .ofEq (by
  intro ξ ρ
  cases h : p.eval ξ ρ with
  | none => cases disjoin <;> cases b <;> simp [Expr.eval, QSym.Expr.eval, Value.or, Value.and, h]
  | some v => cases disjoin <;> cases b <;> cases v <;> simp [Expr.eval, QSym.Expr.eval, Value.or, Value.and, h])

theorem Reduction.boolMissingRight (disjoin : Bool) (p : Expr Γ (.scalar .bool)) :
    Reduction (.binary (if disjoin then Value.or else Value.and) p (.constant (a := .scalar .bool) none))
      (.guard (if disjoin then p else .unary Value.not p) (.scalar (.bool disjoin))) := .ofEq (by
  intro ξ ρ
  cases h : p.eval ξ ρ with
  | none => cases disjoin <;> simp [Expr.eval, QSym.Expr.eval, guardValue, Value.or, Value.and, Value.not, h]
  | some v => cases disjoin <;> cases v <;> simp [Expr.eval, QSym.Expr.eval, guardValue, Value.or, Value.and, Value.not, h])

theorem Reduction.seqGuard (x : Expr Γ a) (y : Expr Γ b) :
    Reduction (.seq x y) (.guard (.defined x) y) := .ofEq (by
  intro ξ ρ
  cases h : x.eval ξ ρ <;> simp [Expr.eval, definedValue, guardValue, h])

theorem Reduction.definedLam (b : Expr (a :: Γ) c) :
    Reduction (.defined (.lam b)) (.scalar (.bool true)) := .ofEq (fun _ _ => rfl)

theorem Reduction.definedSet (p : Expr (a :: Γ) (.scalar .bool)) :
    Reduction (.defined (.set p)) (.scalar (.bool true)) := .ofEq (fun _ _ => rfl)

theorem Reduction.definedDomain (f : Expr Γ (.arrow a b)) :
    Reduction (.defined (.domain f)) (.scalar (.bool true)) := .ofEq (fun _ _ => rfl)

theorem Reduction.definedDefined (x : Expr Γ a) :
    Reduction (.defined (.defined x)) (.scalar (.bool true)) := .ofEq (fun _ _ => rfl)

theorem Reduction.definedHolds (x : Expr Γ (.scalar .bool)) :
    Reduction (.defined (.holds x)) (.scalar (.bool true)) := .ofEq (fun _ _ => rfl)

theorem Reduction.guardTrue (x : Expr Γ a) :
    Reduction (.guard (.scalar (.bool true)) x) x := .ofEq (fun _ _ => rfl)

theorem Reduction.definedGuardFalse (x : Expr Γ a) :
    Reduction (.defined (.guard (.scalar (.bool false)) x)) (.scalar (.bool false)) :=
  .ofEq (fun _ _ => rfl)

theorem Reduction.scalarDomain (x : QSym.Expr s) (d : QSym.Expr .bool)
    (h : ∀ ξ, Domain.Correct (x.eval ξ) (d.eval ξ)) :
    Reduction (Γ := Γ) (.defined (.scalar x)) (.scalar d) := .ofEq (fun ξ _ => (h ξ).symm)

theorem Reduction.appNowhere (x : Expr Γ a) :
    Reduction (.app (.lam (.constant (a := b) none)) x) (.constant none) :=
  .ofEq (fun ξ ρ => by simp [Expr.eval])

theorem Reduction.appBottom (f : Expr Γ (.arrow a b)) :
    Reduction (.app f (.constant none)) (.constant none) := .ofEq (by
  intro ξ ρ
  cases hf : f.eval ξ ρ <;> simp [Expr.eval, hf])

theorem Reduction.maskFalseQ (x : Expr Γ (.scalar .rational)) :
    Reduction (.binary Value.mask (.scalar (.bool false)) x) (.scalar (.rat (0 / 1))) := .ofEq (by
  intro ξ ρ
  simp [Expr.eval, QSym.Expr.eval, Value.mask])

theorem Reduction.maskFalseR (x : Expr Γ (.scalar .real)) :
    Reduction (.binary Value.mask (.scalar (.bool false)) x) (.scalar (.real 0)) := .ofEq (by
  intro ξ ρ
  simp [Expr.eval, QSym.Expr.eval, Value.mask])

theorem Reduction.maskFalseC (x : Expr Γ (.scalar .complex)) :
    Reduction (.binary Value.mask (.scalar (.bool false)) x) (.scalar (.complex 0 0)) := .ofEq (by
  intro ξ ρ
  simp [Expr.eval, QSym.Expr.eval, Value.mask])

theorem Reduction.appScalarUndefined (f : Expr Γ (.arrow (.scalar s) b)) (x : QSym.Expr s)
    (h : ∀ ξ, Domain.Correct (x.eval ξ) (some false)) :
    Reduction (.app f (.scalar x)) (.constant none) := .ofEq (by
  intro ξ ρ
  cases hx : x.eval ξ with
  | none => cases hf : f.eval ξ ρ <;> simp [Expr.eval, hx, hf]
  | some v => have hn := h ξ; simp [Domain.Correct, hx] at hn)

theorem Reduction.scalarHolds (x d : QSym.Expr .bool)
    (h : ∀ ξ, Domain.Correct (x.eval ξ) (d.eval ξ)) :
    Reduction (Γ := Γ) (.holds (.scalar x)) (.scalar (.and d x)) := .ofEq (by
  intro ξ ρ
  change holdsValue (x.eval ξ) = Value.and (d.eval ξ) (x.eval ξ)
  rw [h ξ]
  cases hx : x.eval ξ with
  | none => rfl
  | some v => cases v <;> rfl)

theorem holdsDomain (x d : Option Bool) (h : Domain.Correct x d) :
    holdsValue x = Value.and d x := by
  rw [h]
  cases x with
  | none => rfl
  | some v => cases v <;> rfl

theorem preserveDomain {α : Type} (x y : Option α) (d : Option Bool)
    (hd : Domain.Correct x d) (h : Value.Refines x y) : x = guardValue d y := by
  rw [hd]
  cases hx : x with
  | none => rfl
  | some v => simpa [hx, guardValue] using h.eq_of_defined ⟨v, hx⟩

theorem Reduction.scalarSimplify (x : QSym.Expr s) (d : QSym.Expr .bool) (y : QSym.Expr s)
    (hd : ∀ ξ, Domain.Correct (x.eval ξ) (d.eval ξ))
    (h : ∀ ξ, Value.Refines (x.eval ξ) (y.eval ξ)) :
    Reduction (Γ := Γ) (.scalar x) (.guard (.scalar d) (.scalar y)) :=
  .ofEq (fun ξ _ => preserveDomain _ _ _ (hd ξ) (h ξ))

theorem Reduction.subsetRefl (s : Expr Γ (.set a)) :
    Reduction (.subset s s) (.seq s (.scalar (.bool true))) := .ofEq (by
  intro ξ ρ
  cases hs : s.eval ξ ρ <;> simp [Expr.eval, QSym.Expr.eval, subsetValue, hs])

theorem Reduction.subsetEmpty (s : Expr Γ (.set a)) :
    Reduction (.subset (.set (.scalar (.bool false))) s) (.seq s (.scalar (.bool true))) := .ofEq (by
  intro ξ ρ
  cases hs : s.eval ξ ρ <;> simp [Expr.eval, QSym.Expr.eval, subsetValue, hs, Set.subset_def])

theorem Reduction.subsetUniv (s : Expr Γ (.set a)) :
    Reduction (.subset s (.set (.scalar (.bool true)))) (.seq s (.scalar (.bool true))) := .ofEq (by
  intro ξ ρ
  cases hs : s.eval ξ ρ <;> simp [Expr.eval, QSym.Expr.eval, subsetValue, hs, Set.subset_def])

theorem Reduction.subsetEmptyCarrier (p q : Expr (.empty :: Γ) (.scalar .bool)) :
    Reduction (.subset (.set p) (.set q)) (.scalar (.bool true)) := .ofEq (by
  intro ξ ρ
  simp [Expr.eval, QSym.Expr.eval, subsetValue, Set.subset_def])

theorem Reduction.equalEmptyCarrier (p q : Expr (.empty :: Γ) (.scalar .bool)) :
    Reduction (.binary (c := .scalar .bool) equalValue (.set p) (.set q)) (.scalar (.bool true)) := .ofEq (by
  intro ξ ρ
  simp [Expr.eval, QSym.Expr.eval, equalValue, Set.ext_iff])

theorem Reduction.subsetUnivEmpty {a : Ty} (w : a.denote) :
    Reduction (Γ := Γ) (.subset (a := a) (.set (.scalar (.bool true))) (.set (.scalar (.bool false))))
      (.scalar (.bool false)) := .ofEq (by
  intro ξ ρ
  letI : Nonempty a.denote := ⟨w⟩
  simp [Expr.eval, QSym.Expr.eval, subsetValue, Set.subset_def])

theorem Reduction.definedMember (s : Expr Γ (.set a)) (x : Expr Γ a) :
    Reduction (.defined (.mem s x)) (.binary Value.and (.defined s) (.defined x)) := .ofEq (by
  intro ξ ρ
  cases hs : s.eval ξ ρ <;> cases hx : x.eval ξ ρ <;>
    simp [Expr.eval, memberValue, definedValue, Value.and, hs, hx])

theorem Reduction.definedSubset (s t : Expr Γ (.set a)) :
    Reduction (.defined (.subset s t)) (.binary Value.and (.defined s) (.defined t)) := .ofEq (by
  intro ξ ρ
  cases hs : s.eval ξ ρ <;> cases ht : t.eval ξ ρ <;>
    simp [Expr.eval, subsetValue, definedValue, Value.and, hs, ht])

theorem Reduction.definedGuard (p : Expr Γ (.scalar .bool)) (x : Expr Γ a) :
    Reduction (.defined (.guard p x)) (.binary Value.and (.holds p) (.defined x)) := .ofEq (by
  intro ξ ρ
  cases hp : p.eval ξ ρ with
  | none => simp [Expr.eval, guardValue, holdsValue, definedValue, Value.and, hp]
  | some b => cases b <;> simp [Expr.eval, guardValue, holdsValue, definedValue, Value.and, hp])

theorem Reduction.definedApp (f : Expr Γ (.arrow a b)) (x : Expr Γ a) :
    Reduction (.defined (.app f x)) (.holds (.mem (.domain f) x)) := .ofEq (by
  intro ξ ρ
  cases hf : f.eval ξ ρ with
  | none => cases hx : x.eval ξ ρ <;>
      simp [Expr.eval, holdsValue, inputDomain, memberValue, definedValue, hf, hx]
  | some g => cases hx : x.eval ξ ρ with
    | none => simp [Expr.eval, holdsValue, inputDomain, memberValue, definedValue, hf, hx]
    | some v => cases hv : g v <;>
        simp [Expr.eval, holdsValue, inputDomain, memberValue, definedValue, hf, hx, hv])

theorem Reduction.memberDomain (f : Expr Γ (.arrow a b)) (x : Expr Γ a) :
    Reduction (.mem (.domain f) x) (.seq x (.defined (.app f x))) := .ofEq (by
  intro ξ ρ
  cases hf : f.eval ξ ρ with
  | none => cases hx : x.eval ξ ρ <;>
      simp [Expr.eval, inputDomain, memberValue, definedValue, hf, hx]
  | some g => cases hx : x.eval ξ ρ with
    | none => simp [Expr.eval, inputDomain, memberValue, definedValue, hf, hx]
    | some v => cases hv : g v <;>
        simp [Expr.eval, inputDomain, memberValue, definedValue, hf, hx, hv])

theorem Reduction.domainGuardFalse (f : Expr Γ (.arrow a b)) :
    Reduction (.domain (.guard (.scalar (.bool false)) f)) (.set (.scalar (.bool false))) := .ofEq (by
  intro ξ ρ
  simp [Expr.eval, QSym.Expr.eval, guardValue, inputDomain])

theorem Reduction.domainBottom {Γ : List Ty} :
    Reduction (.domain (.constant (Γ := Γ) (a := .arrow a b) none)) (.set (.scalar (.bool false))) := .ofEq (by
  intro ξ ρ
  simp [Expr.eval, QSym.Expr.eval, inputDomain])

theorem Reduction.definedNot (p : Expr Γ (.scalar .bool)) :
    Reduction (.defined (.unary (b := .scalar .bool) Value.not p)) (.defined p) := .ofEq (by
  intro ξ ρ
  cases hp : p.eval ξ ρ <;> simp [Expr.eval, Value.not, definedValue, hp])

theorem Reduction.lamPointwise {x y : Expr (a :: Γ) b}
    (h : ∀ (ξ : QSym.Env) (ρ : Env Γ) v, x.eval ξ (ρ.cons (some v)) = y.eval ξ (ρ.cons (some v))) :
    Reduction (.lam x) (.lam y) := .ofEq (by
  intro ξ ρ
  exact congrArg some (funext (h ξ ρ)))

theorem Reduction.setPointwise {x y : Expr (a :: Γ) (.scalar .bool)}
    (h : ∀ (ξ : QSym.Env) (ρ : Env Γ) v, x.eval ξ (ρ.cons (some v)) = y.eval ξ (ρ.cons (some v))) :
    Reduction (.set x) (.set y) := .ofEq (by
  intro ξ ρ
  simp only [Expr.eval]
  congr 1
  ext v
  change x.eval ξ (ρ.cons (some v)) = some true ↔ y.eval ξ (ρ.cons (some v)) = some true
  rw [h ξ ρ v])

theorem Reduction.guardAnd (p q : Expr Γ (.scalar .bool)) (x : Expr Γ a) :
    Reduction (.guard p (.guard q x)) (.guard (.binary Value.and p q) x) := .ofEq (by
  intro ξ ρ
  cases hp : p.eval ξ ρ with
  | none => simp [Expr.eval, guardValue, Value.and, hp]
  | some v => cases v <;> simp [Expr.eval, guardValue, Value.and, hp])

theorem Reduction.holdsGuard (p q : Expr Γ (.scalar .bool)) :
    Reduction (.holds (.guard p q)) (.binary Value.and (.holds p) (.holds q)) := .ofEq (by
  intro ξ ρ
  cases hp : p.eval ξ ρ with
  | none => simp [Expr.eval, guardValue, holdsValue, Value.and, hp]
  | some v => cases v <;> simp [Expr.eval, guardValue, holdsValue, Value.and, hp])

theorem Reduction.setHolds (p : Expr (a :: Γ) (.scalar .bool)) :
    Reduction (.set p) (.set (.holds p)) := .ofEq (by
  intro ξ ρ
  apply congrArg some
  ext v
  change p.eval ξ (ρ.cons (some v)) = some true ↔ holdsValue (p.eval ξ (ρ.cons (some v))) = some true
  simp [holdsValue])

theorem Reduction.typeEqSelf (x : Expr Γ .type) :
    Reduction (.binary typeEqValue x x) (.seq x (.scalar (.bool true))) := .ofEq (by
  intro ξ ρ
  cases hx : x.eval ξ ρ <;> simp [Expr.eval, QSym.Expr.eval, typeEqValue, hx])

theorem Reduction.equalSelf (x : Expr Γ a) :
    Reduction (.binary equalValue x x) (.seq x (.scalar (.bool true))) := .ofEq (by
  intro ξ ρ
  cases hx : x.eval ξ ρ <;> simp [Expr.eval, QSym.Expr.eval, equalValue, hx])

theorem Reduction.equalBottomLeft (x : Expr Γ a) :
    Reduction (.binary (c := .scalar .bool) equalValue (.constant (a := a) none) x) (.constant none) := .ofEq (fun _ _ => rfl)

theorem Reduction.equalBottomRight (x : Expr Γ a) :
    Reduction (.binary (c := .scalar .bool) equalValue x (.constant (a := a) none)) (.constant none) := .ofEq (by
  intro ξ ρ
  cases hx : x.eval ξ ρ <;> simp [Expr.eval, equalValue, hx])

theorem Reduction.definedEqual (x y : Expr Γ a) :
    Reduction (.defined (.binary (c := .scalar .bool) equalValue x y)) (.binary Value.and (.defined x) (.defined y)) := .ofEq (by
  intro ξ ρ
  cases hx : x.eval ξ ρ <;> cases hy : y.eval ξ ρ <;>
    simp [Expr.eval, equalValue, definedValue, Value.and, hx, hy])

theorem Reduction.equalUnivEmpty (v : a.denote) :
    Reduction (Γ := Γ)
      (.binary equalValue (.set (a := a) (.scalar (.bool true))) (.set (.scalar (.bool false))))
      (.scalar (.bool false)) := .ofEq (by
  intro ξ ρ
  letI : Nonempty a.denote := ⟨v⟩
  simp [Expr.eval, QSym.Expr.eval, equalValue, Set.univ_nonempty.ne_empty])

theorem Reduction.equalEmptyUniv (v : a.denote) :
    Reduction (Γ := Γ)
      (.binary equalValue (.set (a := a) (.scalar (.bool false))) (.set (.scalar (.bool true))))
      (.scalar (.bool false)) := .ofEq (by
  intro ξ ρ
  letI : Nonempty a.denote := ⟨v⟩
  simp [Expr.eval, QSym.Expr.eval, equalValue, Set.univ_nonempty.ne_empty.symm])

theorem Reduction.conditionalTrue (x y : Expr Γ a) :
    Reduction (.conditional (.scalar (.bool true)) x y) x := .ofEq (fun _ _ => rfl)

theorem Reduction.conditionalFalse (x y : Expr Γ a) :
    Reduction (.conditional (.scalar (.bool false)) x y) y := .ofEq (fun _ _ => rfl)

theorem Reduction.conditionalBottom (x y : Expr Γ a) :
    Reduction (.conditional (.constant none) x y) (.constant none) := .ofEq (fun _ _ => rfl)

theorem conditional_undefined (p : Option Bool) (x y : Option α)
    (h : Domain.Correct p (some false)) : conditionalValue p x y = none := by
  cases p <;> simp_all [Domain.Correct, conditionalValue]

theorem Reduction.conditionalSame (p : Expr Γ (.scalar .bool)) (x : Expr Γ a) :
    Reduction (.conditional p x x) (.seq p x) := .ofEq (by
  intro ξ ρ
  cases h : p.eval ξ ρ with
  | none => simp [Expr.eval, conditionalValue, h]
  | some b => cases b <;> simp [Expr.eval, conditionalValue, h])

theorem Reduction.definedConditional (p : Expr Γ (.scalar .bool)) (x y : Expr Γ a) :
    Reduction (.defined (.conditional p x y))
      (.holds (.conditional p (.defined x) (.defined y))) := .ofEq (by
  intro ξ ρ
  cases h : p.eval ξ ρ with
  | none => simp [Expr.defined, Expr.holds, Expr.eval, definedValue, holdsValue, conditionalValue, h]
  | some b => cases b <;> cases hx : x.eval ξ ρ <;> cases hy : y.eval ξ ρ <;>
      simp [Expr.defined, Expr.holds, Expr.eval, definedValue, holdsValue, conditionalValue, h, hx, hy])

theorem Reduction.conditionalBool (p x y : Expr Γ (.scalar .bool)) :
    Reduction (.conditional p x y)
      (.binary (a := .scalar .bool) (b := .scalar .bool) Value.or
        (.binary (a := .scalar .bool) (b := .scalar .bool) Value.and p x)
        (.binary (a := .scalar .bool) (b := .scalar .bool) Value.and
          (.unary (a := .scalar .bool) Value.not p) y)) := .ofEq (by
  intro ξ ρ
  cases hp : p.eval ξ ρ with
  | none => simp [Expr.eval, conditionalValue, Value.or, Value.and, Value.not, hp]
  | some b => cases b <;> cases hx : x.eval ξ ρ with
    | none => simp [Expr.eval, conditionalValue, Value.or, Value.and, Value.not, hp, hx]
    | some c => cases c <;> simp [Expr.eval, conditionalValue, Value.or, Value.and, Value.not, hp, hx])

-- Only bottom-preserving consumers commute with a partial condition.
theorem conditional_map {α β : Type} (f : Option α → Option β) (hf : f none = none)
    (p : Option Bool) (x y : Option α) :
    f (conditionalValue p x y) = conditionalValue p (f x) (f y) := by
  cases p with
  | none => exact hf
  | some b => cases b <;> rfl

theorem guard_map_strict {α β : Type} (f : Option α → Option β) (hf : f none = none)
    (p : Option Bool) (x : Option α) : f (guardValue p x) = guardValue p (f x) := by
  cases p with
  | none => exact hf
  | some b => cases b <;> first | exact hf | rfl

theorem conditional_none_left {α : Type} (p : Option Bool) (x : Option α) :
    conditionalValue p none x = guardValue (Value.not p) x := by
  cases p with
  | none => rfl
  | some b => cases b <;> rfl

theorem conditional_numeric {α : Type} [AddZeroClass α]
    (add : Option α → Option α → Option α) (ha : add = Value.add)
    (p : Option Bool) (x y : Option α) :
    conditionalValue p x y = add (Value.mask p x) (Value.mask (Value.not p) y) := by
  subst add
  cases p with
  | none => rfl
  | some b => cases b <;> cases x <;> cases y <;>
      simp [conditionalValue, Value.mask, Value.not, Value.add]

end QSym.Binding
