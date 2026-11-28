import QSym.Binding

namespace QSym.Binding

/-- Evaluate by primitive recursion. During kernel conversion each constructor
reduces directly to its children's values. -/
noncomputable def Expr.evalDirect (ξ : QSym.Env) (ρ : Env Γ) (e : Expr Γ a) : Option a.denote :=
  Expr.rec (motive := fun Γ a _ => Env Γ → Option a.denote)
    (var := fun v ρ => ρ v)
    (scalar := fun term _ => term.eval ξ)
    (constant := fun v _ => v)
    (unary := fun f _ x ρ => f (x ρ))
    (binary := fun f _ _ x y ρ => f (x ρ) (y ρ))
    (conditional := fun _ _ _ p x y ρ => conditionalValue (p ρ) (x ρ) (y ρ))
    (lam := fun _ b ρ => some (fun x => b (ρ.cons (some x))))
    (set := fun _ p ρ => some {x | p (ρ.cons (some x)) = some true})
    (app := fun _ _ f x ρ => (f ρ).bind (fun g => (x ρ).bind g))
    (seq := fun _ _ x y ρ => (x ρ).bind (fun _ => y ρ))
    e ρ

theorem Expr.evalDirect_eq (e : Expr Γ a) (ξ : QSym.Env) (ρ : Env Γ) :
    e.evalDirect ξ ρ = e.eval ξ ρ := by
  induction e with
  | var v => rfl
  | scalar t => rfl
  | constant v => rfl
  | unary f x ih => exact congrArg f (ih ρ)
  | binary f x y ihx ihy => exact congrArg₂ f (ihx ρ) (ihy ρ)
  | conditional p x y ihp ihx ihy => exact conditional_congr (ihp ρ) (ihx ρ) (ihy ρ)
  | lam b ih => exact congrArg some (funext fun x => ih (ρ.cons (some x)))
  | set p ih =>
    exact congrArg some (Set.ext fun x => (ih (ρ.cons (some x))).congr_left)
  | app f x ihf ihx =>
    exact congrArg₂ (fun f x => f.bind (fun g => x.bind g)) (ihf ρ) (ihx ρ)
  | seq x y ihx ihy =>
    exact congrArg₂ (fun x y => x.bind (fun _ => y)) (ihx ρ) (ihy ρ)

/-- Check a certificate by direct evaluation and recover the ordinary reduction. -/
theorem Reduction.ofDirect {x y : Expr Γ a}
    (h : ∀ ξ ρ, x.evalDirect ξ ρ = y.evalDirect ξ ρ) : Reduction x y :=
  .ofEq fun ξ ρ => (x.evalDirect_eq ξ ρ).symm.trans ((h ξ ρ).trans (y.evalDirect_eq ξ ρ))

theorem Reduction.lamPointwiseDirect {x y : Expr (a :: Γ) b}
    (h : ∀ (ξ : QSym.Env) (ρ : Env Γ) v, x.evalDirect ξ (ρ.cons (some v)) = y.evalDirect ξ (ρ.cons (some v))) :
    Reduction (.lam x) (.lam y) :=
  .ofDirect fun ξ ρ => congrArg some (funext (h ξ ρ))

theorem Reduction.soundDirect {x y : Expr Γ a} (h : Reduction x y) (ξ : QSym.Env) (ρ : Env Γ) :
    x.evalDirect ξ ρ = y.evalDirect ξ ρ :=
  (x.evalDirect_eq ξ ρ).trans ((h.sound ξ ρ).trans (y.evalDirect_eq ξ ρ).symm)

/-- A guard determines the branch selected by the same Boolean test or
its negation. Missing tests keep the guarded expression missing. -/
theorem guard_conditional_selected (negGuard negTest : Bool) (p : Option Bool) (x y : Option α) :
    guardValue (if negGuard then Value.not p else p)
      (conditionalValue (if negTest then Value.not p else p) x y) =
    guardValue (if negGuard then Value.not p else p) (if negGuard == negTest then x else y) := by
  cases p with
  | none => cases negGuard <;> cases negTest <;> rfl
  | some b => cases b <;> cases negGuard <;> cases negTest <;> rfl

theorem Reduction.absAbs (x : Expr Γ (.scalar .real)) :
    Reduction (.unary (b := .scalar .real) Value.abs (.unary (b := .scalar .real) Value.abs x)) (.unary Value.abs x) := by
  apply Reduction.ofDirect
  intro ξ ρ
  change Value.abs (Value.abs (x.evalDirect ξ ρ)) = Value.abs (x.evalDirect ξ ρ)
  cases x.evalDirect ξ ρ <;> simp [Value.abs]

theorem Reduction.absNeg (left : Bool) (u x : Expr Γ (.scalar .real))
    (known : ∀ ξ ρ, u.evalDirect ξ ρ = some (-1)) :
    Reduction (.unary (b := .scalar .real) Value.abs
      (if left then .binary (c := .scalar .real) Value.mul u x else .binary Value.mul x u)) (.unary Value.abs x) := by
  cases left <;> apply Reduction.ofDirect <;> intro ξ ρ
  · change Value.abs (Value.mul (x.evalDirect ξ ρ) (u.evalDirect ξ ρ)) = Value.abs (x.evalDirect ξ ρ)
    rw [known ξ ρ]
    cases x.evalDirect ξ ρ <;> simp [Value.abs, Value.mul]
  · change Value.abs (Value.mul (u.evalDirect ξ ρ) (x.evalDirect ξ ρ)) = Value.abs (x.evalDirect ξ ρ)
    rw [known ξ ρ]
    cases x.evalDirect ξ ρ <;> simp [Value.abs, Value.mul]

/-- Instantiate a checked scalar identity at an arbitrary partial operand.
The absent case is independent of the identities proved at present inputs. -/
theorem fill_operand (f g : Option α → Option β) (missing : f none = g none)
    (present : ∀ x, f (some x) = g (some x)) (v : Option α) : f v = g v := by
  cases v with
  | none => exact missing
  | some x => exact present x

end QSym.Binding
