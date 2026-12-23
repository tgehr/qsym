import QSym.Binding

-- Group ordinary kernel declarations to bound Lean's top-level command chain.
-- All commands in a block expand to the same syntax as their ungrouped forms.
open Lean in
macro "qsym_declarations" decls:many1Indent(command) : command =>
  pure ⟨mkNullNode decls.raw.getArgs⟩

namespace QSym.Binding

/-- A named equality lets a certificate reuse checked subtrees of a substitution. -/
def Substitutes (σ : Substitution Γ Δ) (body : Expr Γ a) (result : Expr Δ a) : Prop :=
  body.subst σ = result

/-- Substitute an argument and its recursive function in one traversal. -/
def Substitution.unroll (x : Expr Γ a) (f : Expr Γ (.arrow a b)) :
    Substitution (a :: .arrow a b :: Γ) Γ
  | _, .here => x
  | _, .there .here => f
  | _, .there (.there v) => .var v

namespace Substitutes

theorem unary {a b : Ty} (f : Option a.denote → Option b.denote) {x : Expr Γ a} {x' : Expr Δ a}
    (hx : Substitutes σ x x') : Substitutes σ (.unary f x) (.unary f x') :=
  congrArg (Expr.unary f) hx

theorem binary {a b c : Ty} (f : Option a.denote → Option b.denote → Option c.denote)
    {x : Expr Γ a} {x' : Expr Δ a} {y : Expr Γ b} {y' : Expr Δ b}
    (hx : Substitutes σ x x') (hy : Substitutes σ y y') :
    Substitutes σ (.binary f x y) (.binary f x' y') :=
  congrArg₂ (Expr.binary f) hx hy

theorem conditional {p : Expr Γ (.scalar .bool)} {p' : Expr Δ (.scalar .bool)}
    {x y : Expr Γ a} {x' y' : Expr Δ a} (hp : Substitutes σ p p')
    (hx : Substitutes σ x x') (hy : Substitutes σ y y') :
    Substitutes σ (.conditional p x y) (.conditional p' x' y') := by
  unfold Substitutes at *
  simp only [Expr.subst, hp, hx, hy]

theorem lam {b : Expr (a :: Γ) c} {b' : Expr (a :: Δ) c}
    (h : Substitutes (Substitution.lift σ) b b') : Substitutes σ (.lam b) (.lam b') :=
  congrArg Expr.lam h

theorem set {p : Expr (a :: Γ) (.scalar .bool)} {p' : Expr (a :: Δ) (.scalar .bool)}
    (h : Substitutes (Substitution.lift σ) p p') : Substitutes σ (.set p) (.set p') :=
  congrArg Expr.set h

theorem app {f : Expr Γ (.arrow a b)} {f' : Expr Δ (.arrow a b)}
    {x : Expr Γ a} {x' : Expr Δ a} (hf : Substitutes σ f f') (hx : Substitutes σ x x') :
    Substitutes σ (.app f x) (.app f' x') :=
  congrArg₂ Expr.app hf hx

theorem seq {x : Expr Γ a} {x' : Expr Δ a} {y : Expr Γ b} {y' : Expr Δ b}
    (hx : Substitutes σ x x') (hy : Substitutes σ y y') :
    Substitutes σ (.seq x y) (.seq x' y') :=
  congrArg₂ Expr.seq hx hy

theorem beta (b : Expr (a :: Γ) c) (x : Expr Γ a) {result : Expr Γ c}
    (h : Substitutes (Substitution.single x) b result) :
    Reduction (.app (.lam b) x) (.seq x result) :=
  h ▸ Reduction.beta b x

/-- Two functions that are the same have the same value at an argument that
exists wherever the condition of a guard holds: `t` is the body of the first
there, and `u` that of the second. -/
theorem at_given {b r : Expr (a :: Γ) c} {x : Expr Γ a} {t u : Expr Γ c} {g : Expr Γ (.scalar .bool)}
    (ht : Substitutes (Substitution.single x) b t) (hu : Substitutes (Substitution.single x) r u)
    (h : Reduction (.lam b) (.lam r))
    (hx : Reduction (.binary (a := .scalar .bool) (b := .scalar .bool) (c := .scalar .bool) Value.or
      (.unary (a := .scalar .bool) (b := .scalar .bool) Value.not g) (.defined x)) (.scalar (.bool true))) :
    Reduction (.guard g t) (.guard g u) := .ofEq (by
  intro ξ ρ
  have he := ((beta b x ht).sound ξ ρ).symm.trans
    (((Reduction.app h (.refl x)).sound ξ ρ).trans ((beta r x hu).sound ξ ρ))
  change guardValue (g.eval ξ ρ) (t.eval ξ ρ) = guardValue (g.eval ξ ρ) (u.eval ξ ρ)
  cases hg : g.eval ξ ρ with
  | none => rfl
  | some p =>
    cases p with
    | false => rfl
    | true =>
      have hd := hx.sound ξ ρ
      change Value.or (Value.not (g.eval ξ ρ)) (definedValue (x.eval ξ ρ)) = some true at hd
      change (x.eval ξ ρ).bind (fun _ => t.eval ξ ρ) = (x.eval ξ ρ).bind (fun _ => u.eval ξ ρ) at he
      cases hv : x.eval ξ ρ with
      | none => simp [hg, hv, definedValue, Value.or, Value.not] at hd
      | some v => rw [hv] at he; exact congrArg _ he)

/-- The same where the argument exists always. -/
theorem at_present {b r : Expr (a :: Γ) c} {x : Expr Γ a} {t u : Expr Γ c}
    (ht : Substitutes (Substitution.single x) b t) (hu : Substitutes (Substitution.single x) r u)
    (h : Reduction (.lam b) (.lam r)) (hx : Reduction (.defined x) (.scalar (.bool true))) :
    Reduction t u := .ofEq (by
  intro ξ ρ
  have hd := hx.sound ξ ρ
  exact (at_given (g := .scalar (.bool true)) ht hu h
    (.ofEq (fun ξ ρ => congrArg (Value.or (some false)) (hx.sound ξ ρ)))).sound ξ ρ)

/-- Unfold the recursive call using a checked simultaneous substitution. -/
theorem unroll (f : Expr Γ (.arrow a b)) (body : Expr (a :: .arrow a b :: Γ) b)
    (x : Expr Γ a) {target : Expr Γ b} (ht : Substitutes (Substitution.unroll x f) body target)
    (ξ : QSym.Env) (ρ : Env Γ) {g : a.denote → Option b.denote}
    (hf : f.eval ξ ρ = some g)
    (hu : f.eval ξ ρ = (Expr.app (.lam (.lam body)) f).eval ξ ρ) :
    (Expr.app f x).eval ξ ρ = (Expr.seq x target).eval ξ ρ := by
  have hg := hf.symm.trans hu
  simp only [Expr.eval, hf, Option.some_bind, Option.some.injEq] at hg
  subst target
  simp only [Expr.eval, Expr.eval_subst, hf, Option.some_bind]
  cases hx : x.eval ξ ρ with
  | none => rfl
  | some v =>
    change g v = body.eval ξ (fun w => (Substitution.unroll x f w).eval ξ ρ)
    rw [congrFun hg v]
    apply congrArg (fun (env : Env (a :: .arrow a b :: Γ)) => body.eval ξ env)
    funext t w
    cases w with
    | here => exact hx.symm
    | there u => cases u with
      | here => exact hf.symm
      | there => simp [Env.cons, Substitution.unroll, Expr.eval]

end Substitutes
end QSym.Binding
