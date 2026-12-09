import QSym.RecursionPeel
import QSym.RecursionLowerBase

/-! A recursion whose values are known on a set of arguments: the recursion
whose body is those values there, and the body elsewhere, is the same. So a
recursion on the naturals reads as its values up to a threshold, past which
its tests are decided. -/

namespace QSym.Recursion
open OmegaCompletePartialOrder
attribute [local instance] Classical.propDecidable

variable {α β : Type}

private theorem functional_eval (p : Program α β β) (h : α → Part β) (x : α) :
    p.functional h x = Part.ofOption (p.eval (fun y => (h y).toOption) x) := by
  change p.continuous x h = _
  rw [← p.toOption_continuous x h, Part.of_toOption]

/-- A recursion whose body is known values `v` on `S` and the body of
another recursion off `S`, where that recursion has the values `v` on `S`:
the two recursions agree. -/
theorem fixed_known (p q : Program α β β) (S : α → Prop) (v : α → Option β)
    (hS : ∀ g x, S x → q.eval g x = v x)
    (hq : ∀ g x, ¬ S x → q.eval g x = p.eval g x)
    (hv : ∀ x, S x → FixedPoint.value p.functional x = v x) :
    FixedPoint.value q.functional = FixedPoint.value p.functional := by
  classical
  have hP : ∀ y, S y → FixedPoint.least p.functional y = Part.ofOption (v y) := by
    intro y hy
    have e : (FixedPoint.least p.functional y).toOption = v y := hv y hy
    rw [← e, Part.of_toOption]
  have hGS : ∀ h y, S y → q.functional h y = Part.ofOption (v y) := by
    intro h y hy
    rw [functional_eval, hS _ y hy]
  have hGF : ∀ h y, ¬ S y → q.functional h y = p.functional h y := by
    intro h y hy
    rw [functional_eval, functional_eval, hq _ y hy]
  have fixP : q.functional (FixedPoint.least p.functional) = FixedPoint.least p.functional := by
    funext y
    by_cases hy : S y
    · rw [hGS _ y hy, hP y hy]
    · rw [hGF _ y hy]; exact congrFun (FixedPoint.unfold p.functional) y
  have hQP : FixedPoint.least q.functional ≤ FixedPoint.least p.functional :=
    FixedPoint.least_le _ (le_of_eq fixP)
  have hpre : p.functional (FixedPoint.least q.functional) ≤ FixedPoint.least q.functional := by
    intro y
    by_cases hy : S y
    · have hQ : FixedPoint.least q.functional y = Part.ofOption (v y) := by
        rw [← congrFun (FixedPoint.unfold q.functional) y, hGS _ y hy]
      have hm : p.functional (FixedPoint.least q.functional) y ≤
          p.functional (FixedPoint.least p.functional) y := p.functional.monotone hQP y
      rw [congrFun (FixedPoint.unfold p.functional) y, hP y hy] at hm
      rw [hQ]; exact hm
    · rw [← hGF _ y hy]
      exact le_of_eq (congrFun (FixedPoint.unfold q.functional) y)
  have hPQ : FixedPoint.least p.functional ≤ FixedPoint.least q.functional :=
    FixedPoint.least_le _ hpre
  have he : FixedPoint.least q.functional = FixedPoint.least p.functional := le_antisymm hQP hPQ
  funext y
  unfold FixedPoint.value
  rw [he]

/-- Up to the threshold, a body `[n≤c]·v+[¬(n≤c)]·b` is its known value `v`. -/
theorem known_expr_low [AddZeroClass β] {add : Option β → Option β → Option β} (ha : add = Value.add)
    (t : Option Bool) (k s : Option β) (ht : t = some true) :
    add (Value.mask t k) (Value.mask (Value.not t) s) = k := by
  subst ha; subst ht
  cases k <;> simp [Value.mask, Value.not, Value.add]

/-- Past the threshold, it is the body `b`. -/
theorem known_expr_high [AddZeroClass β] {add : Option β → Option β → Option β} (ha : add = Value.add)
    (t : Option Bool) (k s : Option β) (ht : t = some false) :
    add (Value.mask t k) (Value.mask (Value.not t) s) = s := by
  subst ha; subst ht
  cases s <;> simp [Value.mask, Value.not, Value.add]

/-- A recursion whose unfolding at `c`, with the recursive function made
undefined at `c`, is undefined there whatever the function elsewhere: the
recursion is undefined at `c`, as a call of itself there that it consults
strictly is. -/
theorem fixed_strict_point (F : (α → Option β) → Option (α → Option β)) (c : α)
    (patch : (α → Option β) → α → Option β) (hpatch : ∀ g, g c = none → patch g = g)
    (h : ∀ g, (F (patch g)).bind (fun k => k c) = none) :
    (fixedValue (some F)).bind (fun k => k c) = none := by
  have hi : ∀ n, iterate F n c = none := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      show (F (iterate F n)).bind (fun k => k c) = none
      rw [← hpatch (iterate F n) ih]
      exact h _
  show settle (fun n => iterate F n c) = none
  apply settle_eq_none
  rintro ⟨v, N, hN⟩
  have := hN N le_rfl
  rw [hi N] at this
  exact Option.noConfusion this

/-- The function made undefined at `c` by a test of equality is the function
where it is already undefined there. -/
theorem patch_undefined (c : α) (g : α → Option β) (hg : g c = none) :
    (fun y => Binding.conditionalValue (Binding.equalValue (some y) (some c)) none (g y)) = g := by
  funext y
  by_cases e : y = c
  · subst e; simp [Binding.equalValue, Binding.conditionalValue, hg]
  · simp [Binding.equalValue, Binding.conditionalValue, e]

theorem not_leN_false {n c : ℕ} (h : n ≤ c) :
    Value.not (Functions.leN.apply (some n) (some c)) = some false := by
  rw [leN_true h]; rfl

theorem not_leN_true {n c : ℕ} (h : ¬ n ≤ c) :
    Value.not (Functions.leN.apply (some n) (some c)) = some true := by
  rw [leN_false (Nat.lt_of_not_le h)]; rfl

theorem leN_false_of_not {n c : ℕ} (h : ¬ n ≤ c) :
    Functions.leN.apply (some n) (some c) = some false :=
  leN_false (Nat.lt_of_not_le h)

end QSym.Recursion

namespace QSym.Binding

variable {Δ : List Ty}

/-- The argument of a body read at `m+c+1`: the substitution that reads the
variable `0` as `#0 + (c+1)` and leaves the others. -/
noncomputable def shiftPast (c : ℕ) : Substitution (.scalar .natural :: Δ) (.scalar .natural :: Δ)
  | _, .here => .binary Functions.addN.apply (.var .here) (.scalar (QSym.Expr.nat (c + 1)))
  | _, .there v => .var (.there v)

theorem eval_shiftPast (c m : ℕ) (ξ : QSym.Env) (E : Env Δ) :
    (fun {a} (v : Var (.scalar .natural :: Δ) a) => ((shiftPast c) v).eval ξ (Env.cons (some m) E)) =
      (Env.cons (some (m + (c + 1))) E : Env (.scalar .natural :: Δ)) := by
  funext a v
  cases v with
  | here => exact Recursion.addN_some m (c + 1)
  | there w => rfl

/-- A test that, read at `m+c+1` for every natural `m`, is a function `Q` of
`m`: past `c`, it is `Q` at the argument less `c+1`. -/
theorem decided_past (t : Expr (.scalar .natural :: Δ) (.scalar .bool)) (c : ℕ) (ξ : QSym.Env) (E : Env Δ)
    {Q : ℕ → Option Bool} (h : (Expr.lam (t.subst (shiftPast c))).eval ξ E = some (fun m => Q m))
    (x : ℕ) (hx : ¬ x ≤ c) : t.eval ξ (Env.cons (some x) E) = Q (x - (c + 1)) := by
  have e := congrFun (Option.some.inj h) (x - (c + 1))
  simp only at e
  rw [Expr.eval_subst, eval_shiftPast, Nat.sub_add_cancel (by omega)] at e
  exact e

end QSym.Binding
