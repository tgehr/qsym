import QSym.RealTerm
import QSym.Numeric
import QSym.Tensor
import QSym.DistributionBase

/-! Values of closed terms, operation by operation. A term is defined with a
known value where its operands are and the domain of the operation holds. -/
namespace QSym.Known
open RealTerm (Term)

section
variable {α β γ : Type}

theorem apply (f : Function1 α β) {x : Option α} {a : α} (hx : x = some a) (h : f.domain a) :
    f.apply x = some (f.value a) := hx ▸ Tensor.apply_some f a h

theorem apply₂ (f : Function2 α β γ) {x : Option α} {y : Option β} {a : α} {b : β}
    (hx : x = some a) (hy : y = some b) (h : f.domain a b) : f.apply x y = some (f.value a b) := by
  subst hx hy; simp [Function2.apply, h]

theorem add {x y : Option ℝ} {a b : ℝ} (hx : x = some a) (hy : y = some b) :
    Value.add x y = some (a + b) := by subst hx hy; rfl

theorem mul {x y : Option ℝ} {a b : ℝ} (hx : x = some a) (hy : y = some b) :
    Value.mul x y = some (a * b) := by subst hx hy; rfl

theorem inv {x : Option ℝ} {a : ℝ} (hx : x = some a) (h : a ≠ 0) : Value.inv x = some a⁻¹ := by
  subst hx; simp [Value.inv, h]

theorem pow {x : Option ℝ} {a : ℝ} (hx : x = some a) (n : ℕ) :
    x.map (fun v => v ^ n) = some (a ^ n) := by subst hx; rfl

theorem abs {x : Option ℝ} {a : ℝ} (hx : x = some a) : Value.abs x = some |a| := by subst hx; rfl

theorem mask_true {p : Option Bool} {x : Option α} {a : α} [Zero α] (hp : p = some true) (hx : x = some a) :
    Value.mask p x = some a := by subst hp hx; rfl

theorem mask_false {p : Option Bool} (x : Option α) [Zero α] (hp : p = some false) :
    Value.mask p x = some 0 := by subst hp; rfl

theorem choose_true {p : Option Bool} {x : Option α} {a : α} (y : Option α) (hp : p = some true) (hx : x = some a) :
    Binding.conditionalValue p x y = some a := by subst hp hx; rfl

theorem choose_false {p : Option Bool} {y : Option α} {a : α} (x : Option α) (hp : p = some false) (hy : y = some a) :
    Binding.conditionalValue p x y = some a := by subst hp hy; rfl

theorem pair {x : Option α} {y : Option β} {a : α} {b : β} (hx : x = some a) (hy : y = some b) :
    Tensor.pairValue x y = some (a, b) := by subst hx hy; rfl

theorem cons {n : ℕ} {x : Option α} {xs : Option (Fin n → α)} {a : α} {as : Fin n → α}
    (hx : x = some a) (hs : xs = some as) : Tensor.consValue x xs = some (Matrix.vecCons a as) := by
  subst hx hs; rfl

theorem nil : (Tensor.nilValue : Option (Fin 0 → α)) = some ![] := rfl

theorem dirac {x : Option α} {a : α} (hx : x = some a) :
    Distribution.diracValue x = some (.dirac a) := by subst hx; rfl

theorem call {f : Option (α → Option β)} {x : Option α} {g : α → Option β} {a : α} {b : β}
    (hf : f = some g) (hx : x = some a) (h : g a = some b) : (f.bind fun g => x.bind g) = some b := by
  subst hf hx; exact h
end

/-! The variable of a probe is a test. It is applied to a point with a known
value. -/

theorem test (f : α → ℝ) {x : Option α} {a : α} (hx : x = some a) :
    ((some fun x => some (f x)).bind fun g => x.bind g) = some (f a) := by subst hx; rfl

theorem test_mass {x : Option (Distribution.D α)} {a : α} (hx : x = some (.dirac a)) :
    ((some fun x : Distribution.D α => Distribution.massValue (some x)).bind fun g => x.bind g) = some 1 := by
  subst hx; rfl

theorem test_mass_zero {x : Option (Distribution.D α)} (hx : x = some .zero) :
    ((some fun x : Distribution.D α => Distribution.massValue (some x)).bind fun g => x.bind g) = some 0 := by
  subst hx; rfl

theorem test_score (f : α → ℝ) {x : Option (Distribution.D α)} {a : α} (hx : x = some (.dirac a)) :
    ((some fun x : Distribution.D α => (some x).bind fun d => Distribution.integrate d fun y => some (f y)).bind
      fun g => x.bind g) = some (f a) := by subst hx; rfl

theorem test_score_zero (f : α → ℝ) {x : Option (Distribution.D α)} (hx : x = some .zero) :
    ((some fun x : Distribution.D α => (some x).bind fun d => Distribution.integrate d fun y => some (f y)).bind
      fun g => x.bind g) = some 0 := by subst hx; rfl

/-- A function that is known applied to an argument that depends on it. -/
theorem bound {β : Type} {e : Option α} {a : α} {k : α → Option β} {v : Option β} (he : e = some a) (h : k a = v) :
    e.bind k = v := by subst he; exact h

/-- Statements on every coordinate, one after the other. -/
theorem forall_nil {P : Fin 0 → Prop} : ∀ i, P i := fun i => i.elim0

theorem forall_cons {n : ℕ} {P : Fin (n+1) → Prop} (h : P 0) (hs : ∀ i : Fin n, P i.succ) : ∀ i, P i :=
  fun i => Fin.cases h hs i

/-- What holds of a value holds of all that is equal to it. -/
theorem transport {α : Sort*} {P : α → Prop} {a b : α} (h : a = b) (p : P b) : P a := h ▸ p

/-- What a proof says of a program that it spells out holds of the source,
where the answer is that program by definition. The proof comes first, so
that the elaborator does not have to guess the program from the answer. -/
theorem reported {α : Sort*} {P : α → Prop} {a b c : α} (p : P c) (h : a = b) (h' : b = c) : P a := (h.trans h') ▸ p

/-- The value of an expression that reduces to `z`. The elaborator compares the
two in this direction, so `e` is `rfl`. -/
theorem of {α : Type} {y z : Option α} {v : α} (p : z = some v) (e : y = z) : y = some v := e.trans p

theorem trans {α : Type} {x y z : Option α} {v : α} (h : x = y) (p : z = some v) (e : y = z) : x = some v :=
  h.trans (e.trans p)

/-- A closed expression of exact arithmetic, with its value as it is shown. -/
theorem literal (ξ : Env) (e : Expr .real) (t : Term)
    (h : (match Numeric.calculate e, t.number with | some p, some q => decide (p = q) | _, _ => false) = true) :
    Expr.eval ξ e = some (t.denote []) := by
  cases hp : Numeric.calculate e with
  | none => simp [hp] at h
  | some p =>
    cases hq : t.number with
    | none => simp [hp, hq] at h
    | some q =>
      simp only [hp, hq, decide_eq_true_eq] at h
      rw [Numeric.calculate_sound ξ e p hp, RealTerm.number_eq [] hq, h]; rfl

/-- A real value in another form. -/
theorem shown {x : Option ℝ} (xs : List ℝ) (s t : Term) (hx : x = some (s.denote xs)) (h : s.same t = true) :
    x = some (t.denote xs) := hx.trans (congrArg some (RealTerm.equal xs s t h))

end QSym.Known
