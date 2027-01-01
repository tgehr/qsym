import QSym.AxiomCheck

/-! Polynomial equality for natural readouts and later loop lengths. Arbitrary
subexpressions can be passed as atoms. Normalization works on their indices,
so a certificate need not compute the values of the atoms. -/
namespace QSym.WalkSemiring

inductive Expr where
  | lit (n : Nat)
  | var (index : Nat)
  | add (x y : Expr)
  | mul (x y : Expr)

def eval (env : List Nat) : Expr → Nat
  | .lit n => n
  | .var i => env.getD i 0
  | .add x y => eval env x + eval env y
  | .mul x y => eval env x * eval env y

-- Each sorted list represents a product of variables with repetitions.
-- Collect like products in lexicographic order, keeping coefficients as
-- numerals regardless of the magnitude of the original loop lengths.
abbrev Poly := List (List Nat × Nat)

private def insertVar (i : Nat) : List Nat → List Nat
  | [] => [i]
  | j :: js => if i ≤ j then i :: j :: js else j :: insertVar i js

private def times : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, ys => insertVar x (times xs ys)

private def insert (xs : List Nat) (c : Nat) : Poly → Poly
  | [] => [(xs,c)]
  | (ys,d) :: p =>
    if xs = ys then (ys,c+d) :: p
    else if xs.lex ys then (xs,c) :: (ys,d) :: p
    else (ys,d) :: insert xs c p

private def plus : Poly → Poly → Poly
  | [], q => q
  | (xs,c) :: p, q => insert xs c (plus p q)

private def scale (xs : List Nat) (c : Nat) : Poly → Poly
  | [] => []
  | (ys,d) :: p => insert (times xs ys) (c*d) (scale xs c p)

private def mul : Poly → Poly → Poly
  | [], _ => []
  | (xs,c) :: p, q => plus (scale xs c q) (mul p q)

def normal : Expr → Poly
  | .lit n => if n = 0 then [] else [([],n)]
  | .var i => [([i],1)]
  | .add x y => plus (normal x) (normal y)
  | .mul x y => mul (normal x) (normal y)

variable (env : List Nat)

private def prod : List Nat → Nat
  | [] => 1
  | i :: is => env.getD i 0 * prod is

private def value : Poly → Nat
  | [] => 0
  | (xs,c) :: p => c * prod env xs + value p

private theorem prod_insertVar (i : Nat) (xs : List Nat) :
    prod env (insertVar i xs) = env.getD i 0 * prod env xs := by
  induction xs with
  | nil => rfl
  | cons j js ih =>
    rw [insertVar]
    split
    · rfl
    · rw [prod, ih, prod, Nat.mul_left_comm]

private theorem prod_times (xs ys : List Nat) :
    prod env (times xs ys) = prod env xs * prod env ys := by
  induction xs with
  | nil => exact (Nat.one_mul _).symm
  | cons i is ih => rw [times, prod_insertVar, ih, prod, Nat.mul_assoc]

private theorem value_insert (xs : List Nat) (c : Nat) (p : Poly) :
    value env (insert xs c p) = c * prod env xs + value env p := by
  induction p with
  | nil => rfl
  | cons term p ih =>
    obtain ⟨ys,d⟩ := term
    rw [insert]
    split
    · next h => subst ys; rw [value, Nat.add_mul, Nat.add_assoc]; rfl
    · split
      · rfl
      · rw [value, ih, value, Nat.add_left_comm]

private theorem value_plus (p q : Poly) :
    value env (plus p q) = value env p + value env q := by
  induction p with
  | nil => exact (Nat.zero_add _).symm
  | cons term p ih =>
    obtain ⟨xs,c⟩ := term
    rw [plus, value_insert, ih, value, Nat.add_assoc]

private theorem value_scale (xs : List Nat) (c : Nat) (p : Poly) :
    value env (scale xs c p) = c * prod env xs * value env p := by
  induction p with
  | nil => exact (Nat.mul_zero _).symm
  | cons term p ih =>
    obtain ⟨ys,d⟩ := term
    rw [scale, value_insert, ih, prod_times, value, Nat.mul_add]
    ac_rfl

private theorem value_mul (p q : Poly) :
    value env (mul p q) = value env p * value env q := by
  induction p with
  | nil => exact (Nat.zero_mul _).symm
  | cons term p ih =>
    obtain ⟨xs,c⟩ := term
    rw [mul, value_plus, value_scale, ih, value, Nat.add_mul]

private theorem correct (x : Expr) : value env (normal x) = eval env x := by
  induction x with
  | lit n =>
    rw [normal, eval]
    split
    · next h => exact h.symm
    · simp [value, prod]
  | var i => simp [normal, eval, value, prod]
  | add x y hx hy => rw [normal, value_plus, hx, hy, eval]
  | mul x y hx hy => rw [normal, value_mul, hx, hy, eval]

/-- The kernel checks equality of both polynomials without inspecting the
environment. Repeated indices retain the same draw at every occurrence. -/
theorem same (env : List Nat) (lhs rhs : Expr)
    (h : decide (normal lhs = normal rhs) = true) : eval env lhs = eval env rhs :=
  (correct env lhs).symm.trans
    ((congrArg (value env) (of_decide_eq_true h)).trans (correct env rhs))

#qsym_check_axioms same
end QSym.WalkSemiring
