import QSym.TrialPath

/-! Natural-valued trajectories in the binomial basis. Coefficients may be
arbitrary expressions in earlier draws. Pascal's identity turns a prefix
sum into a list cons. The discrete product rule computes all coefficients
without subtraction or division. -/
namespace QSym.WalkNewton
open TrialPath (select)

private def basis (n k : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: cs => n.choose k * a + basis n (k+1) cs

private def accumulate (n : ℕ) : ℕ → ℕ → List ℕ → ℕ
  | _, z, [] => z
  | k, z, a :: cs => accumulate n (k+1) (z + n.choose k * a) cs

/-- Use the same left association as the trajectory in the exported law.
The basis functions of order zero and one reduce to one and n. -/
def integral (c : List ℕ) (n : ℕ) : ℕ :=
  match c with
  | [] => 0
  | a :: cs => accumulate n 2 (n*a) cs

def eval (c : List ℕ) (n : ℕ) : ℕ :=
  match c with
  | [] => 0
  | x :: cs => x + integral cs n

private theorem accumulate_eq (n k z : ℕ) (c : List ℕ) :
    accumulate n k z c = z + basis n k c := by
  induction c generalizing k z with
  | nil => rfl
  | cons a cs ih => rw [accumulate, ih, basis, Nat.add_assoc]

private theorem eval_eq (c : List ℕ) (n : ℕ) : eval c n = basis n 0 c := by
  match c with
  | [] => rfl
  | [x] => simp [eval, integral, basis]
  | x :: a :: cs => simp [eval, integral, accumulate_eq, basis]

private theorem basis_zero (c : List ℕ) (k : ℕ) : basis 0 (k+1) c = 0 := by
  induction c generalizing k with
  | nil => rfl
  | cons x xs ih => simp [basis, ih]

private theorem eval_zero (x : ℕ) (c : List ℕ) : eval (x :: c) 0 = x := by
  simp [eval_eq, basis, basis_zero]

private theorem basis_succ (n k : ℕ) (c : List ℕ) :
    basis (n+1) (k+1) c = basis n (k+1) c + basis n k c := by
  induction c generalizing k with
  | nil => rfl
  | cons a cs ih =>
    simp only [basis, Nat.choose_succ_succ, ih]
    ring

private theorem eval_succ (x : ℕ) (c : List ℕ) (n : ℕ) :
    eval (x :: c) (n+1) = eval (x :: c) n + eval c n := by
  simp only [eval_eq, basis, Nat.choose_zero_right, basis_succ, Nat.add_assoc]

def add : List ℕ → List ℕ → List ℕ
  | [], d => d
  | x :: c, [] => x :: c
  | x :: c, y :: d => (x + y) :: add c d

private theorem basis_add (n k : ℕ) (c d : List ℕ) :
    basis n k (add c d) = basis n k c + basis n k d := by
  induction c generalizing k d with
  | nil => simp [basis, add]
  | cons x xs ih =>
    cases d with
    | nil => simp [basis, add]
    | cons y ys =>
      simp only [add, basis, ih]
      ring

private theorem eval_add (c d : List ℕ) (n : ℕ) :
    eval (add c d) n = eval c n + eval d n := by
  simp only [eval_eq, basis_add]

-- A row fixes the left argument. Its tail uses the three products
-- of lower degree from Δ(fg) = (Δf)g + f(Δg) + (Δf)(Δg).
private def row (x : ℕ) (tail : List ℕ → List ℕ) : List ℕ → List ℕ
  | [] => []
  | y :: d => x*y :: add (add (tail (y :: d)) (row x tail d)) (tail d)

def mul : List ℕ → List ℕ → List ℕ
  | [] => fun _ => []
  | x :: c => row x (mul c)

private theorem mul_cons (x y : ℕ) (c d : List ℕ) :
    mul (x :: c) (y :: d) =
      x*y :: add (add (mul c (y :: d)) (mul (x :: c) d)) (mul c d) := rfl

private theorem eval_mul (c d : List ℕ) : ∀ n, eval (mul c d) n = eval c n * eval d n := by
  induction c generalizing d with
  | nil => simp [mul, eval]
  | cons x cs ih =>
    induction d with
    | nil => simp [mul, row, eval]
    | cons y ds jh =>
      intro n
      induction n with
      | zero => rw [mul_cons, eval_zero, eval_zero, eval_zero]
      | succ n step =>
        rw [mul_cons] at step ⊢
        rw [eval_succ, step, eval_add, eval_add, ih, jh, ih, eval_succ, eval_succ]
        ring

private theorem basis_left (n k x : ℕ) (c : List ℕ) :
    basis n k (c.map (x * ·)) = x * basis n k c := by
  induction c generalizing k with
  | nil => simp [basis]
  | cons a cs ih =>
    simp only [List.map_cons, basis, ih]
    ring

def branch (i : ℕ) : List ℕ → List ℕ → List ℕ
  | [], d => d.map (select i 0)
  | x :: c, [] => (x :: c).map (fun a => select i a 0)
  | x :: c, y :: d => select i x y :: branch i c d

private theorem basis_branch (n k i : ℕ) (c d : List ℕ) :
    basis n k (branch i c d) = select i (basis n k c) (basis n k d) := by
  induction c generalizing k d with
  | nil =>
    induction d generalizing k with
    | nil => by_cases hi : i = 0 <;> simp [branch, basis, select, hi]
    | cons y ys ih =>
      have h : branch i [] (y :: ys) = select i 0 y :: branch i [] ys := rfl
      simp only [h, basis, ih]
      by_cases hi : i = 0 <;> simp [basis, select, hi]
  | cons x xs ih =>
    cases d with
    | nil =>
      have h : branch i (x :: xs) [] = select i x 0 :: branch i xs [] := by
        cases xs <;> rfl
      simp only [h, basis, ih]
      by_cases hi : i = 0 <;> simp [basis, select, hi]
    | cons y ys =>
      simp only [branch, basis, ih]
      by_cases hi : i = 0 <;> simp [basis, select, hi]

/-- The coefficients represent the entire trajectory, for every time. -/
def Poly (f : ℕ → ℕ) (c : List ℕ) : Prop := ∀ n, f n = eval c n

variable {f g : ℕ → ℕ} {c d : List ℕ}

theorem Poly.fixed (x : ℕ) : Poly (fun _ => x) [x] := fun _ => rfl

theorem Poly.eval (c : List ℕ) : Poly (WalkNewton.eval c) c := fun _ => rfl

/-- Replace a coefficient vector before taking another product. The
trajectory itself (including its original seeds) is unchanged. -/
theorem Poly.normalize (h : Poly f c) (e : c = d) : Poly f d := e ▸ h

#qsym_check_axioms Poly.normalize

theorem Poly.add (h : Poly f c) (p : Poly g d) :
    Poly (fun n => f n + g n) (WalkNewton.add c d) :=
  fun n => (congrArg₂ Nat.add (h n) (p n)).trans (eval_add c d n).symm

theorem Poly.mul (h : Poly f c) (p : Poly g d) :
    Poly (fun n => f n * g n) (WalkNewton.mul c d) :=
  fun n => (congrArg₂ Nat.mul (h n) (p n)).trans (eval_mul c d n).symm

theorem Poly.left (x : ℕ) (h : Poly f c) :
    Poly (fun n => x * f n) (c.map (x * ·)) := by
  intro n
  dsimp only
  rw [h, eval_eq, eval_eq, basis_left]

theorem Poly.right (h : Poly f c) (x : ℕ) :
    Poly (fun n => f n * x) (c.map (· * x)) := by
  intro n
  dsimp only
  rw [h, eval_eq, eval_eq, Nat.mul_comm _ x, ← basis_left]
  exact congrArg (basis n 0) (congrArg (fun r => List.map r c) (funext (Nat.mul_comm x)))

theorem Poly.cond (i : ℕ) (h : Poly f c) (p : Poly g d) :
    Poly (fun n => select i (f n) (g n)) (branch i c d) := by
  intro n
  simp only [h n, p n, eval_eq, basis_branch]

theorem start (seed : ℕ) (_h : Poly f c) : eval (seed :: c) 0 = seed := eval_zero _ _

theorem advance (seed : ℕ) (h : Poly f c) (n : ℕ) :
    eval (seed :: c) n + f n = eval (seed :: c) (n+1) :=
  (congrArg (Nat.add _) (h n)).trans (eval_succ _ _ _).symm

theorem zero (h : Poly f c) : integral c 0 = 0 :=
  Nat.add_left_cancel (start 0 h)

theorem next (h : Poly f c) (n : ℕ) : integral c n + f n = integral c (n+1) := by
  have e := advance 0 h n
  simp only [eval, Nat.zero_add] at e
  exact e

#qsym_check_axioms zero
#qsym_check_axioms next
#qsym_check_axioms Poly.fixed
#qsym_check_axioms Poly.eval
#qsym_check_axioms Poly.add
#qsym_check_axioms Poly.mul
#qsym_check_axioms Poly.left
#qsym_check_axioms Poly.right
#qsym_check_axioms Poly.cond
#qsym_check_axioms start
#qsym_check_axioms advance

/-- Record the last value written by a row. Only an empty range
returns the seed. The witness may use other trajectories at any time. -/
theorem lastStart (seed : ℕ) (f : ℕ → ℕ) :
    (decide ((0 : ℕ) = 0)).toNat * seed + (decide ((0 : ℕ) < 0)).toNat * f (0 - 1) = seed := by
  simp

theorem lastAdvance (seed : ℕ) (f : ℕ → ℕ) (i : ℕ) :
    f i = (decide (i + 1 = 0)).toNat * seed + (decide (0 < i + 1)).toNat * f (i + 1 - 1) := by
  simp

#qsym_check_axioms lastStart
#qsym_check_axioms lastAdvance
end QSym.WalkNewton
