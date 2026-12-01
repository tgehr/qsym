import QSym.CFiniteRecurrence

namespace QSym.CFiniteRecurrence.Lagged
open CFinite
variable {R : Type} [CommSemiring R] {k : ℕ}

-- A recursion on the last d values with a C-finite forcing:
-- f(n+d) = ∑ i, c i * f(n+i) + s(n+d).
inductive Expr (R : Type) (d : ℕ) where
  | force (s : Sequence R)
  | previous (index : Fin d)
  | add (a b : Expr R d)
  | left (c : R) (a : Expr R d)
  | right (a : Expr R d) (c : R)

def Expr.coefficient {d : ℕ} : Expr R d → Fin d → R
  | .force _ => fun _ => 0
  | .previous j => fun i => if i=j then 1 else 0
  | .add a b => fun i => a.coefficient i + b.coefficient i
  | .left c a => fun i => c * a.coefficient i
  | .right a c => fun i => a.coefficient i * c

def Expr.forcing {d : ℕ} : Expr R d → Sequence R
  | .force s => s
  | .previous _ => .zero
  | .add a b => a.forcing.plus b.forcing
  | .left c a => a.forcing.left c
  | .right a c => a.forcing.right c

def Expr.eval {d : ℕ} (add mul : Option R → Option R → Option R) (x : Fin d → Option R) (n : ℕ) :
    Expr R d → Option R
  | .force s => some (s.value n)
  | .previous i => x i
  | .add a b => add (a.eval add mul x n) (b.eval add mul x n)
  | .left c a => mul (some c) (a.eval add mul x n)
  | .right a c => mul (a.eval add mul x n) (some c)

theorem Expr.eval_some {d : ℕ} (e : Expr R d) (x : Fin d → R) (n : ℕ) :
    e.eval Value.add Value.mul (fun i => some (x i)) n =
      some ((∑ i, e.coefficient i * x i) + e.forcing.value n) := by
  induction e with
  | force s => simp [eval, coefficient, forcing]
  | previous j => simp [eval, coefficient, forcing]
  | add a b ha hb =>
    simp only [eval, ha, hb, Value.add, Option.some_bind, Option.map_some, coefficient, forcing,
      Sequence.plus_value, add_mul, Finset.sum_add_distrib]
    congr 1; ring
  | left c a ha =>
    simp only [eval, ha, Value.mul, Option.some_bind, Option.map_some, coefficient, forcing,
      Sequence.left_value, mul_add, Finset.mul_sum, mul_assoc]
  | right a c ha =>
    simp only [eval, ha, Value.mul, Option.some_bind, Option.map_some, coefficient, forcing,
      Sequence.right_value, add_mul, Finset.sum_mul]
    congr 2
    apply Finset.sum_congr rfl; intro i _; ring

-- Shift the last d values and advance the forcing state alongside the
-- newest one: the forcing coordinates of state n hold the state at n+d-1.
def matrix (e : Expr R (k+1)) : Matrix (Fin ((k+1)+e.forcing.size)) (Fin ((k+1)+e.forcing.size)) R :=
  Fin.addCases
    (fun i : Fin (k+1) => if i.val<k then
        Fin.addCases (fun j : Fin (k+1) => if j.val=i.val+1 then 1 else 0) (fun _ => 0)
      else Fin.addCases e.coefficient (fun j => dot e.forcing.output (fun l => e.forcing.matrix l j)))
    (fun i => Fin.addCases (fun _ => 0) (e.forcing.matrix i))

def initial (e : Expr R (k+1)) (v : Fin (k+1) → R) : Fin ((k+1)+e.forcing.size) → R :=
  Fin.addCases v (Prefix.advance e.forcing k)

def state (e : Expr R (k+1)) (v : Fin (k+1) → R) (n : ℕ) := (matrix e ^ n).mulVec (initial e v)

theorem state_zero (e : Expr R (k+1)) (v : Fin (k+1) → R) : state e v 0 = initial e v := by simp [state]
theorem state_succ (e : Expr R (k+1)) (v : Fin (k+1) → R) (n : ℕ) :
    state e v (n+1) = (matrix e).mulVec (state e v n) := by
  rw [state, pow_succ', ← Matrix.mulVec_mulVec]; rfl

theorem auxiliary (e : Expr R (k+1)) (v : Fin (k+1) → R) (n : ℕ) :
    (fun i => state e v n (Fin.natAdd (k+1) i)) = e.forcing.state (n+k) := by
  induction n with
  | zero => funext i; simp [state_zero, initial, Prefix.advance_eq]
  | succ n ih =>
    rw [show n+1+k=(n+k)+1 by omega, Sequence.state_succ, ← ih]
    funext i
    rw [state_succ]
    simp [matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_add]

theorem shift (e : Expr R (k+1)) (v : Fin (k+1) → R) (n : ℕ) (i : Fin k) :
    state e v (n+1) (Fin.castAdd _ i.castSucc) = state e v n (Fin.castAdd _ i.succ) := by
  rw [state_succ]
  simp only [Matrix.mulVec, dotProduct]
  rw [Fin.sum_univ_add]
  simp only [matrix, Fin.addCases_left, Fin.coe_castSucc, i.isLt, ↓reduceIte, Fin.addCases_right,
    zero_mul, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single i.succ]
  · simp
  · intro j _ hj
    have : j.val≠i.val+1 := fun h => hj (Fin.ext (by simpa using h))
    simp [this]
  · simp

theorem last (e : Expr R (k+1)) (v : Fin (k+1) → R) (n : ℕ) :
    state e v (n+1) (Fin.castAdd _ (Fin.last k)) =
      (∑ i, e.coefficient i * state e v n (Fin.castAdd _ i)) + e.forcing.value (n+k+1) := by
  rw [state_succ]
  simp only [Matrix.mulVec, dotProduct]
  rw [Fin.sum_univ_add]
  simp only [matrix, Fin.addCases_left, Fin.val_last, lt_irrefl, ↓reduceIte, Fin.addCases_right]
  congr 1
  rw [← dot_eq]
  change dot (fun j => dot e.forcing.output (fun l => e.forcing.matrix l j))
    (fun j => state e v n (Fin.natAdd (k+1) j)) = _
  rw [auxiliary, dot_matrix, ← Sequence.state_succ]
  rfl

theorem state_index (e : Expr R (k+1)) (v : Fin (k+1) → R) (i : Fin (k+1)) :
    ∀ n, state e v n (Fin.castAdd _ i) = state e v (n+i.val) (Fin.castAdd _ 0) := by
  induction i using Fin.induction with
  | zero => intro n; simp
  | succ i ih =>
    intro n
    rw [← shift, ih]
    congr 1
    simp only [Fin.val_succ, Fin.coe_castSucc]
    omega

def sequence (e : Expr R (k+1)) (v : Fin (k+1) → R) (n : ℕ) := state e v n (Fin.castAdd _ 0)

theorem sequence_initial (e : Expr R (k+1)) (v : Fin (k+1) → R) (i : Fin (k+1)) :
    sequence e v i.val = v i := by
  have h := state_index e v i 0
  rw [state_zero, zero_add] at h
  rw [sequence, ← h]
  simp [initial]

theorem recurrence (e : Expr R (k+1)) (v : Fin (k+1) → R) (n : ℕ) :
    sequence e v (n+(k+1)) = (∑ i, e.coefficient i * sequence e v (n+i.val)) + e.forcing.value (n+(k+1)) := by
  have h := state_index e v (Fin.last k) (n+1)
  rw [last, Fin.val_last, show n+1+k=n+(k+1) by omega] at h
  rw [sequence, ← h, show n+k+1=n+(k+1) by omega]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [state_index]
  rfl

theorem solve (p : Recursion.Program ℕ R R) (add mul : Option R → Option R → Option R)
    (ha : add=Value.add) (hm : mul=Value.mul) (e : Expr R (k+1)) (v : Fin (k+1) → R)
    (hb : ∀ g (i : Fin (k+1)), p.eval g i.val = some (v i))
    (hs : ∀ g n, p.eval g (n+(k+1)) = e.eval add mul (fun i => g (n+i.val)) (n+(k+1))) :
    FixedPoint.value p.functional = fun n => some (sequence e v n) := by
  subst add; subst mul
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [← p.unfold]
    by_cases hn : n<k+1
    · exact (hb _ ⟨n,hn⟩).trans (congrArg some (sequence_initial e v ⟨n,hn⟩).symm)
    · obtain ⟨m,rfl⟩ : ∃ m, n=m+(k+1) := ⟨n-(k+1), by omega⟩
      rw [hs]
      have h (i : Fin (k+1)) : FixedPoint.value p.functional (m+i.val) = some (sequence e v (m+i.val)) :=
        ih _ (by have := i.isLt; omega)
      simp only [h, Expr.eval_some, recurrence]

theorem solve_matrix (p : Recursion.Program ℕ R R) (add mul : Option R → Option R → Option R)
    (ha : add=Value.add) (hm : mul=Value.mul) (e : Expr R (k+1)) (v : Fin (k+1) → R)
    (hb : ∀ g (i : Fin (k+1)), p.eval g i.val = some (v i))
    (hs : ∀ g n, p.eval g (n+(k+1)) = e.eval add mul (fun i => g (n+i.val)) (n+(k+1)))
    (z o : R) (hz : z=0) (ho : o=1)
    (m : Option (Matrix (Fin ((k+1)+e.forcing.size)) (Fin ((k+1)+e.forcing.size)) R))
    (a : Option (Fin ((k+1)+e.forcing.size) → R))
    (hmat : m=some (matrix e)) (hv : a=some (initial e v)) :
    FixedPoint.value p.functional = fun n => Tensor.getValue
      (Tensor.matvecValue add mul z ((k+1)+e.forcing.size) ((k+1)+e.forcing.size)
        (Tensor.matrixPowerValue add mul z o ((k+1)+e.forcing.size) m (some n)) a) (some 0) := by
  subst z; subst o; subst add; subst mul
  rw [hmat, hv, solve p _ _ rfl rfl e v hb hs]
  funext n
  rw [AffineRecurrence.power_some, Tensor.matvecValue_some Value.add Value.mul (fun _ _ => rfl) (fun _ _ => rfl)]
  have hpos : 0<(k+1)+e.forcing.size := by omega
  simp only [Tensor.getValue, hpos, ↓reduceDIte, sequence, state, Option.some_bind, Matrix.mulVec, dotProduct]
  rfl

#qsym_check_axioms solve_matrix

end QSym.CFiniteRecurrence.Lagged
