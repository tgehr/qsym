import QSym.CFinite
import QSym.RefinementBase

/- Compare two natural exponential polynomials from the same index.
   A certificate gives a finite prefix, followed by a coefficientwise
   proof of the cross-multiplied ratio inequality. -/
namespace QSym.NaturalGrowth
open CFinite.Coefficients

/-- A form represents the original partial expression at every defined
index. If evaluation fails, the comparison makes no additional claim. -/
def Form (n e : Option ℕ) (b : ℕ) (xs : List ℕ) :=
  Value.Refines e (some (eval (n.getD 0) xs * b ^ (n.getD 0)))

theorem constant (n : Option ℕ) (c : ℕ) : Form n (some c) 1 [c] := by
  simp [Form, eval, Value.refines_refl]

theorem index (n : Option ℕ) : Form n n 1 [0,1] := by
  cases n <;> simp [Form, eval, Value.Refines]

theorem geometric (n : Option ℕ) (b : ℕ) :
    Form n (Functions.powNN.apply (some b) n) b [1] := by
  cases n with
  | none => intro v hv; contradiction
  | some n =>
    apply Value.refines_of_eq
    rw [AffineRecurrence.apply2_some _ _ _ True.intro]
    simp [Functions.powNN, eval]

variable {n e f : Option ℕ} {a b : ℕ} {xs ys : List ℕ}

theorem add (h : Form n e b xs) (k : Form n f b ys) :
    Form n (Functions.addN.apply e f) b (plus xs ys) := by
  apply (Value.refines_function2 Functions.addN h k).trans
  apply Value.refines_of_eq
  rw [AffineRecurrence.apply2_some _ _ _ True.intro, eval_plus, add_mul]
  rfl

theorem mul (h : Form n e a xs) (k : Form n f b ys) :
    Form n (Functions.mulN.apply e f) (a*b) (times xs ys) := by
  apply (Value.refines_function2 Functions.mulN h k).trans
  apply Value.refines_of_eq
  rw [AffineRecurrence.apply2_some _ _ _ True.intro, eval_times, mul_pow, mul_mul_mul_comm]
  rfl

theorem pow (r : ℕ) (h : Form n e a xs) :
    Form n (e.map (· ^ r)) (a^r) (power xs r) := by
  apply (Value.refines_map (· ^ r) h).trans
  apply Value.refines_of_eq
  rw [eval_power, ← pow_mul, Nat.mul_comm r, pow_mul]
  exact congrArg some (mul_pow _ _ _)

theorem powN (r : ℕ) (h : Form n e a xs) :
    Form n (Functions.powNN.apply e (some r)) (a^r) (power xs r) := by
  have he : Functions.powNN.apply e (some r) = e.map (· ^ r) := by
    cases e with
    | none => rfl
    | some e => exact AffineRecurrence.apply2_some _ _ _ True.intro
  rw [he]
  exact pow r h

def shift : List ℕ → List ℕ
  | [] => []
  | x :: xs => plus [x] (times [1,1] (shift xs))

def advance (b : ℕ) (xs : List ℕ) := times [b] (shift xs)

theorem eval_shift (n : ℕ) (xs : List ℕ) : eval n (shift xs) = eval (n+1) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [shift, eval_plus, eval_times, ih]
    simp [eval, Nat.add_comm 1 n]

theorem eval_advance (n b : ℕ) (xs : List ℕ) :
    eval n (advance b xs) = b * eval (n+1) xs := by
  rw [advance, eval_times, eval_shift]
  simp [eval]

def leCoeffs : List ℕ → List ℕ → Bool
  | [], _ => true
  | x :: xs, [] => decide (x = 0) && leCoeffs xs []
  | x :: xs, y :: ys => decide (x ≤ y) && leCoeffs xs ys

theorem eval_le (n : ℕ) (h : leCoeffs xs ys) : eval n xs ≤ eval n ys := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    cases ys with
    | nil =>
      simp only [leCoeffs, Bool.and_eq_true, decide_eq_true_eq] at h
      have hx := ih h.2
      simp only [eval] at hx
      simp [eval, h.1, Nat.eq_zero_of_le_zero hx]
    | cons y ys =>
      simp only [leCoeffs, Bool.and_eq_true, decide_eq_true_eq] at h
      exact Nat.add_le_add h.1 (Nat.mul_le_mul_left _ (ih h.2))

def check (a b : ℕ) : ℕ → List ℕ → List ℕ → Bool
  | 0, xs, ys =>
      decide (eval 0 xs ≤ eval 0 ys) && decide (0 < eval 0 ys) &&
        leCoeffs (times (advance a xs) ys) (times (advance b ys) xs)
  | r+1, xs, ys =>
      decide (eval 0 xs ≤ eval 0 ys) && check a b r (advance a xs) (advance b ys)

theorem sound {r : ℕ} (h : check a b r xs ys) (n : ℕ) :
    eval n xs * a^n ≤ eval n ys * b^n := by
  induction r generalizing xs ys n with
  | zero =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    induction n with
    | zero => simpa using h.1.1
    | succ n ih =>
      have hy : 0 < eval n ys := by
        cases ys with
        | nil => exact h.1.2
        | cons y ys =>
          have hy := h.1.2
          simp only [eval, zero_mul, add_zero] at hy
          exact Nat.add_pos_left hy _
      have step := eval_le n h.2
      rw [eval_times, eval_times, eval_advance, eval_advance] at step
      apply Nat.le_of_mul_le_mul_right _ hy
      calc
        _ = a * eval (n+1) xs * eval n ys * a^n := by ring
        _ ≤ b * eval (n+1) ys * eval n xs * a^n := Nat.mul_le_mul_right _ step
        _ = b * eval (n+1) ys * (eval n xs * a^n) := by ring
        _ ≤ b * eval (n+1) ys * (eval n ys * b^n) := Nat.mul_le_mul_left _ ih
        _ = _ := by ring
  | succ r ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    cases n with
    | zero => simpa using h.1
    | succ n =>
      have ht := ih h.2 n
      rw [eval_advance, eval_advance, mul_comm a, mul_comm b, mul_assoc, mul_assoc,
        ← pow_succ', ← pow_succ'] at ht
      exact ht

theorem bound (r : ℕ) (h : Form n e a xs) (k : Form n f b ys)
    (hc : check a b r xs ys) : Value.Refines (Functions.leN.apply e f) (some true) := by
  apply (Value.refines_function2 Functions.leN h k).trans
  apply Value.refines_of_eq
  rw [AffineRecurrence.apply2_some _ _ _ True.intro]
  exact congrArg some (decide_eq_true (sound hc _))

#qsym_check_axioms bound

end QSym.NaturalGrowth
