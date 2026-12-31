import QSym.WalkNewton
import Mathlib.Data.Nat.Choose.Cast

/-! Certify a binomial of a binomial at every natural argument. A supplied
list of natural coefficients represents the expansion in positive orders.
Checking finitely many integer samples suffices, since both sides have
known degree bounds. -/
namespace QSym.WalkCompose
open Polynomial

private def choose (n k : ℕ) := n.descFactorial k / k.factorial

private theorem choose_eq (n k : ℕ) : choose n k = n.choose k :=
  (Nat.choose_eq_descFactorial_div_factorial n k).symm

private def series (n k : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => choose n k * x + series n (k+1) xs

def checks (a b : ℕ) (cs : List ℕ) : Bool :=
  (List.range (max (b*a) cs.length + 1)).all fun n =>
    decide (choose (choose n a) b = series n 1 cs)

private theorem series_zero (k : ℕ) (cs : List ℕ) : series 0 (k+1) cs = 0 := by
  induction cs generalizing k with
  | nil => rfl
  | cons x xs ih => simp [series, choose_eq, ih]

private theorem series_succ (n k : ℕ) (cs : List ℕ) :
    series (n+1) (k+1) cs = series n (k+1) cs + series n k cs := by
  induction cs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    simp only [series, choose_eq, Nat.choose_succ_succ, ih]
    ring

private theorem integral_eq (n : ℕ) (cs : List ℕ) :
    WalkNewton.integral cs n = series n 1 cs := by
  induction n generalizing cs with
  | zero =>
    rw [WalkNewton.zero (WalkNewton.Poly.eval cs), series_zero 0]
  | succ n ih =>
    rw [← WalkNewton.next (WalkNewton.Poly.eval cs) n, series_succ n 0, ih]
    congr 1
    cases cs with
    | nil => rfl
    | cons x xs =>
      change x + WalkNewton.integral xs n = _
      rw [ih, series, choose_eq, Nat.choose_zero_right, one_mul]

noncomputable section
private def binomial (k : ℕ) : Polynomial ℝ :=
  C (k.factorial : ℝ)⁻¹ * descPochhammer ℝ k

private theorem binomial_degree (k : ℕ) : (binomial k).natDegree ≤ k :=
  (natDegree_C_mul_le _ _).trans (descPochhammer_natDegree ℝ k).le

private theorem binomial_eval (k n : ℕ) :
    (binomial k).eval (n : ℝ) = (choose n k : ℝ) := by
  simp [binomial, choose_eq, Nat.cast_choose_eq_descPochhammer_div ℝ,
    div_eq_mul_inv, mul_comm]

private def expansion (k : ℕ) : List ℕ → Polynomial ℝ
  | [] => 0
  | x :: xs => binomial (k+1) * C (x : ℝ) + expansion (k+1) xs

private theorem expansion_degree (k : ℕ) (cs : List ℕ) :
    (expansion k cs).natDegree ≤ k + cs.length := by
  induction cs generalizing k with
  | nil => simp [expansion]
  | cons x xs ih =>
    rw [expansion, List.length_cons]
    apply (natDegree_add_le _ _).trans
    apply max_le
    · exact (natDegree_mul_C_le _ _).trans ((binomial_degree _).trans (by omega))
    · exact (ih (k+1)).trans (by omega)

private theorem expansion_eval (k n : ℕ) (cs : List ℕ) :
    (expansion k cs).eval (n : ℝ) = (series n (k+1) cs : ℝ) := by
  induction cs generalizing k with
  | nil => simp [expansion, series]
  | cons x xs ih => simp [expansion, binomial_eval, ih, series]

private theorem compose_eval (a b n : ℕ) :
    ((binomial b).comp (binomial a)).eval (n : ℝ) = (choose (choose n a) b : ℝ) := by
  rw [eval_comp, binomial_eval, binomial_eval]

private theorem identity (a b : ℕ) (cs : List ℕ) (h : checks a b cs = true) :
    (binomial b).comp (binomial a) = expansion 0 cs := by
  apply sub_eq_zero.mp
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
    (f := fun i : Fin (max (b*a) cs.length + 1) => (i.val : ℝ))
  · intro i j he
    exact Fin.ext (Nat.cast_injective he)
  · intro i
    unfold checks at h
    have e := of_decide_eq_true ((List.all_eq_true.mp h) i.val (List.mem_range.mpr i.isLt))
    rw [eval_sub, compose_eval, expansion_eval, e, sub_self]
  · have deg : ((binomial b).comp (binomial a)).natDegree ≤ b*a :=
      natDegree_comp_le.trans (Nat.mul_le_mul (binomial_degree _) (binomial_degree _))
    simpa using Nat.lt_succ_of_le
      ((natDegree_sub_le _ _).trans (max_le_max deg (expansion_degree 0 cs)))

theorem expand (n a b : ℕ) (cs : List ℕ) (h : checks a b cs = true) :
    (n.choose a).choose b = WalkNewton.integral cs n := by
  have e := congrArg (fun p : Polynomial ℝ => p.eval (n : ℝ)) (identity a b cs h)
  dsimp only at e
  rw [compose_eval, expansion_eval] at e
  rw [integral_eq, ← choose_eq, ← choose_eq]
  exact Nat.cast_injective e

#qsym_check_axioms expand
end
end QSym.WalkCompose
