import QSym.BinaryWalk
import Mathlib.Algebra.GeomSum

/-! A zero-probability branch may still appear in the fixed point. Its
coefficient cancels on total terminal tests, leaving a single orbit. -/
namespace QSym.Distribution.BinaryWalk
open Finset

theorem moments_zero (s m b n : ℕ) (t : ℕ → ℝ) :
    moments s m b 0 n t = t (s*m^n) := by
  induction n generalizing t with
  | zero => simp [moments]
  | succ n ih =>
    rw [moments, ih]
    simp only [sub_zero, one_mul, zero_mul, add_zero, pow_succ]
    congr 1
    ring

private theorem certain (s m b n : ℕ) (t : ℕ → ℝ) :
    moments s m b 1 n t = t (s*m^n + b*(∑ i ∈ range n, m^i)) := by
  induction n generalizing t with
  | zero => simp [moments]
  | succ n ih =>
    rw [moments, ih, sum_range_succ']
    simp only [sub_self, zero_mul, one_mul, zero_add, pow_succ, pow_zero, ← sum_mul]
    congr 1
    ring

theorem moments_one (s m b n : ℕ) (hm : 1 < m) (t : ℕ → ℝ) :
    moments s m b 1 n t = t (s*m^n + b*((m^n-1)/(m-1))) := by
  rw [certain, Nat.geomSum_eq hm]

theorem moments_one_add (s b n : ℕ) (t : ℕ → ℝ) :
    moments s 1 b 1 n t = t (s+b*n) := by
  simp [certain]

#qsym_check_axioms moments_zero
#qsym_check_axioms moments_one
#qsym_check_axioms moments_one_add

end QSym.Distribution.BinaryWalk
