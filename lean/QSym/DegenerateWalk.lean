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

/-- Specialize the finite-walk law to one atom of unit weight. -/
theorem fixed_point (s m b : ℕ) (p : ℝ) (n : ℕ) {F : Body ℕ ℕ} {v : ℕ}
    (point : ∀ t, moments s m b p n t = t v)
    (start : ∀ g, (F g).bind (· 0) = some (.dirac s))
    (step : ∀ i, Step F id (fun _ x => x) m b p i) :
    Normalized ((Recursion.fixedValue (some F)).bind (fun f => (some n).bind f))
      (some (.dirac v)) := by
  obtain ⟨z, hz, mass, h⟩ := fixed s m b p n (N := 1) (w := fun _ => 1)
    (v := fun _ => v) (by intro t; simp [point]) start step
  refine ⟨z, hz, mass, ?_⟩
  intro t
  rw [h t, pair_atoms]
  simp [integrate]

#qsym_check_axioms moments_zero
#qsym_check_axioms moments_one
#qsym_check_axioms moments_one_add
#qsym_check_axioms fixed_point

macro "qsym_point_walk " s:term:max m:term:max b:term:max p:term:max n:term:max point:term:max : tactic =>
  `(tactic| (
    qsym_walk_eval
    refine fixed_point $s $m $b $p $n $point (by qsym_walk_start) ?_
    qsym_walk_step i
    intro x T t h
    norm_num [bindValue, Distribution.bind, Value.add, Value.mul, integrate, h, addValue,
      scaleValue, one_div] <;> ring_nf <;> simp
  ))

end QSym.Distribution.BinaryWalk
