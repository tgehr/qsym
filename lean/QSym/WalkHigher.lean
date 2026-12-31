import QSym.TrialRead
import QSym.BatchRead
import QSym.VisitRead

/-! Higher binomial factors in polynomial readouts. The recurrence
(n-k) choose(n,k) = (k+1) choose(n,k+1) shifts only the clock degree.
Thus an existing table can keep all of its conditional count indices.
A signed linear combination is used internally, but the new entry has
a nonnegative rational witness checked without signed division. -/
noncomputable section
namespace QSym
open GeometricScope

namespace WalkHigher

def next (k : ℕ) (x y : ℝ) : ℝ := (x + y * (-(k:ℝ))) * ((k:ℝ)+1)⁻¹

theorem choose (n k : ℕ) :
    next k (n * (n.choose k:ℝ)) (n.choose k) = (n.choose (k+1):ℝ) := by
  rw [next, PowerTable.shift]
  have h : (k:ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

variable {k : ℕ} {x y a b c d : ℝ}

theorem add (k : ℕ) (p : next k a c = x) (q : next k b d = y) :
    next k (a+b) (c+d) = x+y := by
  rw [← p, ← q]
  unfold next
  ring

theorem left (z : ℝ) (p : next k a b = x) : next k (z*a) (z*b) = z*x := by
  rw [← p]
  unfold next
  ring

theorem right (p : next k a b = x) (z : ℝ) : next k (a*z) (b*z) = x*z := by
  rw [← p]
  unfold next
  ring

theorem congr (k : ℕ) (p : a = c) (q : b = d) :
    next k a b = next k c d := congrArg₂ (next k) p q

theorem exact (k : ℕ) {u v w z : ℕ} (h : Fraction x u v) (g : Fraction y w z)
    (m n : ℕ) (hn : 0 < n)
    (eq : u*z*n = k*w*v*n + m*v*z*(k+1)) :
    Fraction (next k x y) m n := by
  have hv : (0:ℝ) < v := by exact_mod_cast h.1
  have hz : (0:ℝ) < z := by exact_mod_cast g.1
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hk : (k:ℝ)+1 ≠ 0 := by positivity
  have he : (u:ℝ)*z*n = k*w*v*(n:ℝ) + m*v*z*((k:ℝ)+1) := by exact_mod_cast eq
  refine ⟨hn, ?_⟩
  rw [h.2, g.2]
  unfold next ratio
  field_simp
  linear_combination he

#qsym_check_axioms choose
#qsym_check_axioms add
#qsym_check_axioms left
#qsym_check_axioms right
#qsym_check_axioms congr
#qsym_check_axioms exact
end WalkHigher

theorem GeometricScope.Factor.next {T : Powers → Powers} (k : ℕ)
    (h : Factor (fun i => (i.choose k:ℝ)) T) :
    Factor (fun i => (i.choose (k+1):ℝ))
      (fun G n t => WalkHigher.next k (T G (n+1) t) (T G n t)) := by
  simp_rw [← WalkHigher.choose _ k]
  exact ((Factor.index.mul h).add (h.right (-(k:ℝ)))).right ((k:ℝ)+1)⁻¹

theorem TrialRead.Factor.next {T : TrialRead.Table → TrialRead.Table} (k : ℕ)
    (h : TrialRead.Factor (fun i _ => (i.choose k:ℝ)) T) :
    TrialRead.Factor (fun i _ => (i.choose (k+1):ℝ))
      (fun G n t s u => WalkHigher.next k (T G (n+1) t s u) (T G n t s u)) := by
  simp_rw [← WalkHigher.choose _ k]
  exact ((TrialRead.Factor.index.mul h).add (h.right (-(k:ℝ)))).right ((k:ℝ)+1)⁻¹

theorem BatchRead.Factor.next {rs : BatchRead.Rates} {T : BatchRead.Table rs → BatchRead.Table rs}
    (k : ℕ) (h : BatchRead.Factor (rs := rs) (fun i _ => (i.choose k:ℝ)) T) :
    BatchRead.Factor (rs := rs) (fun i _ => (i.choose (k+1):ℝ))
      (fun G n t w => WalkHigher.next k (T G (n+1) t w) (T G n t w)) := by
  simp_rw [← WalkHigher.choose _ k]
  exact (((BatchRead.Factor.index rs).mul h).add (h.right (-(k:ℝ)))).right ((k:ℝ)+1)⁻¹

theorem VisitRead.Factor.next {rs : VisitTree.Tree} {T : VisitRead.Table rs → VisitRead.Table rs}
    (k : ℕ) (h : VisitRead.Factor (rs := rs) (fun i _ => (i.choose k:ℝ)) T) :
    VisitRead.Factor (rs := rs) (fun i _ => (i.choose (k+1):ℝ))
      (fun G n t w => WalkHigher.next k (T G (n+1) t w) (T G n t w)) := by
  simp_rw [← WalkHigher.choose _ k]
  exact (((VisitRead.Factor.index rs).mul h).add (h.right (-(k:ℝ)))).right ((k:ℝ)+1)⁻¹

#qsym_check_axioms GeometricScope.Factor.next
#qsym_check_axioms TrialRead.Factor.next
#qsym_check_axioms BatchRead.Factor.next
#qsym_check_axioms VisitRead.Factor.next
end QSym
