import QSym.WalkChoice

/-! Contract one stored coin without splitting the continuation or
duplicating unrelated summands. Both factors of a product may read the
same bit, so only pull a factor out if it is constant in that bit. -/
namespace QSym.WalkChoice
open GeometricScope

variable {q p u v a b x y : ℝ}

theorem meanFixed (m n : ℕ) (hn : 0 < n) (x : ℝ) :
    ratio n (m+n) * x + ratio m (m+n) * x = x := by
  have d : (0:ℝ) < (m:ℝ) + n := by positivity
  simp only [ratio, Nat.cast_add]
  field_simp
  ring

theorem meanAdd (h : q*u + p*v = x) (k : q*a + p*b = y) :
    q*(u+a) + p*(v+b) = x+y := by rw [← h,← k]; ring

theorem meanLeft (a : ℝ) (h : q*u + p*v = x) :
    q*(a*u) + p*(a*v) = a*x := by rw [← h]; ring

theorem meanRight (h : q*u + p*v = x) (a : ℝ) :
    q*(u*a) + p*(v*a) = x*a := by rw [← h]; ring

#qsym_check_axioms meanFixed
#qsym_check_axioms meanAdd
#qsym_check_axioms meanLeft
#qsym_check_axioms meanRight
end QSym.WalkChoice
