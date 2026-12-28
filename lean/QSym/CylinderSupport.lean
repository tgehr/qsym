import QSym.CylinderLaw

/-! A guard on a joint weight can supply a support bound for any earlier draw.
    Keep the weight unchanged, and insert the same guard on that draw. -/

set_option linter.unusedSectionVars false
noncomputable section
namespace QSym.Distribution.Cylinder
open MeasureTheory RealTerm
variable [Values] {F : Label → (ℕ → ℝ) → ℝ} {xs : List ℝ}

theorem Obs.lebesgue {t : ℝ → Option ℝ} {e : Program}
    (h : ∀ x, t x = e.test F (x :: xs)) :
    Obs lebesgueValue t ((Program.draw (.term .one) e).test F xs) := by
  rw [funext h]
  rfl
#qsym_check_axioms Obs.lebesgue

/-- When the continuing program gives zero off a guard, insert that guard on
    the draw. We require a genuine zero, since multiplication by zero in a
    partial integral does not turn a missing value into a defined one. -/
theorem Obs.confine {β : Type} {d : Option (D β)} {t : β → Option ℝ} {w : Piece} {e : Program}
    (c : Cond) (h : Obs d t ((Program.draw w e).test F xs))
    (hz : ∀ x, c.holds (x :: xs) = false → e.test F (x :: xs) = some 0) :
    Obs d t ((Program.draw (.mask c w) e).test F xs) := by
  refine Eq.trans h ?_
  simp only [Program.test, Piece.denote]
  apply congrArg (partialIntegral volume)
  funext x
  cases hc : c.holds (x :: xs) with
  | true => rfl
  | false => simp [hz x hc, Value.mul]
#qsym_check_axioms Obs.confine

namespace Vanish

theorem both {c d : Cond} {p : Prop} (h : (Cond.and c d).holds xs = false)
    (hc : c.holds xs = false → p) (hd : d.holds xs = false → p) : p := by
  cases e : c.holds xs with
  | false => exact hc e
  | true => exact hd (by simpa [Cond.holds, e] using h)

theorem left {c d : Cond} (h : c.holds xs = false) : (Cond.and c d).holds xs = false := by
  simp [Cond.holds, h]

theorem right {c d : Cond} (h : d.holds xs = false) : (Cond.and c d).holds xs = false := by
  simp [Cond.holds, h]

/-- An intermediate coordinate can be dropped from the support bound,
    even when one or both of the original inequalities were strict. -/
theorem strict {a b : Term} (h : (Cond.le a b).holds xs = false) :
    (Cond.lt a b).holds xs = false := by
  simp only [Cond.holds, decide_eq_false_iff_not] at h ⊢
  exact fun lt => h lt.le

private theorem via {p : Prop} (a b c : Term) (h : (Cond.le a c).holds xs = false)
    (l : (Cond.le a b).holds xs = false → p) (r : (Cond.le b c).holds xs = false → p) : p := by
  simp only [Cond.holds, decide_eq_false_iff_not] at h l r
  by_cases h' : a.denote xs ≤ b.denote xs
  · exact r fun t => h (le_trans h' t)
  · exact l h'

variable {w v : Piece} {c : Cond} {e a b : Program}

theorem viaWeight (a b c : Term) (h : (Cond.le a c).holds xs = false)
    (l : (Cond.le a b).holds xs = false → w.denote xs = 0)
    (r : (Cond.le b c).holds xs = false → w.denote xs = 0) : w.denote xs = 0 :=
  via a b c h l r

theorem viaBody (a b c : Term) (h : (Cond.le a c).holds xs = false)
    (l : (Cond.le a b).holds xs = false → e.test F xs = some 0)
    (r : (Cond.le b c).holds xs = false → e.test F xs = some 0) : e.test F xs = some 0 :=
  via a b c h l r

theorem mask (h : c.holds xs = false) : (Piece.mask c w).denote xs = 0 := by
  simp [Piece.denote, h]

theorem inside (h : w.denote xs = 0) : (Piece.mask c w).denote xs = 0 := by
  simp [Piece.denote, h]

theorem first (h : w.denote xs = 0) : (Piece.mul w v).denote xs = 0 := by
  simp [Piece.denote, h]

theorem second (h : v.denote xs = 0) : (Piece.mul w v).denote xs = 0 := by
  simp [Piece.denote, h]

theorem sum (h : w.denote xs = 0) (k : v.denote xs = 0) : (Piece.add w v).denote xs = 0 := by
  simp [Piece.denote, h, k]

theorem weighted (hf : Tame F) (hc : e.compact = true) (h : w.denote xs = 0) :
    (Program.scale w e).test F xs = some 0 := by
  simp [Program.test, Program.observed hf hc, h, Value.mul]

theorem scale (h : e.test F xs = some 0) : (Program.scale w e).test F xs = some 0 := by
  simp [Program.test, h, Value.mul]

theorem add (h : a.test F xs = some 0) (k : b.test F xs = some 0) :
    (Program.add a b).test F xs = some 0 := by
  simp [Program.test, h, k, Value.add]

theorem empty : Program.void.test F xs = some 0 := rfl

theorem rejected (h : c.holds xs = false) : (Program.choose c a .void).test F xs = some 0 := by
  simp [Program.test, h]

theorem rejectedNot (h : (Cond.not c).holds xs = false) :
    (Program.choose c .void b).test F xs = some 0 := by
  simp [Cond.holds] at h
  simp [Program.test, h]

theorem choose (h : a.test F xs = some 0) (k : b.test F xs = some 0) :
    (Program.choose c a b).test F xs = some 0 := by
  simp [Program.test, h, k]

private theorem nothing {f : ℝ → Option ℝ} (h : ∀ y, f y = some 0) :
    partialIntegral volume f = some 0 := by
  rw [funext h]
  exact (Convolution.partial_of_integrable (integrable_zero ℝ ℝ volume)).trans
    (congrArg some (integral_zero ℝ ℝ))

theorem draw (h : ∀ y, e.test F (y :: xs) = some 0) :
    (Program.draw w e).test F xs = some 0 := by
  apply nothing
  intro y
  simp [h, Value.mul]

theorem density (hf : Tame F) (hc : e.compact = true) (h : ∀ y, w.denote (y :: xs) = 0) :
    (Program.draw w e).test F xs = some 0 := by
  apply nothing
  intro y
  simp [Program.observed hf hc, h, Value.mul]

#qsym_check_axioms rejected
#qsym_check_axioms rejectedNot
#qsym_check_axioms draw
#qsym_check_axioms density
#qsym_check_axioms weighted

end Vanish
end QSym.Distribution.Cylinder
