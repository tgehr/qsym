import QSym.RowEvidence

/-! Bounds on a position and a size are checked only under the prefix
invariant i < n. The three coefficient checks are the constant and the
two slopes in coordinates i and n-i-1. -/
noncomputable section
namespace QSym.Distribution.IndependentProduct.StagedRow
open Functions

structure Line where
  base : ℤ
  index : ℤ
  size : ℤ
  deriving DecidableEq

namespace Line

def add (a b : Line) : Line := ⟨a.base+b.base, a.index+b.index, a.size+b.size⟩
def sub (a b : Line) : Line := ⟨a.base-b.base, a.index-b.index, a.size-b.size⟩
def mul (k : ℕ) (a : Line) : Line := ⟨k*a.base, k*a.index, k*a.size⟩
def atIndex (a : Line) (n i : ℕ) : ℤ := a.base + a.index*i + a.size*n
def nonnegative (a : Line) : Bool :=
  decide (0 ≤ a.base + a.size ∧ 0 ≤ a.size ∧ 0 ≤ a.index + a.size)

variable {n i : ℕ}
theorem lower (h : i < n) {a : Line} (ha : a.nonnegative = true) : 0 ≤ a.atIndex n i := by
  obtain ⟨hc, hn, hi⟩ := of_decide_eq_true ha
  have hs : (0 : ℤ) ≤ n - (i : ℤ) - 1 := by omega
  have h₁ := mul_nonneg hn hs
  have h₂ := mul_nonneg hi (Int.natCast_nonneg i)
  unfold atIndex
  linarith

theorem le (h : i < n) {a b : Line} (hab : (b.sub a).nonnegative = true) :
    a.atIndex n i ≤ b.atIndex n i := by
  have hh := lower h hab
  simp only [atIndex, sub] at *
  linarith

end Line

inductive Index where
  | position | size | constant (k : ℕ)
  | plus (a b : Index) | minus (a b : Index)
  | left (k : ℕ) (a : Index) | right (a : Index) (k : ℕ)

namespace Index

def line : Index → Line
  | .position => ⟨0,1,0⟩
  | .size => ⟨0,0,1⟩
  | .constant k => ⟨k,0,0⟩
  | .plus a b => a.line.add b.line
  | .minus a b => a.line.sub b.line
  | .left k a | .right a k => a.line.mul k

def valid : Index → Bool
  | .position | .size | .constant _ => true
  | .plus a b => a.valid && b.valid
  | .minus a b => a.valid && b.valid && (a.line.sub b.line).nonnegative
  | .left _ a | .right a _ => a.valid

def read (n i : ℕ) : Index → Option ℕ
  | .position => some i
  | .size => some n
  | .constant k => some k
  | .plus a b => addN.apply (a.read n i) (b.read n i)
  | .minus a b => subN.apply (a.read n i) (b.read n i)
  | .left k a => mulN.apply (some k) (a.read n i)
  | .right a k => mulN.apply (a.read n i) (some k)

def value (a : Index) (n i : ℕ) := (a.line.atIndex n i).toNat

variable {n i : ℕ}
theorem exactRead (a : Index) (h : i < n) (ha : a.valid = true) :
    ∃ x : ℕ, a.read n i = some x ∧ (x : ℤ) = a.line.atIndex n i := by
  induction a with
  | minus a b ia ib =>
    simp only [valid, Bool.and_eq_true] at ha
    obtain ⟨x,hx,ex⟩ := ia ha.1.1
    obtain ⟨y,hy,ey⟩ := ib ha.1.2
    have lt : y ≤ x := by
      have := Line.le h ha.2
      omega
    refine ⟨x-y, by simp [read, hx, hy, subN, Function2.apply, lt], ?_⟩
    rw [Int.ofNat_sub lt, ex, ey]
    simp only [line, Line.atIndex, Line.sub]
    ring
  | plus a b ia ib =>
    simp only [valid, Bool.and_eq_true] at ha
    obtain ⟨x,hx,ex⟩ := ia ha.1
    obtain ⟨y,hy,ey⟩ := ib ha.2
    refine ⟨x+y, by simp [read, hx, hy, addN, Function2.apply], ?_⟩
    rw [Nat.cast_add, ex, ey]
    simp only [line, Line.atIndex, Line.add]
    ring
  | left k a ih | right a k ih =>
    obtain ⟨x,hx,ex⟩ := ih ha
    refine ⟨k*x, by simp [read, hx, mulN, Function2.apply, mul_comm], ?_⟩
    rw [Nat.cast_mul, ex]
    simp only [line, Line.atIndex, Line.mul]
    ring
  | _ => simp [read, line, Line.atIndex]

theorem eval {a : Index} (h : i < n) (ha : a.valid = true) :
    a.read n i = some (a.value n i) := by
  obtain ⟨x,hx,ex⟩ := exactRead a h ha
  simp [hx, value, ←ex]

theorem le {a b : Index} (h : i < n) (hab : (b.line.sub a.line).nonnegative = true) :
    a.value n i ≤ b.value n i :=
  Int.toNat_le_toNat (Line.le h hab)

def positive (a : Index) := (a.line.sub ⟨1,0,0⟩).nonnegative

theorem pos {a : Index} (h : i < n) (ha : a.positive = true) :
    0 < a.value n i := by
  have e : (constant 1).value n i = 1 := by simp [value, line, Line.atIndex]
  have hh := le (a := .constant 1) (b := a) h ha
  rw [e] at hh
  exact hh

end Index
#qsym_check_axioms Index.exactRead
#qsym_check_axioms Index.pos
end QSym.Distribution.IndependentProduct.StagedRow
