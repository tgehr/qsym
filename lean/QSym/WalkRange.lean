import QSym.WalkSemiring
import QSym.WalkThin

/-! Range bounds are captured before the first step. These definitions use
the signed alignment and width of the PSI range model. The lemmas expose
natural counters and lengths for trajectory proofs. -/
namespace QSym.WalkRange

private def start (lo hi step : Int) (leftOpen rightOpen : Bool) : Int :=
  let anchor := if leftOpen == rightOpen then (lo + hi).fdiv 2 else if leftOpen then hi else lo
  let offset := (anchor - lo).fmod step
  lo + (if leftOpen && offset == 0 then step else offset)

private def size (lo hi step : Int) (leftOpen rightOpen : Bool) : Nat :=
  let i := start lo hi step leftOpen rightOpen
  let width := (if 0 < step then hi - i else i - hi) + (if rightOpen then 0 else 1)
  (width.toNat + step.natAbs - 1) / step.natAbs

def first (lo hi s : Nat) (leftOpen rightOpen : Bool) : Nat :=
  (start lo hi s leftOpen rightOpen).toNat

def count (lo hi s : Nat) (leftOpen rightOpen : Bool) : Nat :=
  size lo hi s leftOpen rightOpen

def descending (lo hi s : Nat) : Nat :=
  size lo hi (-(s : Int)) false true

theorem unitFirst (lo hi : Nat) (l r : Bool) :
    first lo hi 1 l r = if l then lo+1 else lo := by
  cases l <;> simp [first, start, Int.fmod_one]

theorem unit (lo hi : Nat) (l r : Bool) :
    count lo hi 1 l r = (if r then hi else hi+1) - (if l then lo+1 else lo) := by
  cases l <;> cases r <;> simp [count, size, start, Int.fmod_one] <;> omega

theorem strideFirst (lo hi s : Nat) (_hs : 0 < s) : first lo hi s false true = lo := by
  simp [first, start, Int.zero_fmod]

theorem stride (lo hi s : Nat) (hs : 0 < s) :
    count lo hi s false true = (hi - lo + (s - 1)) / s := by
  have h : 0 < (s : Int) := by omega
  simp [count, size, start, Int.zero_fmod, h, Int.toNat_sub]
  congr 1
  omega

theorem down (lo hi s : Nat) (hs : 0 < s) :
    descending lo hi s = (lo - hi + (s - 1)) / s := by
  have h : ¬ 0 < -(s : Int) := by omega
  simp [descending, size, start, Int.zero_fmod, h, Int.toNat_sub]
  congr 1
  omega

/-- Cancel common polynomial terms even when the range is empty. -/
theorem cut (a b c x y : Nat) (ha : a = c+x) (hb : b = c+y) : a-b = x-y := by
  rw [ha, hb, Nat.add_sub_add_left]

/-- The numerator can contain arbitrary earlier draws in its quotient. -/
theorem split (a s q r : Nat) (h : a = s*q+r) (hr : r < s) : a/s = q := by
  rw [h, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, Nat.add_zero]

#qsym_check_axioms unitFirst
#qsym_check_axioms unit
#qsym_check_axioms strideFirst
#qsym_check_axioms stride
#qsym_check_axioms down
#qsym_check_axioms cut
#qsym_check_axioms split

/- A dependent continuation may exploit the support of an earlier
count. In particular the natural difference n-i denotes its misses. -/
open Distribution GeometricBind WalkTrials in
theorem onSupport {α : Type} (n : Nat) (p : ℚ) (f g : Nat → C α)
    (h : ∀ i, i ≤ n → Same (f i) (g i)) :
    Same (trials n p f) (trials n p g) := by
  intro t
  rw [WalkThin.probe_count, WalkThin.probe_count]
  exact WalkThin.congr _ _ _ _ (fun i hi => h i hi t)

theorem shift (n i a b k : Nat) (hi : i ≤ n) :
    a-b = (a+k*(i+(n-i)))-(b+k*n) := by
  rw [Nat.add_sub_of_le hi, Nat.add_sub_add_right]

theorem shiftRev (n i a b k : Nat) (hi : i ≤ n) :
    a-b = (a+k*n)-(b+k*(i+(n-i))) := by
  rw [Nat.add_sub_of_le hi, Nat.add_sub_add_right]

#qsym_check_axioms onSupport
#qsym_check_axioms shift
#qsym_check_axioms shiftRev

-- Keep the initial index symbolic during trajectory elaboration. Otherwise
-- checking a product can unfold Nat.mul once for every unit of the offset.
attribute [irreducible] first

end QSym.WalkRange
