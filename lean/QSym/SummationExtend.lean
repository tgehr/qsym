import QSym.SummationComplement

/-! A term beside a finite sum that continues it at one end is one more term of
it, as x(0) beside the sum of x(i+1) over i<n, and x(n) beside that of x(i). -/

namespace QSym.SummationExtend
open Summation

variable {α : Type} [AddCommMonoid α] [TopologicalSpace α] [T2Space α]

theorem finite_front (f : ℕ → Option α) (n : ℕ) :
    finite (Finset.range (n+1)) f = Value.add (f 0) (finite (Finset.range n) (fun i => f (i+1))) := by
  induction n with
  | zero => rw [range_succ]; simp only [Finset.range_zero, finite_empty]; cases f 0 <;> simp [Value.add]
  | succ n ih =>
    rw [range_succ, ih, range_succ (fun i => f (i+1))]
    cases f 0 <;> cases finite (Finset.range n) (fun i => f (i+1)) <;> cases f (n+1) <;> simp [Value.add, _root_.add_assoc]

theorem bound_succ (n : ℕ) : Functions.addN.apply (some n) (some 1) = some (n+1) := by
  simp [Function2.apply, Functions.addN]

/-- The term before the first one. -/
theorem sum_front {add : Option α → Option α → Option α} (ha : add = Value.add) {t : Option α} {b b' : ℕ → Option α} (ht : b' 0 = t)
    (hs : ∀ i, (Functions.addN.apply (some i) (some 1)).bind b' = b i)
    (n : Option ℕ) : add t (rangeValue (some b) n) = rangeValue (some b') (Functions.addN.apply n (some 1)) := by
  subst ha
  cases n with
  | none => cases t <;> simp [rangeValue, Function2.apply, Value.add]
  | some n =>
    rw [bound_succ]
    show Value.add t (finite (Finset.range n) b) = finite (Finset.range (n+1)) b'
    rw [finite_front, ht]; exact congrArg _ (congrArg _ (funext fun i => by rw [← hs i, bound_succ]; rfl))

/-- The term at the bound. -/
theorem sum_end {add : Option α → Option α → Option α} (ha : add = Value.add) {t : Option α} {b : ℕ → Option α} {n : Option ℕ} (ht : n.bind b = t) :
    add t (rangeValue (some b) n) = rangeValue (some b) (Functions.addN.apply n (some 1)) := by
  subst ha
  cases n with
  | none => cases t <;> simp [rangeValue, Function2.apply, Value.add]
  | some n =>
    rw [bound_succ]
    show Value.add t (finite (Finset.range n) b) = finite (Finset.range (n+1)) b
    rw [range_succ, ← ht]; show Value.add (b n) _ = _
    cases b n <;> cases finite (Finset.range n) b <;> simp [Value.add, _root_.add_comm]

theorem flipped {add : Option α → Option α → Option α} (ha : add = Value.add) (a b : Option α) : add a b = add b a := by
  subst ha; cases a <;> cases b <;> simp [Value.add, _root_.add_comm]

end QSym.SummationExtend
