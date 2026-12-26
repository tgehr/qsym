import QSym.SummationElementary

/-! A finite sum up to n+k+1 is that up to n+k and one more term. -/
noncomputable section
namespace QSym.LongerSums
open Summation

private theorem range_next {A : Type} [AddCommMonoid A] [TopologicalSpace A] [T2Space A] (f : ℕ → Option A) (n : ℕ) :
    rangeValue (some f) (some (n+1)) = (rangeValue (some f) (some n)).bind (fun a => (f n).map (fun b => a + b)) :=
  range_succ f n

theorem range_after {A : Type} [AddCommMonoid A] [TopologicalSpace A] [T2Space A] {add : Option A → Option A → Option A}
    (ha : ∀ a b, add a b = a.bind (fun a => b.map (fun b => a + b))) (f : ℕ → Option A) (n : Option ℕ) {one : Option ℕ} (h : one = some 1) :
    rangeValue (some f) (Functions.addN.apply n one) = add (rangeValue (some f) n) (n.bind f) := by
  subst h
  cases n with
  | none => simp [rangeValue, Function2.apply, ha]
  | some n =>
    have e : Functions.addN.apply (some n) (some 1) = some (n+1) := by simp [Function2.apply, Functions.addN]
    rw [e, range_next, ha]; rfl

theorem range_after_more {A : Type} [AddCommMonoid A] [TopologicalSpace A] [T2Space A] {add : Option A → Option A → Option A}
    (ha : ∀ a b, add a b = a.bind (fun a => b.map (fun b => a + b))) (f : ℕ → Option A) (n : Option ℕ) (k : ℕ) {more less : Option ℕ}
    (h : more = some (k+1)) (h' : less = some k) :
    rangeValue (some f) (Functions.addN.apply n more) = add (rangeValue (some f) (Functions.addN.apply n less)) ((Functions.addN.apply n less).bind f) := by
  subst h h'
  cases n with
  | none => simp [rangeValue, Function2.apply, ha]
  | some n =>
    have e (k : ℕ) : Functions.addN.apply (some n) (some k) = some (n+k) := by simp [Function2.apply, Functions.addN]
    rw [e, e, ← Nat.add_assoc, range_next, ha]; rfl

end QSym.LongerSums
