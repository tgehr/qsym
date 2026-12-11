import QSym.Summation

/-! A finite sum reads its terms only below its bound: a guard of its terms
that holds there is dropped. -/

namespace QSym.Summation
open scoped BigOperators

theorem finite_congr_monoid {ι α : Type} [AddCommMonoid α] (s : Finset ι) (f g : ι → Option α)
    (h : ∀ i ∈ s, f i = g i) : finite s f = finite s g := by
  classical
  unfold finite
  by_cases hf : ∀ i ∈ s, (f i).isSome
  · have hg : ∀ i ∈ s, (g i).isSome := fun i hi => h i hi ▸ hf i hi
    rw [if_pos hf, if_pos hg]
    exact congrArg some (Finset.sum_congr rfl (fun i hi => by rw [h i hi]))
  · have hg : ¬ ∀ i ∈ s, (g i).isSome := fun H => hf (fun i hi => (h i hi).symm ▸ H i hi)
    rw [if_neg hf, if_neg hg]

/-- A finite sum of guarded terms whose guards hold below its bound is the sum
of the terms. -/
theorem range_guard {α : Type} [AddCommMonoid α] (p : ℕ → Option Bool) (v : ℕ → Option α) (n : Option ℕ)
    (h : (some fun k => Value.or (Value.not (Binding.definedValue n))
      (Value.or (Value.not (Functions.ltN.apply (some k) n)) (p k)) :
      Option (ℕ → Option Bool)) = some fun _ => some true) :
    rangeValue (some fun k => Binding.guardValue (p k) (v k)) n = rangeValue (some v) n := by
  cases n with
  | none => rfl
  | some N =>
    simp only [rangeValue, Option.some_bind]
    apply finite_congr_monoid
    intro i hi
    have hi' : i < N := Finset.mem_range.mp hi
    have hk := congrFun (Option.some.inj h) i
    have hlt : Functions.ltN.apply (some i) (some N) = some true := by
      simp [Functions.ltN, Function2.apply, hi']
    rw [hlt] at hk
    have hp : p i = some true := by
      simpa [Value.not, Value.or, Binding.definedValue] using hk
    rw [hp]
    rfl

/-- So is a finite sum of terms that apply an operation to a guarded term
and another, on either side. -/
theorem range_guard_right {α : Type} [AddCommMonoid α] (op : Option α → Option α → Option α)
    (c : ℕ → Option α) (p : ℕ → Option Bool) (v : ℕ → Option α) (n : Option ℕ)
    (h : (some fun k => Value.or (Value.not (Binding.definedValue n))
      (Value.or (Value.not (Functions.ltN.apply (some k) n)) (p k)) :
      Option (ℕ → Option Bool)) = some fun _ => some true) :
    rangeValue (some fun k => op (c k) (Binding.guardValue (p k) (v k))) n = rangeValue (some fun k => op (c k) (v k)) n := by
  cases n with
  | none => rfl
  | some N =>
    simp only [rangeValue, Option.some_bind]
    apply finite_congr_monoid
    intro i hi
    have hi' : i < N := Finset.mem_range.mp hi
    have hk := congrFun (Option.some.inj h) i
    have hlt : Functions.ltN.apply (some i) (some N) = some true := by
      simp [Functions.ltN, Function2.apply, hi']
    rw [hlt] at hk
    have hp : p i = some true := by
      simpa [Value.not, Value.or, Binding.definedValue] using hk
    rw [hp]
    rfl

theorem range_guard_left {α : Type} [AddCommMonoid α] (op : Option α → Option α → Option α)
    (c : ℕ → Option α) (p : ℕ → Option Bool) (v : ℕ → Option α) (n : Option ℕ)
    (h : (some fun k => Value.or (Value.not (Binding.definedValue n))
      (Value.or (Value.not (Functions.ltN.apply (some k) n)) (p k)) :
      Option (ℕ → Option Bool)) = some fun _ => some true) :
    rangeValue (some fun k => op (Binding.guardValue (p k) (v k)) (c k)) n = rangeValue (some fun k => op (v k) (c k)) n := by
  cases n with
  | none => rfl
  | some N =>
    simp only [rangeValue, Option.some_bind]
    apply finite_congr_monoid
    intro i hi
    have hi' : i < N := Finset.mem_range.mp hi
    have hk := congrFun (Option.some.inj h) i
    have hlt : Functions.ltN.apply (some i) (some N) = some true := by
      simp [Functions.ltN, Function2.apply, hi']
    rw [hlt] at hk
    have hp : p i = some true := by
      simpa [Value.not, Value.or, Binding.definedValue] using hk
    rw [hp]
    rfl

/-- The tests of several guards read as their conjunction: each holds where
the conjunction does. -/
theorem holds_and_left {a b : ℕ → Option Bool}
    (h : (some fun k => Value.and (a k) (b k) : Option (ℕ → Option Bool)) = some fun _ => some true) :
    (some fun k => a k : Option (ℕ → Option Bool)) = some fun _ => some true := by
  refine congrArg some (funext fun k => ?_)
  have hk := congrFun (Option.some.inj h) k
  cases ha : a k with
  | none => rw [ha] at hk; exact absurd hk (by simp [Value.and])
  | some x =>
    cases x with
    | false => rw [ha] at hk; exact absurd hk (by simp [Value.and])
    | true => rfl

theorem holds_and_right {a b : ℕ → Option Bool}
    (h : (some fun k => Value.and (a k) (b k) : Option (ℕ → Option Bool)) = some fun _ => some true) :
    (some fun k => b k : Option (ℕ → Option Bool)) = some fun _ => some true := by
  refine congrArg some (funext fun k => ?_)
  have hk := congrFun (Option.some.inj h) k
  cases ha : a k with
  | none => rw [ha] at hk; exact absurd hk (by simp [Value.and])
  | some x =>
    cases x with
    | false => rw [ha] at hk; exact absurd hk (by simp [Value.and])
    | true => rw [ha] at hk; exact hk

/-- So is a finite sum of terms that read a guarded value anywhere, through a
function of it at each index. -/
theorem range_guard_inside {α β : Type} [AddCommMonoid α] (F : ℕ → Option β → Option α)
    (p : ℕ → Option Bool) (v : ℕ → Option β) (n : Option ℕ)
    (h : (some fun k => Value.or (Value.not (Binding.definedValue n))
      (Value.or (Value.not (Functions.ltN.apply (some k) n)) (p k)) :
      Option (ℕ → Option Bool)) = some fun _ => some true) :
    rangeValue (some fun k => F k (Binding.guardValue (p k) (v k))) n = rangeValue (some fun k => F k (v k)) n := by
  cases n with
  | none => rfl
  | some N =>
    simp only [rangeValue, Option.some_bind]
    apply finite_congr_monoid
    intro i hi
    have hi' : i < N := Finset.mem_range.mp hi
    have hk := congrFun (Option.some.inj h) i
    have hlt : Functions.ltN.apply (some i) (some N) = some true := by
      simp [Functions.ltN, Function2.apply, hi']
    rw [hlt] at hk
    have hp : p i = some true := by
      simpa [Value.not, Value.or, Binding.definedValue] using hk
    rw [hp]
    rfl

end QSym.Summation
