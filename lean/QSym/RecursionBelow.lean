import QSym.RecursionHistory
import QSym.Summation

/-! That rows are the same where the recursion is cut off at states of no lesser
measure, part by part: each call is at a state of a lesser one wherever it is
read, by the tests and the ranges around it. -/
namespace QSym.Recursion.Below
open Binding

/-- A call at a state that is of a lesser measure where it is there. -/
theorem call {α β : Type} (g : α → Option β) {a : Option α} {A : Option α → Option ℕ} {m : Option ℕ}
    (h : definedValue a = some true → Functions.ltN.apply (A a) m = some true) :
    (some (fun t => guardValue (Functions.ltN.apply (A (some t)) m) (g t))).bind (fun f => a.bind f) = (some g).bind (fun f => a.bind f) := by
  cases a with
  | none => rfl
  | some t =>
    show guardValue (Functions.ltN.apply (A (some t)) m) (g t) = g t
    rw [h rfl]; rfl

theorem mask {β : Type} [Zero β] {p : Option Bool} {x y : Option β} (h : p = some true → x = y) : Value.mask p x = Value.mask p y := by
  rcases p with _ | _ | _
  · rfl
  · rfl
  · exact h rfl

theorem guard {β : Type} {p : Option Bool} {x y : Option β} (h : p = some true → x = y) : guardValue p x = guardValue p y := by
  rcases p with _ | _ | _
  · rfl
  · rfl
  · rw [h rfl]

theorem choice {β : Type} {p : Option Bool} {x y x' y' : Option β} (h : p = some true → x = x') (h' : p = some false → y = y') :
    conditionalValue p x y = conditionalValue p x' y' := by
  rcases p with _ | _ | _
  · rfl
  · exact h' rfl
  · exact h rfl

theorem conj {p x y : Option Bool} (h : p = some true → x = y) : Value.and p x = Value.and p y := by
  rcases p with _ | _ | _
  · rfl
  · rfl
  · rw [h rfl]

theorem disj {p x y : Option Bool} (h : p = some false → x = y) : Value.or p x = Value.or p y := by
  rcases p with _ | _ | _
  · rfl
  · rw [h rfl]
  · rfl

theorem range {β : Type} [AddCommMonoid β] {f f' : ℕ → Option β} {n : Option ℕ}
    (h : ∀ i, Functions.ltN.apply (some i) n = some true → f i = f' i) :
    Summation.rangeValue (some f) n = Summation.rangeValue (some f') n := by
  cases n with
  | none => rfl
  | some n =>
    have e : ∀ i ∈ Finset.range n, f i = f' i := fun i hi => h i (by simpa [Function2.apply, Functions.ltN] using hi)
    show Summation.finite _ _ = Summation.finite _ _
    by_cases a : ∀ i ∈ Finset.range n, (f i).isSome
    · rw [Summation.finite, Summation.finite, if_pos a, if_pos (fun i hi => e i hi ▸ a i hi)]
      exact congrArg some (Finset.sum_congr rfl fun i hi => by rw [e i hi])
    · rw [Summation.finite, Summation.finite, if_neg a, if_neg (fun b => a fun i hi => (e i hi).symm ▸ b i hi)]

/-- What is known where a call is read: that the tests around it hold, in the
order from the outermost on, and then what follows of them. -/
theorem known {p : Option Bool} {X : Option Bool} (h : Value.or (Value.not (Value.and (definedValue p) p)) X = some true) (hp : p = some true) : X = some true := by
  subst hp; simpa [definedValue, Value.and, Value.not, Value.or] using h

theorem refuted {p : Option Bool} {X : Option Bool} (h : Value.or (Value.not (Value.and (definedValue p) (Value.not p))) X = some true) (hp : p = some false) : X = some true := by
  subst hp; simpa [definedValue, Value.and, Value.not, Value.or] using h

theorem there {α : Type} {a : Option α} {X : Option Bool} (h : Value.or (Value.not (definedValue a)) X = some true) (ha : definedValue a = some true) : X = some true := by
  rw [ha] at h; simpa [Value.not, Value.or] using h

end QSym.Recursion.Below
