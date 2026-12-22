import QSym.AccumulateRows
import QSym.DistributionRankedInspection

/-! The observations of a random loop: of a recursion on a counter and an
accumulator whose rows end in calls one below the counter, by a mass or a
moment, which a weighted sum of the observations of those calls is. They have
the values of any function that these rows of observations keep. -/

namespace QSym.Accumulate
open Recursion

variable {α σ R S : Type}

/-- Two recursions that agree at the states with a lesser counter agree at a
call one below the counter of a state. -/
theorem below_pair (g k : ℕ × (Fin 1 → S) → Option R) (n : ℕ) (h : ∀ y, y.1 < n → g y = k y)
    {w w' : Option S} (e : w = w') :
    (Tensor.pairValue (Functions.subN.apply (some n) (some 1)) (Tensor.consValue w Tensor.nilValue)).bind g =
      (Tensor.pairValue (Functions.subN.apply (some n) (some 1)) (Tensor.consValue w' Tensor.nilValue)).bind k := by
  subst e
  cases n with
  | zero => simp [Tensor.pairValue, Function2.apply, Functions.subN]
  | succ n =>
    rw [call_pair, call_pair]
    exact congrArg w.bind (funext fun t => h _ (Nat.lt_succ_self n))

theorem below_vector (g k : (Fin 2 → ℕ) → Option R) (n : ℕ) (h : ∀ y, y ⟨0, Nat.zero_lt_two⟩ < n → g y = k y)
    {w w' : Option ℕ} (e : w = w') :
    (Tensor.consValue (Functions.subN.apply (some n) (some 1)) (Tensor.consValue w Tensor.nilValue)).bind g =
      (Tensor.consValue (Functions.subN.apply (some n) (some 1)) (Tensor.consValue w' Tensor.nilValue)).bind k := by
  subst e
  cases n with
  | zero => simp [Tensor.consValue, Function2.apply, Functions.subN]
  | succ n =>
    rw [call_vector, call_vector]
    exact congrArg w.bind (funext fun t => h _ (Nat.lt_succ_self n))

/-- The observations `O` of a function `K` with the rows `F`, whose observations
are the rows `T` of the observations, are the function `h` that `T` keeps. -/
theorem observed (K : α → Option σ) (F : (α → Option σ) → α → Option σ) (hK : ∀ x, F K x = K x)
    (O : Option σ → Option R) (T : (α → Option R) → α → Option R)
    (mk : ℕ → S → α) (cnt : α → ℕ) (acc : α → S) (hmk : ∀ x, mk (cnt x) (acc x) = x)
    (linear : ∀ k n s, O (F k (mk n s)) = T (fun y => O (k y)) (mk n s)) (h : α → Option R)
    (h0 : ∀ g s, T g (mk 0 s) = h (mk 0 s))
    (low : ∀ g k n s, (∀ t, g (mk n t) = k (mk n t)) → T g (mk (n+1) s) = T k (mk (n+1) s))
    (hs : ∀ n s, T h (mk (n+1) s) = h (mk (n+1) s)) (x : α) : O (K x) = h x := by
  have row (n : ℕ) (s : S) : O (K (mk n s)) = T (fun z => O (K z)) (mk n s) := (congrArg O (hK _)).symm.trans (linear K n s)
  have all (n : ℕ) : ∀ s, O (K (mk n s)) = h (mk n s) := by
    induction n with
    | zero => exact fun s => (row 0 s).trans (h0 _ s)
    | succ n ih => exact fun s => (row (n+1) s).trans ((low _ h n s ih).trans (hs n s))
  rw [← hmk x]
  exact all _ _

/-- The same at an argument that may be undefined. -/
theorem observed_at (O : Option σ → Option R) (hO : O none = none) {K : Option (α → Option σ)} {Kv : α → Option σ} (hK : K = some Kv)
    {H : Option (α → Option R)} {h : α → Option R} (hH : H = some h) (all : ∀ x, O (Kv x) = h x) (x : Option α) :
    O (K.bind (fun g => x.bind g)) = H.bind (fun g => x.bind g) := by
  subst hK hH
  cases x with
  | none => exact hO
  | some x => exact all x

end QSym.Accumulate

namespace QSym.Distribution
/-- Observations of a missing distribution are missing. -/
theorem weight_missing {α : Type} (f : Option (α → Option ℝ)) : weightValue f none = none := by cases f <;> rfl
theorem bind_missing {α β : Type} (k : Option (α → Option (D β))) : bindValue none k = none := rfl
theorem mass_missing {α : Type} : massValue (none : Option (D α)) = none := rfl
end QSym.Distribution
