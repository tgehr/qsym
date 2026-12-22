import QSym.RecursionProduct
import QSym.RecursionPick
import QSym.RecursionPrefix

/-! The domain of a finite product over the numbers below n, as the recursion that
multiplies by the factor at n-1: every n where all factors are there, and else those up to
the first that is missing. -/

namespace QSym.Recursion

variable {α : Type}

private theorem product_solution {op : Option α → Option α → Option α} {one : Option α} {u : Option ℕ} (hu : u = some 1) (B : ℕ → Option α)
    (F : (ℕ → Option α) → Option (ℕ → Option α))
    (hF : ∀ g, F g = some fun n => Binding.conditionalValue (Functions.nonzeroN.apply (some n)) (op (B n) ((Functions.subN.apply (some n) u).bind g)) one) :
    ∃ h, fixedValue (some F) = some h ∧ h 0 = one ∧ ∀ n, h (n+1) = op (B (n+1)) (h n) := by
  subst hu
  let G : (ℕ → Option α) → ℕ → Option α := fun g n =>
    Binding.conditionalValue (Functions.nonzeroN.apply (some n)) (op (B n) ((Functions.subN.apply (some n) (some 1)).bind g)) one
  have zero (g : ℕ → Option α) : G g 0 = one := by simp [G, Binding.conditionalValue, Functions.nonzeroN, Function1.apply]
  have succ (g : ℕ → Option α) (n : ℕ) : G g (n+1) = op (B (n+1)) (g n) := by
    simp [G, Binding.conditionalValue, Functions.nonzeroN, Functions.subN, Function1.apply, Function2.apply]
  have hG : ∀ n g g', (∀ k, k < n → g k = g' k) → G g n = G g' n := by
    intro n g g' h
    cases n with
    | zero => rw [zero, zero]
    | succ n => rw [succ, succ, h n (Nat.lt_succ_self n)]
  obtain ⟨h, hh⟩ := below_solution G hG
  exact ⟨h, fixed_below F G hF hG h hh, by rw [hh, zero], fun n => by rw [hh, succ]⟩

theorem product_domain {op : Option α → Option α → Option α} (hop : ∀ a b, (op a b).isSome = (a.isSome && b.isSome))
    {one : Option α} (h1 : one.isSome = true) {u : Option ℕ} (hu : u = some 1) (B : ℕ → Option α)
    (F : (ℕ → Option α) → Option (ℕ → Option α))
    (hF : ∀ g, F g = some fun n => Binding.conditionalValue (Functions.nonzeroN.apply (some n)) (op (B n) ((Functions.subN.apply (some n) u).bind g)) one)
    (hd : ∀ n, Value.or (Value.not (Functions.nonzeroN.apply (some n))) (Binding.definedValue (B n)) = some true) :
    Binding.inputDomain (fixedValue (some F)) = some {_x | (some true : Option Bool) = some true} := by
  obtain ⟨h, hf, h0, hs⟩ := product_solution hu B F hF
  have there (n : ℕ) : (h n).isSome = true := by
    induction n with
    | zero => rw [h0, h1]
    | succ n ih =>
      rw [hs, hop, ih, Bool.and_true]
      simpa [Value.or, Value.not, Binding.definedValue, Functions.nonzeroN, Function1.apply] using hd (n+1)
  rw [hf]
  simp only [Binding.inputDomain, Option.some_bind, there]

/-- Properties of the numbers below k, one after another. -/
theorem all_below_zero (P : ℕ → Prop) : ∀ n, n < 0 → P n := fun _ h => absurd h (Nat.not_lt_zero _)
theorem all_below_succ {P : ℕ → Prop} {k : ℕ} (h : ∀ n, n < k → P n) (hk : P k) : ∀ n, n < k+1 → P n := fun n hn => by
  rcases Nat.lt_succ_iff_lt_or_eq.mp hn with lt | rfl
  · exact h n lt
  · exact hk

theorem product_domain_below {op : Option α → Option α → Option α} (hop : ∀ a b, (op a b).isSome = (a.isSome && b.isSome))
    {one : Option α} (h1 : one.isSome = true) {u : Option ℕ} (hu : u = some 1) (B : ℕ → Option α)
    (F : (ℕ → Option α) → Option (ℕ → Option α))
    (hF : ∀ g, F g = some fun n => Binding.conditionalValue (Functions.nonzeroN.apply (some n)) (op (B n) ((Functions.subN.apply (some n) u).bind g)) one)
    {c : Option ℕ} (k : ℕ) (hc : c = some (k+1))
    (hd : ∀ n, n < k → Binding.definedValue (B (n+1)) = some true) (hm : Binding.definedValue (B (k+1)) = some false) :
    Binding.inputDomain (fixedValue (some F)) = some {x | Functions.ltN.apply (some x) c = some true} := by
  subst hc
  obtain ⟨h, hf, h0, hs⟩ := product_solution hu B F hF
  have there (n : ℕ) : (h n).isSome = decide (n < k+1) := by
    induction n with
    | zero => rw [h0, h1]; simp
    | succ n ih =>
      rw [hs, hop, ih]
      rcases Nat.lt_trichotomy (n+1) (k+1) with lt | eq | gt
      · have : (B (n+1)).isSome = true := by simpa [Binding.definedValue] using hd n (by omega)
        rw [this]; simp [show n < k by omega, show n < k+1 by omega]
      · have : (B (n+1)).isSome = false := by rw [eq]; simpa [Binding.definedValue] using hm
        rw [this]; simp [show ¬ n < k by omega]
      · simp [show ¬ n < k by omega, show ¬ n < k+1 by omega]
  rw [hf]
  simp only [Binding.inputDomain, Option.some_bind, there]
  refine congrArg some (Set.ext fun x => ?_)
  simp [Functions.ltN, Function2.apply]

theorem mul_there [Mul α] {mul : Option α → Option α → Option α} (hm : mul = Value.mul) (a b : Option α) :
    (mul a b).isSome = (a.isSome && b.isSome) := by subst hm; cases a <;> cases b <;> rfl
theorem mul_there_swapped [Mul α] {mul : Option α → Option α → Option α} (hm : mul = Value.mul) (a b : Option α) :
    (mul b a).isSome = (a.isSome && b.isSome) := by subst hm; cases a <;> cases b <;> rfl

end QSym.Recursion
