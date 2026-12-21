import QSym.DistributionFiniteIteration
import QSym.Tensor

noncomputable section
namespace QSym.Distribution.Atomic

/-- Run a deterministic update for a natural number of steps, then apply
the exit law. The source has an integer loop counter. The value recurrence
starts from the initial state and computes each successive state once.
Neither the initial state, the update nor the exit law need be total. -/
theorem functionValue_counted {α β : Type}
    (p : Recursion.Program (ℤ × α) (D β) (D β)) (q : Recursion.Program ℕ α α)
    (n : Option ℕ) (initial : Option α) (S : Option α → Option α) (R : α → Option (D β))
    (strict : S none = none)
    (hp : ∀ k i a, p.eval k (i,a) =
      Binding.conditionalValue (Functions.ltZ.apply (some i) (Functions.castNZ.apply n))
        ((Tensor.pairValue (Functions.addZ.apply (some i) (some 1)) (S (some a))).bind k) (R a))
    (hq : ∀ g m, q.eval g m =
      Binding.conditionalValue (Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply (some m))))
        initial (S ((Functions.subN.apply (some m) (some 1)).bind g))) :
    (Tensor.pairValue (some (0 : ℤ)) initial).bind (programValueAt p) =
      (n.bind (FixedPoint.value q.functional)).bind R := by
  let g := FixedPoint.value q.functional
  have start : g 0 = initial := by
    change FixedPoint.value q.functional 0 = initial
    rw [← q.unfold, hq]
    simp [Binding.conditionalValue, Value.not, Functions.nonzeroZ,
      Functions.castNZ, Function1.apply]
  have step (j : ℕ) : g (j+1) = S (g j) := by
    change FixedPoint.value q.functional (j+1) = S (g j)
    rw [← q.unfold (j+1), hq]
    simp [Binding.conditionalValue, Value.not, Functions.nonzeroZ, Functions.castNZ,
      Function1.apply, Functions.subN, Function2.apply, g, show (j : ℤ) + 1 ≠ 0 by omega]
  cases n with
  | none =>
    cases initial with
    | none => rfl
    | some a =>
      apply programValueAt_stable p (0,a) none 1
      intro k
      rw [Function.iterate_succ_apply', hp]
      simp [Functions.castNZ, Function1.apply, Function2.apply, Binding.conditionalValue]
  | some m =>
    have stable (r : ℕ) : ∀ (j : ℕ), j + r = m → ∀ k,
        (Tensor.pairValue (some (j : ℤ)) (g j)).bind ((fun f y => p.eval f y)^[r+1] k) =
          (g m).bind R := by
      induction r with
      | zero =>
        intro j hj k
        have e : j = m := by omega
        subst j
        cases state : g m with
        | none => rfl
        | some a =>
          simp only [Tensor.pairValue, Option.some_bind, Option.map_some,
            Function.iterate_succ_apply', hp]
          simp [Functions.castNZ, Function1.apply, Functions.ltZ,
            Function2.apply, Binding.conditionalValue]
      | succ r ih =>
        intro j hj k
        have lt : j < m := by omega
        have next := ih (j+1) (by omega) k
        rw [step] at next
        cases state : g j with
        | none =>
          rw [state, strict] at next
          exact next
        | some a =>
          rw [state] at next
          change (fun f y => p.eval f y)^[r+1+1] k (j,a) = _
          rw [Function.iterate_succ_apply', hp]
          simpa [Functions.ltZ, Functions.castNZ, Function1.apply,
            Functions.addZ, Function2.apply, Binding.conditionalValue, lt] using next
    have base := stable m 0 (by omega)
    rw [start] at base
    cases initial with
    | none => exact base (fun _ => none)
    | some a => exact programValueAt_stable p (0,a) ((g m).bind R) (m+1) base

/-- Apply the counted-loop equivalence to the source and target functions
reported by the two fixed-point certificates. -/
theorem functionValue_counted_apply {α β : Type}
    (p : Recursion.Program (ℤ × α) (D β) (D β)) (q : Recursion.Program ℕ α α)
    (n : Option ℕ) (initial : Option α) (S : Option α → Option α) (R : α → Option (D β))
    (start : Option ℤ) (zero : start = some 0)
    (strict : S none = none)
    (hp : ∀ k i a, p.eval k (i,a) =
      Binding.conditionalValue (Functions.ltZ.apply (some i) (Functions.castNZ.apply n))
        ((Tensor.pairValue (Functions.addZ.apply (some i) (some 1)) (S (some a))).bind k) (R a))
    (hq : ∀ g m, q.eval g m =
      Binding.conditionalValue (Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply (some m))))
        initial (S ((Functions.subN.apply (some m) (some 1)).bind g)))
    {f : Option ((ℤ × α) → Option (D β))} {g : Option (ℕ → Option α)}
    (hf : f = some (programValueAt p)) (hg : g = some (FixedPoint.value q.functional)) :
    (f.bind fun h => (Tensor.pairValue start initial).bind h) =
      (g.bind fun h => n.bind h).bind R := by
  rw [hf, hg, zero]
  exact functionValue_counted p q n initial S R strict hp hq

/-- Local certificates for total deterministic state updates. Do not
assume that an outer environment assigns every variable a value. -/
theorem stateUnary {α β : Type} (x : Option α) (f : Option α → Option β)
    (hf : ∀ a, Value.Defined (f (some a))) (hx : Value.Defined x) :
    Value.Defined (f x) := by
  obtain ⟨a, rfl⟩ := hx
  exact hf a

theorem stateBinary {α β γ : Type} (x : Option α) (y : Option β)
    (f : Option α → Option β → Option γ) (hf : ∀ a b, Value.Defined (f (some a) (some b)))
    (hx : Value.Defined x) (hy : Value.Defined y) : Value.Defined (f x y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact hf a b

end QSym.Distribution.Atomic
