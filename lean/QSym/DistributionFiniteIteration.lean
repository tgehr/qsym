import QSym.DistributionForwardReturn

noncomputable section
namespace QSym.Distribution.Atomic

/-- Evaluating finitely many rounds at an optional input leaves the indicated
expression in the arbitrary continuation supplied to the last round. -/
def IteratesAt (step : (ι → Option β) → ι → Option β) (input : Option ι)
    (result : (ι → Option β) → Option β) : Prop :=
  ∃ n : ℕ, ∀ k, input.bind (step^[n] k) = result k

theorem IteratesAt.first {step : (ι → Option β) → ι → Option β} {input result}
    (row : ∀ k, input.bind (step k) = result k) : IteratesAt step input result :=
  ⟨1, row⟩

theorem IteratesAt.next {step : (ι → Option β) → ι → Option β} {input before after}
    (prior : IteratesAt step input before) (row : ∀ k, before (step k) = after k) :
    IteratesAt step input after := by
  obtain ⟨n, h⟩ := prior
  exact ⟨n + 1, fun k => (h (step k)).trans (row k)⟩

theorem IteratesAt.value_eq {step : (ι → Option β) → ι → Option β} {input u v}
    (h : IteratesAt step input (fun _ => u)) (value : u = v) : IteratesAt step input (fun _ => v) :=
  value ▸ h

/-- Two successors can stabilize at different depths. Evaluating at their
combined depth supplies both stable values to the source operation. -/
theorem IteratesAt.join {step : (ι → Option β) → ι → Option β}
    {input a b : Option ι} {u v : Option β} (combine : Option β → Option β → Option β)
    (left : IteratesAt step a (fun _ => u)) (right : IteratesAt step b (fun _ => v))
    (row : ∀ k, input.bind (step k) = combine (a.bind k) (b.bind k)) :
    IteratesAt step input (fun _ => combine u v) := by
  obtain ⟨m, hu⟩ := left
  obtain ⟨n, hv⟩ := right
  refine ⟨m + n + 1, fun k => ?_⟩
  have l : a.bind (step^[m+n] k) = u := by
    rw [Function.iterate_add_apply]
    exact hu _
  have r : b.bind (step^[m+n] k) = v := by
    rw [Nat.add_comm m n, Function.iterate_add_apply]
    exact hv _
  rw [Function.iterate_succ_apply', row, l, r]

/-- Independence from the last continuation determines the actual pointwise
kernel value, including an undefined result or an undefined input. -/
theorem functionValue_iterates_at (p : Recursion.Program ι (D α) (D α))
    (step : (ι → Option (D α)) → ι → Option (D α))
    (source : ∀ k, some (step k) = some (fun x => p.eval k x)) (input : Option ι) (v : Option (D α))
    (finite : IteratesAt step input (fun _ => v)) :
    (functionValue (some (fun k => some (step k)))).bind (fun g => input.bind g) = v := by
  rw [functionValue_program p _ source]
  have agree : step = fun k x => p.eval k x := funext fun k => Option.some.inj (source k)
  obtain ⟨n, stable⟩ := finite
  rw [agree] at stable
  cases input with
  | none => exact stable (fun _ => none)
  | some x => exact programValueAt_stable p x v n stable

end QSym.Distribution.Atomic
