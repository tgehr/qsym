import QSym.DistributionFiniteIteration

/-! Finite evaluation with shared recursive calls. A row may query the
continuation under a binder or decide its next query from an earlier answer.
No global continuity or termination assumption on the kernel is needed. -/
noncomputable section
namespace QSym.Distribution.Atomic

variable {ι α β : Type}

/-- After sufficiently many rounds the step at this input agrees with
the displayed row, evaluated with the same continuation as the step. -/
def StableRow (step : (ι → Option β) → ι → Option β) (input : Option ι)
    (row : (ι → Option β) → Option β) : Prop :=
  ∃ n : ℕ, ∀ k, input.bind (step (step^[n] k)) = row (step^[n] k)

namespace StableRow
variable {step : (ι → Option β) → ι → Option β} {input arg : Option ι}
  {before after : (ι → Option β) → Option β} {value : Option β}

theorem first (h : ∀ k, input.bind (step k) = before k) :
    StableRow step input before := ⟨0, h⟩

theorem stable (h : StableRow step input (fun _ => value)) :
    IteratesAt step input (fun _ => value) := by
  obtain ⟨n, row⟩ := h
  exact ⟨n + 1, fun k => by rw [Function.iterate_succ_apply']; exact row k⟩

/-- Supply a known answer to a subquery. The previous row and the subquery
can each require a different number of rounds. -/
theorem supply (prior : StableRow step input before)
    (child : StableRow step arg (fun _ => value))
    (row : ∀ k, arg.bind k = value → before k = after k) :
    StableRow step input after := by
  obtain ⟨m, h⟩ := prior
  obtain ⟨n, answer⟩ := child.stable
  refine ⟨m + n, fun k => ?_⟩
  have known : arg.bind (step^[m + n] k) = value := by
    rw [Nat.add_comm m n, Function.iterate_add_apply]
    exact answer _
  refine Eq.trans ?_ (row _ known)
  rw [Function.iterate_add_apply]
  exact h _

end StableRow

/-- A finite observation independent of the initial continuation determines
the actual kernel, even if the body cannot be expressed as a strict program.
Ordinary approximants settle on the answer. In case of a missing answer the
zero-initialized approximants also have a missing stage. -/
theorem functionValue_stable (step : (ι → Option (D α)) → ι → Option (D α))
    (input : Option ι) (v : Option (D α)) (finite : IteratesAt step input (fun _ => v)) :
    (functionValue (some (fun k => some (step k)))).bind (fun g => input.bind g) = v := by
  obtain ⟨n, stable⟩ := finite
  cases input with
  | none => exact stable (fun _ => none)
  | some x =>
    let body := fun k => some (step k)
    have iter (m : ℕ) : Recursion.iterate body m = step^[m] (fun _ => none) := by
      induction m with
      | zero => rfl
      | succ m ih => rw [Recursion.iterate, ih, Function.iterate_succ_apply']; rfl
    have eventual (m : ℕ) (h : n ≤ m) : Recursion.iterate body m x = v := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [iter, Function.iterate_add_apply]
      exact stable _
    change (Recursion.settle (fun m => Recursion.iterate body m x)).orElse
      (fun _ => kernelValueAt step x) = v
    cases v with
    | some d => rw [Recursion.settle_eq_some n eventual]; rfl
    | none =>
      have absent : Recursion.settle (fun m => Recursion.iterate body m x) = none := by
        apply Recursion.settle_eq_none
        rintro ⟨d, N, h⟩
        exact Option.noConfusion ((eventual (max n N) (le_max_left _ _)).symm.trans
          (h (max n N) (le_max_right _ _)))
      rw [absent]
      have iterZero (m : ℕ) : iterateKernel step m = step^[m] (fun _ => zeroValue) := by
        induction m with
        | zero => rfl
        | succ m ih => rw [iterateKernel, ih, Function.iterate_succ_apply']
      apply limitValue_missing (n := n) (v := fun j => iterateKernel step j x)
      rw [iterZero]
      exact stable _

/-- Finite stabilization of the whole kernel. The continuation may be used
under a sampler or passed to another function. No strict program witness
is needed if the displayed iterate forgets every initial continuation. -/
theorem functionValue_iterates (step : (ι → Option (D α)) → ι → Option (D α))
    (n : ℕ) (v : ι → Option (D α)) (h : ∀ k, step^[n] k = v) :
    functionValue (some (fun k => some (step k))) = some v :=
  congrArg some (funext fun x => functionValue_stable step (some x) (v x)
    ⟨n, fun k => congrFun (h k) x⟩)

end QSym.Distribution.Atomic
