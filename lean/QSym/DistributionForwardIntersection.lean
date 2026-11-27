import QSym.DistributionAtomicKernel

/-! Intersecting guards on the same deterministic partial update intersects
the domains of the two silent recursive kernels. -/
noncomputable section
namespace QSym.Distribution.Atomic
open scoped Classical

private def gated (p : ι → Option Bool) (u : ι → Option ι) (x : ι) := Binding.guardValue (p x) (u x)

private theorem follow_both (p q : ι → Option Bool) (u : ι → Option ι) (n : ℕ) (x : ι) :
    (followInput (gated (fun z => Value.and (p z) (q z)) u) n x).isSome ↔
      (followInput (gated p u) n x).isSome ∧ (followInput (gated q u) n x).isSome := by
  induction n generalizing x with
  | zero => simp [followInput]
  | succ n ih =>
    simp only [followInput]
    rcases hp : p x with _ | _ | _ <;> rcases hq : q x with _ | _ | _ <;> rcases hu : u x with _ | y <;>
      simp [gated, hp, hq, hu, Value.and, Binding.guardValue] <;> exact ih y

private theorem forward_intersection (p q : ι → Option Bool) (u : ι → Option ι)
    {f l r : (ι → Option (D α)) → Option (ι → Option (D α))}
    (src : ∀ k, f k = some (fun x => (gated (fun z => Value.and (p z) (q z)) u x).bind k))
    (left : ∀ k, l k = some (fun x => (gated p u x).bind k))
    (right : ∀ k, r k = some (fun x => (gated q u x).bind k)) :
    functionValue (some f) = some (fun x => Binding.guardValue
      (Value.and (Binding.definedValue ((functionValue (some l)).bind (· x)))
        (Binding.definedValue ((functionValue (some r)).bind (· x)))) zeroValue) := by
  rw [functionValue_forward _ src, functionValue_forward _ left, functionValue_forward _ right]
  apply congrArg some
  funext x
  simp only [Option.some_bind, follow_both, forall_and]
  by_cases hl : ∀ n, (followInput (gated p u) n x).isSome <;> by_cases hr : ∀ n, (followInput (gated q u) n x).isSome <;>
    simp [hl, hr, Binding.definedValue, Binding.guardValue, Value.and, zeroValue]

/-- This rule works for any argument and outcome types. The update itself
may fail and each predicate is allowed to depend on the state. -/
theorem reduce_forward_intersection {a b : Binding.Ty}
    (src left right : Binding.Expr (.arrow a (.distribution b) :: Γ) (.arrow a (.distribution b)))
    (p q : Binding.Expr (a :: Γ) (.scalar .bool)) (u : Binding.Expr (a :: Γ) a)
    (out : Binding.Expr (a :: Γ) (.distribution b))
    (original : ∀ ξ (ρ : Binding.Env Γ) k, src.eval ξ (ρ.cons (some k)) = some (fun x =>
      (Binding.guardValue (Value.and (p.eval ξ (ρ.cons (some x))) (q.eval ξ (ρ.cons (some x)))) (u.eval ξ (ρ.cons (some x)))).bind k))
    (l : ∀ ξ (ρ : Binding.Env Γ) k, left.eval ξ (ρ.cons (some k)) = some (fun x =>
      (Binding.guardValue (p.eval ξ (ρ.cons (some x))) (u.eval ξ (ρ.cons (some x)))).bind k))
    (r : ∀ ξ (ρ : Binding.Env Γ) k, right.eval ξ (ρ.cons (some k)) = some (fun x =>
      (Binding.guardValue (q.eval ξ (ρ.cons (some x))) (u.eval ξ (ρ.cons (some x)))).bind k))
    (result : ∀ ξ (ρ : Binding.Env Γ) x, out.eval ξ (ρ.cons (some x)) = Binding.guardValue
      (Value.and (Binding.definedValue ((functionValue (some (fun k => left.eval ξ (ρ.cons (some k))))).bind (· x)))
        (Binding.definedValue ((functionValue (some (fun k => right.eval ξ (ρ.cons (some k))))).bind (· x)))) zeroValue) :
    Binding.Reduction (.unary (a := .arrow (.arrow a (.distribution b)) (.arrow a (.distribution b)))
      (b := .arrow a (.distribution b)) functionValue (.lam src)) (.lam out) := by
  apply Binding.Reduction.ofEq
  intro ξ ρ
  exact (forward_intersection (fun x => p.eval ξ (ρ.cons (some x))) (fun x => q.eval ξ (ρ.cons (some x)))
    (fun x => u.eval ξ (ρ.cons (some x))) (original ξ ρ) (l ξ ρ) (r ξ ρ)).trans
    (congrArg some (funext fun x => (result ξ ρ x).symm))

end QSym.Distribution.Atomic
