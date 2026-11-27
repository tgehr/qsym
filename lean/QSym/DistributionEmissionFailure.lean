import QSym.DistributionUniformKernel

/-! Strict emission rows propagate a missing finite approximation to the
whole distribution at that input. -/
noncomputable section
namespace QSym.Distribution.Atomic

theorem reduce_emission_first_failure {a b : Binding.Ty} (swap : Bool)
    (src : Binding.Expr (.arrow a (.distribution b) :: Γ) (.arrow a (.distribution b)))
    (seed : Binding.Expr (a :: Γ) (.distribution b)) (rate : Binding.Expr (a :: Γ) (.scalar .real))
    (step : Binding.Expr (a :: Γ) a) (arg : Binding.Expr Γ a) (trial : Binding.Expr Γ (.distribution b))
    (failed : Binding.Reduction (.defined trial) (.scalar (.bool false)))
    (source : ∀ ξ (ρ : Binding.Env Γ) k, src.eval ξ (ρ.cons (some k)) = some (fun y =>
      affineRow swap (seed.eval ξ (ρ.cons (some y))) (rate.eval ξ (ρ.cons (some y))) ((step.eval ξ (ρ.cons (some y))).bind k)))
    (stage : ∀ ξ (ρ : Binding.Env Γ), trial.eval ξ ρ = (arg.eval ξ ρ).bind (fun y =>
      affineRow swap (seed.eval ξ (ρ.cons (some y))) (rate.eval ξ (ρ.cons (some y)))
        ((step.eval ξ (ρ.cons (some y))).bind fun _ => zeroValue))) :
    Binding.Reduction (.app (.unary (a := .arrow (.arrow a (.distribution b)) (.arrow a (.distribution b)))
      (b := .arrow a (.distribution b)) functionValue (.lam src)) arg) (.constant (a := .distribution b) none) := by
  apply Binding.Reduction.ofEq
  intro ξ ρ
  let body := fun k (y : a.denote) => affineRow swap (seed.eval ξ (ρ.cons (some y)))
    (rate.eval ξ (ρ.cons (some y))) ((step.eval ξ (ρ.cons (some y))).bind k)
  have value : functionValue (some fun k => src.eval ξ (ρ.cons (some k))) = some (fun x => kernelValueAt body x) :=
    functionValue_affine_kernel swap _ _ _ (source ξ ρ)
  change (functionValue (some fun k => src.eval ξ (ρ.cons (some k)))).bind (fun k => (arg.eval ξ ρ).bind k) = none
  rw [value, Option.some_bind]
  have absent : (trial.eval ξ ρ).isSome = false := Option.some.inj (failed.sound ξ ρ)
  have missing : trial.eval ξ ρ = none := Option.not_isSome_iff_eq_none.mp (by simp [absent])
  rw [stage] at missing
  cases e : arg.eval ξ ρ with
  | none => rfl
  | some x =>
    apply limitValue_missing (n := 1)
    simpa only [e, Option.some_bind] using missing

end QSym.Distribution.Atomic
