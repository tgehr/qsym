import QSym.DistributionUniformKernel

/-! Strict emission rows propagate a missing finite approximation to the
whole distribution at that input. -/
noncomputable section
namespace QSym.Distribution.Atomic

def EmissionFailsAt {a b : Binding.Ty} (swap : Bool) (seed : Binding.Expr (a :: Γ) (.distribution b))
    (rate : Binding.Expr (a :: Γ) (.scalar .real)) (step : Binding.Expr (a :: Γ) a) (arg : Binding.Expr Γ a) : Prop :=
  ∀ ξ (ρ : Binding.Env Γ) x, arg.eval ξ ρ = some x → ∃ n, iterateKernel (fun k y =>
    affineRow swap (seed.eval ξ (ρ.cons (some y))) (rate.eval ξ (ρ.cons (some y))) ((step.eval ξ (ρ.cons (some y))).bind k)) n x = none

theorem emission_failure_leaf {a b : Binding.Ty} (swap : Bool) (seed : Binding.Expr (a :: Γ) (.distribution b))
    (rate : Binding.Expr (a :: Γ) (.scalar .real)) (step : Binding.Expr (a :: Γ) a)
    (arg : Binding.Expr Γ a) (trial : Binding.Expr Γ (.distribution b))
    (failed : Binding.Reduction (.defined trial) (.scalar (.bool false)))
    (stage : ∀ ξ (ρ : Binding.Env Γ), trial.eval ξ ρ = (arg.eval ξ ρ).bind (fun y =>
      affineRow swap (seed.eval ξ (ρ.cons (some y))) (rate.eval ξ (ρ.cons (some y)))
        ((step.eval ξ (ρ.cons (some y))).bind fun _ => zeroValue))) : EmissionFailsAt swap seed rate step arg := by
  intro ξ ρ x hx
  have absent : (trial.eval ξ ρ).isSome = false := Option.some.inj (failed.sound ξ ρ)
  have missing : trial.eval ξ ρ = none := Option.not_isSome_iff_eq_none.mp (by simp [absent])
  exact ⟨1, by simpa only [stage, hx, Option.some_bind] using missing⟩

/-- A missing finite stage at the next argument gives a missing stage one
round later here. The next argument itself may already be missing. -/
theorem emission_failure_step {a b : Binding.Ty} {swap : Bool} {seed : Binding.Expr (a :: Γ) (.distribution b)}
    {rate : Binding.Expr (a :: Γ) (.scalar .real)} {step : Binding.Expr (a :: Γ) a} {arg landing : Binding.Expr Γ a}
    (edge : Binding.Reduction (.app (.lam step) arg) landing) (tail : EmissionFailsAt swap seed rate step landing) :
    EmissionFailsAt swap seed rate step arg := by
  intro ξ ρ x hx
  have eq := edge.sound ξ ρ
  change (arg.eval ξ ρ).bind (fun y => step.eval ξ (ρ.cons (some y))) = landing.eval ξ ρ at eq
  rw [hx, Option.some_bind] at eq
  cases h : landing.eval ξ ρ with
  | none =>
    refine ⟨1, ?_⟩
    rw [iterateKernel]
    rw [eq, h, Option.none_bind, affineRow_missing]
  | some y =>
    obtain ⟨n, hn⟩ := tail ξ ρ y h
    refine ⟨n+1, ?_⟩
    rw [iterateKernel]
    rw [eq, h, Option.some_bind, hn, affineRow_missing]

theorem reduce_emission_failure_trace {a b : Binding.Ty} (swap : Bool)
    (src : Binding.Expr (.arrow a (.distribution b) :: Γ) (.arrow a (.distribution b)))
    (seed : Binding.Expr (a :: Γ) (.distribution b)) (rate : Binding.Expr (a :: Γ) (.scalar .real))
    (step : Binding.Expr (a :: Γ) a) (arg : Binding.Expr Γ a) (trace : EmissionFailsAt swap seed rate step arg)
    (source : ∀ ξ (ρ : Binding.Env Γ) k, src.eval ξ (ρ.cons (some k)) = some (fun y =>
      affineRow swap (seed.eval ξ (ρ.cons (some y))) (rate.eval ξ (ρ.cons (some y))) ((step.eval ξ (ρ.cons (some y))).bind k))) :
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
  cases e : arg.eval ξ ρ with
  | none => rfl
  | some x => obtain ⟨n, hn⟩ := trace ξ ρ x e; exact limitValue_missing hn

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
      (b := .arrow a (.distribution b)) functionValue (.lam src)) arg) (.constant (a := .distribution b) none) :=
  reduce_emission_failure_trace swap src seed rate step arg (emission_failure_leaf swap seed rate step arg trial failed stage) source

end QSym.Distribution.Atomic
