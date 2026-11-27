import QSym.DistributionMovingEmission

/-! Observe a moving emission on the domain where its partial point and
its partial state update exist at every finite step. -/
noncomputable section
namespace QSym.Distribution.Atomic
variable {ι α β γ : Type}

/-- A silent loop checks exactly the calls and point evaluations needed by
the emitting loop. Any observation law for total orbits can then be used on
each surviving orbit. Neither the state space nor the outcome type needs a
default inhabitant. -/
theorem observe_partial_orbit (obs : Option (D β) → Option γ) (missing : obs none = none)
    (seed : Option α → Option (D β)) (strict : seed none = none) (rate : Option ℝ)
    (point : ι → Option α) (next : ι → Option ι) (x : ι) (out : Option γ)
    (total : ∀ (g : ι → α) (t : ι → ι), obs ((functionValue (some (fun k => some (fun y =>
      affineRow false (seed (some (g y))) rate (k (t y)))))).bind (· x)) = out)
    {f silent : (ι → Option (D β)) → Option (ι → Option (D β))}
    (source : ∀ k, f k = some (fun y => affineRow false (seed (point y)) rate ((next y).bind k)))
    (path : ∀ k, silent k = some (fun y => ((point y).bind (fun _ => next y)).bind k)) :
    obs ((functionValue (some f)).bind (· x)) = ((functionValue (some silent)).bind (· x)).bind (fun _ => out) := by
  classical
  let gate := fun y => (point y).bind (fun _ => next y)
  have gated (k : ι → Option (D β)) :
      f k = some (fun y => affineRow false (seed (point y)) rate ((gate y).bind k)) := by
    rw [source]; apply congrArg some; funext y
    cases h : point y with
    | none => rw [strict]; rfl
    | some a => simp only [gate, h, Option.some_bind]
  rw [functionValue_affine_kernel false _ _ gate gated, functionValue_forward gate path, Option.some_bind, Option.some_bind]
  dsimp only
  let live : Set ι := {y | ∀ n, (followInput gate n y).isSome}
  by_cases hx : ∀ n, (followInput gate n x).isSome
  · rw [if_pos hx, show (zeroValue (α := β)).bind (fun _ => out) = out from rfl]
    have moves (y : ι) (hy : y ∈ live) : ∃ a z, point y = some a ∧ next y = some z ∧ z ∈ live := by
      have one := hy 1
      cases p : point y with
      | none => simp [followInput, gate, p] at one
      | some a =>
        cases s : next y with
        | none => simp [followInput, gate, p, s] at one
        | some z =>
          exact ⟨a, z, rfl, rfl, fun n => by simpa only [followInput, gate, p, s, Option.some_bind] using hy (n+1)⟩
    let g := fun y => (point y).getD (moves x hx).choose
    let t := fun y => (next y).getD x
    have result := total g t
    have kernel : functionValue (some (fun (k : ι → Option (D β)) => some (fun y =>
        affineRow false (seed (some (g y))) rate (k (t y))))) =
        some (fun y => kernelValueAt (fun k z => affineRow false (seed (some (g z))) rate (k (t z))) y) :=
      functionValue_affine_kernel false (fun y => seed (some (g y))) (fun _ => rate) (fun y => some (t y)) (fun _ => rfl)
    rw [kernel, Option.some_bind] at result
    apply Eq.trans _ result
    apply congrArg obs
    apply kernelValueAt_congr_on _ _ live _ hx
    intro k l agree y hy
    obtain ⟨a, z, p, s, hz⟩ := moves y hy
    simp only [gate, g, t, p, s, Option.some_bind, Option.getD_some, agree z hz]
  · rw [if_neg hx, Option.none_bind]
    obtain ⟨n, hn⟩ := not_forall.mp hx
    rw [kernelValueAt_affine_failure false _ _ gate n x (Option.not_isSome_iff_eq_none.mp hn), missing]

theorem guarded_orbit_path {a b : Binding.Ty} (point : Binding.Expr (a :: Γ) b) (step : Binding.Expr (a :: Γ) a)
    (ξ : QSym.Env) (ρ : Binding.Env Γ) (k : a.denote → Option γ) :
    some (fun y => (Binding.guardValue (Binding.definedValue (point.eval ξ (ρ.cons (some y)))) (step.eval ξ (ρ.cons (some y)))).bind k) =
      some (fun y => ((point.eval ξ (ρ.cons (some y))).bind (fun _ => step.eval ξ (ρ.cons (some y)))).bind k) := by
  apply congrArg some; funext y
  cases point.eval ξ (ρ.cons (some y)) <;> rfl

theorem total_orbit_path {a b : Binding.Ty} (point : Binding.Expr (a :: Γ) b) (step : Binding.Expr (a :: Γ) a)
    (check : Binding.Reduction (.lam (.defined point)) (.lam (.scalar (.bool true))))
    (ξ : QSym.Env) (ρ : Binding.Env Γ) (k : a.denote → Option γ) :
    some (fun y => (step.eval ξ (ρ.cons (some y))).bind k) =
      some (fun y => ((point.eval ξ (ρ.cons (some y))).bind (fun _ => step.eval ξ (ρ.cons (some y)))).bind k) := by
  apply congrArg some; funext y
  obtain ⟨v, present⟩ := total_of_forward_check point check ξ ρ y
  rw [present, Option.some_bind]

/-- Discharge the domain with an ordinary reduction of the silent loop.
The total-orbit law supplies the value of this particular mass observation. -/
theorem reduce_partial_mass {a b : Binding.Ty}
    (src forward : Binding.Expr (.arrow a (.distribution b) :: Γ) (.arrow a (.distribution b)))
    (point : Binding.Expr (a :: Γ) b) (step : Binding.Expr (a :: Γ) a) (rate : Binding.Expr Γ (.scalar .real))
    (arg : Binding.Expr Γ a) (gate : Binding.Expr (a :: Γ) (.distribution b)) (out : Binding.Expr Γ (.scalar .real))
    (emit : QSym.Env → Binding.Env Γ → Option b.denote → Option (D b.denote)) (strict : ∀ ξ ρ, emit ξ ρ none = none)
    (paths : Binding.Reduction (.unary (a := .arrow (.arrow a (.distribution b)) (.arrow a (.distribution b)))
      (b := .arrow a (.distribution b)) functionValue (.lam forward)) (.lam gate))
    (source : ∀ ξ (ρ : Binding.Env Γ) k, src.eval ξ (ρ.cons (some k)) = some (fun y =>
      affineRow false (emit ξ ρ (point.eval ξ (ρ.cons (some y)))) (rate.eval ξ ρ) ((step.eval ξ (ρ.cons (some y))).bind k)))
    (silent : ∀ ξ (ρ : Binding.Env Γ) k, forward.eval ξ (ρ.cons (some k)) = some (fun y =>
      ((point.eval ξ (ρ.cons (some y))).bind (fun _ => step.eval ξ (ρ.cons (some y)))).bind k))
    (total : ∀ ξ (ρ : Binding.Env Γ) (g : a.denote → b.denote) (t : a.denote → a.denote) (x : a.denote),
      massValue ((functionValue (some (fun k => some (fun y =>
        affineRow false (emit ξ ρ (some (g y))) (rate.eval ξ ρ) (k (t y)))))).bind (· x)) = out.eval ξ ρ) :
    Binding.Reduction (.unary (a := .distribution b) (b := .scalar .real) massValue
      (.app (.unary (a := .arrow (.arrow a (.distribution b)) (.arrow a (.distribution b))) (b := .arrow a (.distribution b))
        functionValue (.lam src)) arg)) (.seq (.app (.lam gate) arg) out) := by
  apply Binding.Reduction.ofEq
  intro ξ ρ
  have checked : functionValue (some fun k => forward.eval ξ (ρ.cons (some k))) =
      some (fun y => gate.eval ξ (ρ.cons (some y))) := paths.sound ξ ρ
  change massValue ((functionValue (some fun k => src.eval ξ (ρ.cons (some k)))).bind (fun k => (arg.eval ξ ρ).bind k)) =
    ((arg.eval ξ ρ).bind (fun y => gate.eval ξ (ρ.cons (some y)))).bind (fun _ => out.eval ξ ρ)
  cases h : arg.eval ξ ρ with
  | none => cases functionValue (some fun k => src.eval ξ (ρ.cons (some k))) <;> rfl
  | some x =>
    have result := observe_partial_orbit massValue rfl (emit ξ ρ) (strict ξ ρ) (rate.eval ξ ρ)
      (fun y => point.eval ξ (ρ.cons (some y))) (fun y => step.eval ξ (ρ.cons (some y))) x (out.eval ξ ρ)
      (fun g t => total ξ ρ g t x) (source ξ ρ) (silent ξ ρ)
    simpa only [checked, Option.some_bind] using result

end QSym.Distribution.Atomic
