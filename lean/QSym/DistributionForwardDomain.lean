import QSym.DistributionAtomicKernel

/-! A partial transition can run silently forever at every state in its
domain when each defined step stays in that domain. -/
noncomputable section
namespace QSym.Distribution.Atomic

theorem functionValue_forward_live (next : ι → Option ι)
    (closed : ∀ x y, next x = some y → Value.Defined (next y))
    {f : (ι → Option (D α)) → Option (ι → Option (D α))}
    (source : ∀ k, f k = some (fun x => (next x).bind k)) :
    functionValue (some f) = some (fun x => (next x).bind (fun _ => zeroValue)) := by
  classical
  have follows (n : ℕ) (x : ι) (hx : Value.Defined (next x)) : (followInput next n x).isSome := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      obtain ⟨y, hy⟩ := hx
      simpa only [followInput, hy, Option.some_bind] using ih y (closed x y hy)
  rw [functionValue_forward next source]
  apply congrArg some
  funext x
  cases h : next x with
  | none =>
    have bad : ¬ ∀ n, (followInput next n x).isSome := fun all => by simpa [followInput, h] using all 1
    rw [if_neg bad]; rfl
  | some y => rw [if_pos (fun n => follows n x ⟨y, h⟩)]; rfl

/-- The update on a successful guarded transition agrees with its payload. -/
theorem guard_payload {v : Option α} {p : Option Bool} {y : α} (h : Binding.guardValue p v = some y) :
    v = some y := by
  cases p with
  | none => cases h
  | some b => cases b with
    | false => cases h
    | true => exact h

theorem reduce_forward_live {a b : Binding.Ty}
    (src : Binding.Expr (.arrow a (.distribution b) :: Γ) (.arrow a (.distribution b)))
    (step raw : Binding.Expr (a :: Γ) a) (again : Binding.Expr (a :: Γ) a)
    (check : Binding.Reduction (.lam (.conditional (.defined step) (.defined again) (.scalar (.bool true))))
      (.lam (.scalar (.bool true))))
    (core : ∀ ξ (ρ : Binding.Env Γ) (x y : a.denote), step.eval ξ (ρ.cons (some x)) = some y →
      raw.eval ξ (ρ.cons (some x)) = some y)
    (compose : ∀ ξ (ρ : Binding.Env Γ) (x : a.denote), again.eval ξ (ρ.cons (some x)) =
      (raw.eval ξ (ρ.cons (some x))).bind (fun y => step.eval ξ (ρ.cons (some y))))
    (source : ∀ ξ (ρ : Binding.Env Γ) k, src.eval ξ (ρ.cons (some k)) = some (fun x =>
      (step.eval ξ (ρ.cons (some x))).bind k)) :
    Binding.Reduction (.unary (a := .arrow (.arrow a (.distribution b)) (.arrow a (.distribution b)))
      (b := .arrow a (.distribution b)) functionValue (.lam src))
      (.lam (.seq step (.constant (a := .distribution b) zeroValue))) := by
  apply reduceFunction src _ functionValue
    (fun ξ ρ x => (step.eval ξ (ρ.cons (some x))).bind (fun _ => zeroValue)) _ (fun _ _ _ => rfl)
  intro ξ ρ
  apply functionValue_forward_live _ _ (source ξ ρ)
  intro x y h
  have ok := congrFun (Option.some.inj (check.sound ξ ρ)) x
  change Binding.conditionalValue (Binding.definedValue (step.eval ξ (ρ.cons (some x))))
    (Binding.definedValue (again.eval ξ (ρ.cons (some x)))) (some true) = some true at ok
  rw [h, compose, core ξ ρ x y h, Option.some_bind] at ok
  exact Option.isSome_iff_exists.mp (Option.some.inj ok)

/-- A checked transition domain that depends only on captured parameters
is stable under any number of recursive calls. -/
theorem reduce_forward_uniform_domain {a b : Binding.Ty}
    (src : Binding.Expr (.arrow a (.distribution b) :: Γ) (.arrow a (.distribution b)))
    (step : Binding.Expr (a :: Γ) a) (test : Binding.Expr (a :: Γ) (.scalar .bool))
    (check : Binding.Reduction (.lam (.defined step)) (.lam test))
    (uniform : ∀ ξ (ρ : Binding.Env Γ) (x y : a.denote),
      test.eval ξ (ρ.cons (some x)) = test.eval ξ (ρ.cons (some y)))
    (source : ∀ ξ (ρ : Binding.Env Γ) k, src.eval ξ (ρ.cons (some k)) = some (fun x =>
      (step.eval ξ (ρ.cons (some x))).bind k)) :
    Binding.Reduction (.unary (a := .arrow (.arrow a (.distribution b)) (.arrow a (.distribution b)))
      (b := .arrow a (.distribution b)) functionValue (.lam src))
      (.lam (.seq step (.constant (a := .distribution b) zeroValue))) := by
  apply reduceFunction src _ functionValue
    (fun ξ ρ x => (step.eval ξ (ρ.cons (some x))).bind (fun _ => zeroValue)) _ (fun _ _ _ => rfl)
  intro ξ ρ
  apply functionValue_forward_live _ _ (source ξ ρ)
  intro x y h
  have point (z : a.denote) : Binding.definedValue (step.eval ξ (ρ.cons (some z))) =
      test.eval ξ (ρ.cons (some z)) := congrFun (Option.some.inj (check.sound ξ ρ)) z
  have hy := (point y).trans ((uniform ξ ρ y x).trans (point x).symm)
  rw [h] at hy
  exact Option.isSome_iff_exists.mp (Option.some.inj hy)

end QSym.Distribution.Atomic
