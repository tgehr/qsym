import QSym.DistributionForwardCycle

/-! A state inside a set of states that only forward into the set, as a
half-line through it on which the return test fails and which the step keeps,
never returns: the kernel is empty there. -/
noncomputable section
namespace QSym.Distribution.Atomic

private theorem silent_row (l g : Option Bool) (hl : l = some true)
    (h : Binding.conditionalValue (Binding.holdsValue l) (Binding.holdsValue g) (some true) = some true) :
    g = some true := by
  subst hl
  cases g with
  | none => simp [Binding.conditionalValue, Binding.holdsValue] at h
  | some c => cases c <;> simp_all [Binding.conditionalValue, Binding.holdsValue]

private theorem silent_guard (onTrue : Bool) (c : Option Bool)
    (h : (if onTrue then Value.not c else c) = some true) : c = some (!onTrue) := by
  cases onTrue with
  | false => simpa using h
  | true =>
    cases c with
    | none => simp [Value.not] at h
    | some d => cases d <;> simp_all [Value.not]

theorem reduce_forward_silent {a b : Binding.Ty} (onTrue : Bool)
    (src : Binding.Expr (.arrow a (.distribution b) :: Γ) (.arrow a (.distribution b)))
    (test : Binding.Expr (a :: Γ) (.scalar .bool)) (done : Binding.Expr (a :: Γ) (.distribution b))
    (step : Binding.Expr (a :: Γ) a) (arg : Binding.Expr Γ a)
    (live later : Binding.Expr (a :: Γ) (.scalar .bool))
    (shift : ∀ ξ (ρ : Binding.Env Γ) x, later.eval ξ (ρ.cons (some x)) =
      (step.eval ξ (ρ.cons (some x))).bind fun y => live.eval ξ (ρ.cons (some y)))
    (stays : Binding.Reduction (.lam (.conditional (.unary Binding.holdsValue live)
      (.unary Binding.holdsValue later) (.scalar (.bool true)))) (.lam (.scalar (.bool true))))
    (fails : Binding.Reduction (.lam (.conditional (.unary Binding.holdsValue live)
      (.unary Binding.holdsValue (if onTrue then .unary Value.not test else test)) (.scalar (.bool true))))
      (.lam (.scalar (.bool true))))
    (start : Binding.Reduction (.app (.lam live) arg) (.scalar (.bool true)))
    (source : ∀ ξ (ρ : Binding.Env Γ) k, src.eval ξ (ρ.cons (some k)) = some (fun x =>
      returnChoice onTrue (test.eval ξ (ρ.cons (some x))) (done.eval ξ (ρ.cons (some x)))
        ((step.eval ξ (ρ.cons (some x))).bind k))) :
    Binding.Reduction (.app (.unary (a := .arrow (.arrow a (.distribution b)) (.arrow a (.distribution b)))
      (b := .arrow a (.distribution b)) functionValue (.lam src)) arg) (.constant zeroValue) := by
  apply Binding.Reduction.ofEq
  intro ξ ρ
  let liveSet : Set a.denote := {x | live.eval ξ (ρ.cons (some x)) = some true}
  have inside (x : a.denote) (hx : x ∈ liveSet) :
      test.eval ξ (ρ.cons (some x)) = some (!onTrue) ∧
        ∃ y ∈ liveSet, step.eval ξ (ρ.cons (some x)) = some y := by
    have hk := congrFun (Option.some.inj (Binding.Reduction.sound stays ξ ρ)) x
    have hf := congrFun (Option.some.inj (Binding.Reduction.sound fails ξ ρ)) x
    have hg : (if onTrue then Binding.Expr.unary Value.not test else test).eval ξ (ρ.cons (some x)) =
        if onTrue then Value.not (test.eval ξ (ρ.cons (some x))) else test.eval ξ (ρ.cons (some x)) := by
      cases onTrue <;> rfl
    change Binding.conditionalValue (Binding.holdsValue (live.eval ξ (ρ.cons (some x))))
      (Binding.holdsValue (later.eval ξ (ρ.cons (some x)))) (some true) = some true at hk
    change Binding.conditionalValue (Binding.holdsValue (live.eval ξ (ρ.cons (some x))))
      (Binding.holdsValue ((if onTrue then Binding.Expr.unary Value.not test else test).eval ξ (ρ.cons (some x))))
      (some true) = some true at hf
    have guard := silent_row _ _ hx hf
    have after := silent_row _ _ hx hk
    rw [hg] at guard
    rw [shift] at after
    refine ⟨silent_guard onTrue _ guard, ?_⟩
    cases hy : step.eval ξ (ρ.cons (some x)) with
    | none => rw [hy] at after; cases after
    | some y => rw [hy] at after; exact ⟨y, after, rfl⟩
  obtain ⟨value, hk, silent⟩ := functionValue_forward_silent onTrue
    (fun x => test.eval ξ (ρ.cons (some x))) (fun x => done.eval ξ (ρ.cons (some x)))
    (fun x => step.eval ξ (ρ.cons (some x))) liveSet inside (source ξ ρ)
  have hs := Binding.Reduction.sound start ξ ρ
  change (arg.eval ξ ρ).bind (fun x => live.eval ξ (ρ.cons (some x))) = some true at hs
  change (functionValue (some fun k => src.eval ξ (ρ.cons (some k)))).bind (fun k => (arg.eval ξ ρ).bind k) = zeroValue
  rw [hk, Option.some_bind]
  cases hi : arg.eval ξ ρ with
  | none => rw [hi] at hs; cases hs
  | some x => rw [hi] at hs; exact silent x hs

end QSym.Distribution.Atomic
