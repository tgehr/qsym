import QSym.DistributionAtomicKernel

/-! Finite returns and infinite silent paths of distribution-valued programs. -/
noncomputable section
namespace QSym.Distribution.Atomic

variable {ι α : Type}

def programValueAt (p : Recursion.Program ι (D α) (D α)) (x : ι) : Option (D α) :=
  (FixedPoint.value p.functional x).orElse fun _ => kernelValueAt (fun k y => p.eval k y) x

theorem functionValue_program (p : Recursion.Program ι (D α) (D α))
    (f : (ι → Option (D α)) → Option (ι → Option (D α))) (body : ∀ k, f k = some (fun x => p.eval k x)) :
    functionValue (some f) = some (programValueAt p) := by
  simp only [functionValue, Option.some_bind, Recursion.fixed_program p f body, Option.map_some, body, programValueAt]
  rfl

private theorem iterateKernel_eq (step : (ι → Option (D α)) → ι → Option (D α)) (n : ℕ) :
    iterateKernel step n = step^[n] (fun _ => zeroValue) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterateKernel, ih, Function.iterate_succ_apply']

/-- A finite path ends with the same result for every continuation. A missing
return or input is a finite outcome too. No countability assumption on α is needed. -/
inductive ForwardTrace (p : Recursion.Program ι (D α) (D α)) : ι → Option (D α) → Prop where
  | stop {x v} (done : ∀ k, p.eval k x = v) : ForwardTrace p x v
  | step {x y v} (jump : ∀ k, p.eval k x = k y) (rest : ForwardTrace p y v) : ForwardTrace p x v

private theorem ForwardTrace.finite {p : Recursion.Program ι (D α) (D α)} {x v} (h : ForwardTrace p x v) :
    ∃ n : ℕ, ∀ k, (fun g y => p.eval g y)^[n] k x = v := by
  induction h with
  | stop done => exact ⟨1, done⟩
  | step jump _ ih =>
    obtain ⟨n, depth⟩ := ih
    exact ⟨n+1, fun k => (congrFun (Function.iterate_succ_apply' _ _ _) _).trans ((jump _).trans (depth k))⟩

theorem ForwardTrace.value {p : Recursion.Program ι (D α) (D α)} {x v} (h : ForwardTrace p x v) :
    programValueAt p x = v := by
  obtain ⟨n, depth⟩ := h.finite
  have fixed : Function.IsFixedPt (fun k y => p.eval k y) (FixedPoint.value p.functional) := funext p.unfold
  have complete := (congrFun (fixed.iterate n) x).symm.trans (depth _)
  rw [programValueAt, complete]
  cases v with
  | some d => rfl
  | none =>
    apply limitValue_missing (n := n)
    simpa only [iterateKernel_eq] using depth (fun _ => zeroValue)

/-- On a closed set of states that only forward, every finite zero approximation
is empty. Any completed flat return must agree there as well. -/
theorem programValueAt_silent (p : Recursion.Program ι (D α) (D α)) (live : Set ι)
    (next : ∀ x ∈ live, ∃ y ∈ live, ∀ k, p.eval k x = k y) {x} (start : x ∈ live) :
    programValueAt p x = zeroValue := by
  have empty (n : ℕ) : ∀ y ∈ live, iterateKernel (fun k z => p.eval k z) n y = zeroValue := by
    induction n with
    | zero => exact fun _ _ => rfl
    | succ n ih =>
      intro y hy
      obtain ⟨z, hz, jump⟩ := next y hy
      exact (jump _).trans (ih z hz)
  unfold programValueAt
  cases h : FixedPoint.value p.functional x with
  | none => exact (congrArg limitValue (funext (fun n => empty n x start))).trans limitValue_zero
  | some d =>
    obtain ⟨n, hn⟩ := complete_stabilizes p h
    exact (hn n le_rfl).symm.trans (empty n x start)

def returnChoice {β : Type} (onTrue : Bool) (c : Option Bool) (done recur : Option β) : Option β :=
  if onTrue then Binding.conditionalValue c done recur else Binding.conditionalValue c recur done

private theorem choice_none {β : Type} (b : Bool) (d k : Option β) : returnChoice b none d k = none := by
  cases b <;> rfl

private theorem choice_done {β : Type} (b : Bool) (d k : Option β) : returnChoice b (some b) d k = d := by
  cases b <;> rfl

private theorem choice_recur {β : Type} (b : Bool) (d k : Option β) : returnChoice b (some (!b)) d k = k := by
  cases b <;> rfl

/-- A branch that returns keeps its full presentation. A forwarding branch
that stays in its own domain can silently run forever. -/
theorem functionValue_forward_return (b : Bool) (test : ι → Option Bool)
    (done : ι → Option (D α)) (next : ι → Option ι)
    (closed : ∀ x, test x = some (!b) → ∃ y, next x = some y ∧ test y = some (!b))
    {f : (ι → Option (D α)) → Option (ι → Option (D α))}
    (source : ∀ k, f k = some (fun x => returnChoice b (test x) (done x) ((next x).bind k))) :
    functionValue (some f) = some (fun x => returnChoice b (test x) (done x) zeroValue) := by
  let ret : Recursion.Program ι (D α) (D α) := .constant done
  let call : Recursion.Program ι (D α) (D α) := .call (.constant next)
  let p : Recursion.Program ι (D α) (D α) :=
    if b then .branch (.constant test) ret call else .branch (.constant test) call ret
  have row (k : ι → Option (D α)) (x : ι) : p.eval k x = returnChoice b (test x) (done x) ((next x).bind k) := by
    cases b <;> cases h : test x with
    | none => simp [p, Recursion.Program.eval, h, returnChoice, Binding.conditionalValue]
    | some c => cases c <;> simp [p, ret, call, Recursion.Program.eval, h, returnChoice, Binding.conditionalValue]
  rw [functionValue_program p _ (fun k => (source k).trans (congrArg some (funext fun x => (row k x).symm)))]
  apply congrArg some
  funext x
  cases h : test x with
  | none =>
    rw [choice_none]
    exact (ForwardTrace.stop fun k => (row k x).trans (by rw [h, choice_none])).value
  | some c =>
    by_cases e : c = b
    · subst c
      rw [choice_done]
      exact (ForwardTrace.stop fun k => (row k x).trans (by rw [h, choice_done])).value
    · have other : c = !b := by cases c <;> cases b <;> simp_all
      rw [other, choice_recur]
      apply programValueAt_silent p {y | test y = some (!b)} _ (h.trans (congrArg some other))
      intro y hy
      obtain ⟨z, go, hz⟩ := closed y hy
      exact ⟨z, hz, fun k => (row k y).trans (by rw [show test y = some (!b) from hy, choice_recur, go]; rfl)⟩

private def forwardingGuard (b : Bool) (p : Binding.Expr Γ (.scalar .bool)) : Binding.Expr Γ (.scalar .bool) :=
  if b then .unary Value.not p else p

/-- If every successor forwards, the same certificate covers every state
where the current row chooses to forward, even when its test can be missing. -/
theorem return_closed_after (b : Bool) (test later : Binding.Expr (a :: Γ) (.scalar .bool))
    (after : Binding.Reduction (.lam (.unary Binding.holdsValue (forwardingGuard b later))) (.lam (.scalar (.bool true)))) :
    Binding.Reduction (.lam (.conditional (.unary Binding.holdsValue (forwardingGuard b test))
      (.unary Binding.holdsValue (forwardingGuard b later)) (.scalar (.bool true)))) (.lam (.scalar (.bool true))) := by
  apply Binding.Reduction.ofEq
  intro ξ ρ
  apply congrArg some
  funext x
  have h := congrFun (Option.some.inj (Binding.Reduction.sound after ξ ρ)) x
  change Binding.holdsValue ((forwardingGuard b later).eval ξ (ρ.cons (some x))) = some true at h
  change Binding.conditionalValue (Binding.holdsValue ((forwardingGuard b test).eval ξ (ρ.cons (some x))))
    (Binding.holdsValue ((forwardingGuard b later).eval ξ (ρ.cons (some x)))) (some true) = some true
  rw [h]
  simp only [Binding.holdsValue, Binding.conditionalValue, Option.some_bind]
  split <;> rfl

private theorem closed_check (b : Bool) (a z : Option Bool)
    (test : Binding.conditionalValue (Binding.holdsValue (if b then Value.not a else a))
      (Binding.holdsValue (if b then Value.not z else z)) (some true) = some true)
    (again : a = some (!b)) : z = some (!b) := by
  subst a
  cases b <;> cases z with
  | none => contradiction
  | some c => cases c <;> first | rfl | contradiction

theorem reduce_forward_return {a b : Binding.Ty} (onTrue : Bool)
    (src : Binding.Expr (.arrow a (.distribution b) :: Γ) (.arrow a (.distribution b)))
    (test later : Binding.Expr (a :: Γ) (.scalar .bool))
    (done : Binding.Expr (a :: Γ) (.distribution b)) (step : Binding.Expr (a :: Γ) a)
    (closed : Binding.Reduction (.lam (.conditional (.unary Binding.holdsValue (forwardingGuard onTrue test))
      (.unary Binding.holdsValue (forwardingGuard onTrue later)) (.scalar (.bool true)))) (.lam (.scalar (.bool true))))
    (shift : ∀ ξ (ρ : Binding.Env Γ) x, later.eval ξ (ρ.cons (some x)) =
      (step.eval ξ (ρ.cons (some x))).bind fun y => test.eval ξ (ρ.cons (some y)))
    (source : ∀ ξ (ρ : Binding.Env Γ) k, src.eval ξ (ρ.cons (some k)) = some (fun x =>
      returnChoice onTrue (test.eval ξ (ρ.cons (some x))) (done.eval ξ (ρ.cons (some x)))
        ((step.eval ξ (ρ.cons (some x))).bind k))) :
    Binding.Reduction (.unary (a := .arrow (.arrow a (.distribution b)) (.arrow a (.distribution b)))
      (b := .arrow a (.distribution b)) functionValue (.lam src))
      (.lam (if onTrue then .conditional test done (.constant zeroValue) else .conditional test (.constant zeroValue) done)) := by
  apply reduceFunction src _ functionValue
    (fun ξ ρ x => returnChoice onTrue (test.eval ξ (ρ.cons (some x))) (done.eval ξ (ρ.cons (some x))) zeroValue)
  · intro ξ ρ
    apply functionValue_forward_return _ _ _ _ _ (source ξ ρ)
    intro x hx
    have h := congrFun (Option.some.inj (Binding.Reduction.sound closed ξ ρ)) x
    have guardEval (p : Binding.Expr (a :: Γ) (.scalar .bool)) :
        (forwardingGuard onTrue p).eval ξ (ρ.cons (some x)) =
          if onTrue then Value.not (p.eval ξ (ρ.cons (some x))) else p.eval ξ (ρ.cons (some x)) := by cases onTrue <;> rfl
    change Binding.conditionalValue (Binding.holdsValue ((forwardingGuard onTrue test).eval ξ (ρ.cons (some x))))
      (Binding.holdsValue ((forwardingGuard onTrue later).eval ξ (ρ.cons (some x)))) (some true) = some true at h
    rw [guardEval, guardEval] at h
    have yes := closed_check onTrue _ _ h hx
    rw [shift] at yes
    cases s : step.eval ξ (ρ.cons (some x)) with
    | none => simp [s] at yes
    | some y => exact ⟨y, rfl, by simpa [s] using yes⟩
  · intro ξ ρ x
    cases onTrue <;> rfl

end QSym.Distribution.Atomic
