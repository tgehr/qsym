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

/-- If a finite number of iterations gives the same result at this input
for every continuation, both completions agree on that result. -/
theorem programValueAt_stable (p : Recursion.Program ι (D α) (D α)) (x : ι) (v : Option (D α)) (n : ℕ)
    (depth : ∀ k, (fun g y => p.eval g y)^[n] k x = v) : programValueAt p x = v := by
  have fixed : Function.IsFixedPt (fun k y => p.eval k y) (FixedPoint.value p.functional) := funext p.unfold
  have complete := (congrFun (fixed.iterate n) x).symm.trans (depth _)
  rw [programValueAt, complete]
  cases v with
  | some d => rfl
  | none =>
    apply limitValue_missing (n := n)
    simpa only [iterateKernel_eq] using depth (fun _ => zeroValue)

theorem ForwardTrace.value {p : Recursion.Program ι (D α) (D α)} {x v} (h : ForwardTrace p x v) :
    programValueAt p x = v := by
  obtain ⟨n, depth⟩ := h.finite
  exact programValueAt_stable p x v n depth

/-- Two source reductions suffice to determine a finite branching kernel
if the resulting function is independent of the recursive continuation. -/
theorem functionValue_two_rounds (p : Recursion.Program ι (D α) (D α))
    (f : (ι → Option (D α)) → Option (ι → Option (D α))) (source : ∀ k, f k = some (fun x => p.eval k x))
    (v : ι → Option (D α)) (stable : ∀ k, (f k).bind f = some v) : functionValue (some f) = some v := by
  rw [functionValue_program p f source]
  apply congrArg some
  funext x
  apply programValueAt_stable p x (v x) 2
  intro k
  have agree : (fun y => p.eval (fun i => p.eval k i) y) = v := Option.some.inj (by
    simpa only [source, Option.some_bind] using stable k)
  exact congrFun agree x

/-- If evaluating a call once at this argument gives the same answer for
every continuation, it is already a completed return. This includes missing
arguments and missing terminal results as well as density-carrying values. -/
theorem functionValue_constant_at (p : Recursion.Program ι (D α) (D α))
    (f : (ι → Option (D α)) → Option (ι → Option (D α)))
    (source : ∀ k, f k = some (fun x => p.eval k x))
    (input : Option ι) (v : Option (D α))
    (one : ∀ k, (f k).bind (fun g => input.bind g) = v) :
    (functionValue (some f)).bind (fun g => input.bind g) = v := by
  rw [functionValue_program p f source]
  cases input with
  | none => simpa only [source, Option.some_bind, Option.none_bind] using one (fun _ => none)
  | some x =>
    exact (ForwardTrace.stop (p := p) (x := x) (v := v) (fun k => by
      simpa only [source, Option.some_bind] using one k)).value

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

private def returnProgram (b : Bool) (test : ι → Option Bool) (done : ι → Option (D α)) (next : ι → Option ι) :
    Recursion.Program ι (D α) (D α) :=
  if b then .branch (.constant test) (.constant done) (.call (.constant next))
  else .branch (.constant test) (.call (.constant next)) (.constant done)

private theorem returnProgram_eval (b : Bool) (test : ι → Option Bool) (done : ι → Option (D α)) (next : ι → Option ι)
    (k : ι → Option (D α)) (x : ι) :
    (returnProgram b test done next).eval k x = returnChoice b (test x) (done x) ((next x).bind k) := by
  cases b <;> cases h : test x with
  | none => simp [returnProgram, Recursion.Program.eval, h, returnChoice, Binding.conditionalValue]
  | some c => cases c <;> simp [returnProgram, Recursion.Program.eval, h, returnChoice, Binding.conditionalValue]

/-- At each input the row either returns independently of its continuation
(including a missing return) or calls the continuation at one definite input. -/
def PureForward (p : Recursion.Program ι (D α) (D α)) : Prop :=
  ∀ x, (∃ v, ∀ k, p.eval k x = v) ∨ ∃ y, ∀ k, p.eval k x = k y

private theorem PureForward.closed {p : Recursion.Program ι (D α) (D α)} (shape : PureForward p) :
    ∀ x ∈ {z | ¬ ∃ v, ForwardTrace p z v}, ∃ y ∈ {z | ¬ ∃ v, ForwardTrace p z v}, ∀ k, p.eval k x = k y := by
  intro x quiet
  rcases shape x with ⟨v, stop⟩ | ⟨y, go⟩
  · exact (quiet ⟨v, .stop stop⟩).elim
  · exact ⟨y, fun ⟨v, tail⟩ => quiet ⟨v, .step go tail⟩, go⟩

theorem PureForward.no_trace {p : Recursion.Program ι (D α) (D α)} (shape : PureForward p) (x : ι)
    (quiet : ¬ ∃ v, ForwardTrace p x v) : programValueAt p x = zeroValue :=
  programValueAt_silent p _ shape.closed quiet

/-- Forwarding preserves every completed return and missing input, and an
infinite chain of pure calls stays silent through its first step. -/
theorem PureForward.jump {p : Recursion.Program ι (D α) (D α)} (shape : PureForward p) {x y : ι}
    (go : ∀ k, p.eval k x = k y) : programValueAt p x = programValueAt p y := by
  classical
  by_cases hx : ∃ v, ForwardTrace p y v
  · obtain ⟨v, tail⟩ := hx
    exact (ForwardTrace.step go tail).value.trans tail.value.symm
  · rw [shape.no_trace y hx]
    apply programValueAt_silent p {z | z = x ∨ ¬ ∃ v, ForwardTrace p z v} _ (Or.inl rfl)
    intro z hz
    rcases hz with rfl | quiet
    · exact ⟨y, Or.inr hx, go⟩
    · obtain ⟨w, hw, step⟩ := shape.closed z quiet
      exact ⟨w, Or.inr hw, step⟩

theorem PureForward.unfold {p : Recursion.Program ι (D α) (D α)} (shape : PureForward p) (x : ι) :
    programValueAt p x = p.eval (programValueAt p) x := by
  rcases shape x with ⟨v, stop⟩ | ⟨y, go⟩
  · exact (ForwardTrace.stop stop).value.trans (stop _).symm
  · exact (shape.jump go).trans (go _).symm

/-- All conditional forwarding loops obey their source equation, including
those with an infinite orbit or a missing state-dependent transition. -/
theorem functionValue_forward_equation (b : Bool) (test : ι → Option Bool) (done : ι → Option (D α))
    (next : ι → Option ι) {f : (ι → Option (D α)) → Option (ι → Option (D α))}
    (source : ∀ k, f k = some (fun x => returnChoice b (test x) (done x) ((next x).bind k))) :
    ∃ value, functionValue (some f) = some value ∧ ∀ x,
      value x = returnChoice b (test x) (done x) ((next x).bind value) := by
  let p := returnProgram b test done next
  have row := returnProgram_eval b test done next
  refine ⟨programValueAt p, functionValue_program p _ (fun k => (source k).trans (congrArg some (funext fun x => (row k x).symm))), ?_⟩
  have shape : PureForward p := by
    intro x
    cases t : test x with
    | none => exact .inl ⟨none, fun k => (row k x).trans (by rw [t, choice_none])⟩
    | some c =>
      by_cases eq : c = b
      · subst c; exact .inl ⟨done x, fun k => (row k x).trans (by rw [t, choice_done])⟩
      · have opposite : c = !b := by cases b <;> cases c <;> simp_all
        cases n : next x with
        | none => exact .inl ⟨none, fun k => (row k x).trans (by rw [t, opposite, choice_recur, n]; rfl)⟩
        | some y => exact .inr ⟨y, fun k => (row k x).trans (by rw [t, opposite, choice_recur, n]; rfl)⟩
  exact fun x => (shape.unfold x).trans (row _ x)

/-- Every state in a closed set of unconditional calls has the empty distribution. -/
theorem functionValue_forward_silent (b : Bool) (test : ι → Option Bool) (done : ι → Option (D α))
    (next : ι → Option ι) (live : Set ι)
    (closed : ∀ x ∈ live, test x = some (!b) ∧ ∃ y ∈ live, next x = some y)
    {f : (ι → Option (D α)) → Option (ι → Option (D α))}
    (source : ∀ k, f k = some (fun x => returnChoice b (test x) (done x) ((next x).bind k))) :
    ∃ value, functionValue (some f) = some value ∧ ∀ x ∈ live, value x = zeroValue := by
  let p := returnProgram b test done next
  have row := returnProgram_eval b test done next
  refine ⟨programValueAt p, functionValue_program p _ (fun k => (source k).trans (congrArg some (funext fun x => (row k x).symm))), ?_⟩
  intro x hx
  apply programValueAt_silent p live _ hx
  intro z hz
  obtain ⟨guard, y, hy, step⟩ := closed z hz
  exact ⟨y, hy, fun k => (row k z).trans (by rw [guard, choice_recur, step]; rfl)⟩

/-- One checked guard evaluation chooses a return, a recursive call, or a
missing result. The argument and the transition both retain strict application. -/
theorem reduce_forward_at {a b : Binding.Ty} (onTrue : Bool) (known : Option Bool)
    (src : Binding.Expr (.arrow a (.distribution b) :: Γ) (.arrow a (.distribution b)))
    (test : Binding.Expr (a :: Γ) (.scalar .bool)) (done : Binding.Expr (a :: Γ) (.distribution b))
    (step : Binding.Expr (a :: Γ) a) (arg : Binding.Expr Γ a)
    (checked : ∀ ξ (ρ : Binding.Env Γ), (arg.eval ξ ρ).bind (fun x => test.eval ξ (ρ.cons (some x))) = known)
    (source : ∀ ξ (ρ : Binding.Env Γ) k, src.eval ξ (ρ.cons (some k)) = some (fun x =>
      returnChoice onTrue (test.eval ξ (ρ.cons (some x))) (done.eval ξ (ρ.cons (some x))) ((step.eval ξ (ρ.cons (some x))).bind k))) :
    let kernel := Binding.Expr.unary (a := .arrow (.arrow a (.distribution b)) (.arrow a (.distribution b)))
      (b := .arrow a (.distribution b)) functionValue (.lam src)
    Binding.Reduction (.app kernel arg) (match known with
      | none => .constant none
      | some c => if c == onTrue then .app (.lam done) arg else .app kernel (.app (.lam step) arg)) := by
  intro kernel
  apply Binding.Reduction.ofEq
  intro ξ ρ
  obtain ⟨value, hk, row⟩ := functionValue_forward_equation onTrue _ _ _ (source ξ ρ)
  have kv : kernel.eval ξ ρ = some value := hk
  let get {c : Binding.Ty} (e : Binding.Expr (a :: Γ) c) (x : a.denote) := e.eval ξ (ρ.cons (some x))
  let i := arg.eval ξ ρ
  have check : i.bind (get test) = known := checked ξ ρ
  have head : i.bind value = returnChoice onTrue known (i.bind (get done)) ((i.bind (get step)).bind value) := by
    rw [← check]
    cases i with
    | none => cases onTrue <;> rfl
    | some x => exact row x
  cases known with
  | none =>
    change (kernel.eval ξ ρ).bind (fun k => i.bind k) = none
    rw [kv, Option.some_bind, head, choice_none]
  | some c =>
    by_cases same : c = onTrue
    · subst c
      simp only [beq_self_eq_true, if_true]
      change (kernel.eval ξ ρ).bind (fun k => i.bind k) = i.bind (get done)
      rw [kv, Option.some_bind, head, choice_done]
    · have other : c = !onTrue := by cases c <;> cases onTrue <;> first | rfl | contradiction
      simp only [beq_iff_eq, same, if_false]
      change (kernel.eval ξ ρ).bind (fun k => i.bind k) = (kernel.eval ξ ρ).bind (fun k => (i.bind (get step)).bind k)
      rw [kv, Option.some_bind, head, other, choice_recur]
      rfl

/-- A branch that returns keeps its full presentation. A forwarding branch
that stays in its own domain can silently run forever. -/
theorem functionValue_forward_return (b : Bool) (test : ι → Option Bool)
    (done : ι → Option (D α)) (next : ι → Option ι)
    (closed : ∀ x, test x = some (!b) → ∃ y, next x = some y ∧ test y = some (!b))
    {f : (ι → Option (D α)) → Option (ι → Option (D α))}
    (source : ∀ k, f k = some (fun x => returnChoice b (test x) (done x) ((next x).bind k))) :
    functionValue (some f) = some (fun x => returnChoice b (test x) (done x) zeroValue) := by
  let p := returnProgram b test done next
  have row := returnProgram_eval b test done next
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


private theorem choice_stops {β : Type} {b : Bool} {p : Option Bool} (terminal : p ≠ some (!b))
    (d first second : Option β) : returnChoice b p d first = returnChoice b p d second := by
  cases p with
  | none => rw [choice_none, choice_none]
  | some c =>
    have e : c = b := by cases b <;> cases c <;> first | rfl | contradiction
    rw [e, choice_done, choice_done]

/-- Once a partial transition reaches its image it is the identity there. The
first jump can return immediately, fail, or repeat silently at that input. -/
theorem functionValue_forward_retract (b : Bool) (test : ι → Option Bool) (done : ι → Option (D α))
    (next : ι → Option ι) (stable : ∀ x y, next x = some y → next y = some y)
    {f : (ι → Option (D α)) → Option (ι → Option (D α))}
    (source : ∀ k, f k = some (fun x => returnChoice b (test x) (done x) ((next x).bind k))) :
    functionValue (some f) = some (fun x => returnChoice b (test x) (done x)
      ((next x).bind fun y => returnChoice b (test y) (done y) zeroValue)) := by
  let p := returnProgram b test done next
  have row := returnProgram_eval b test done next
  rw [functionValue_program p _ (fun k => (source k).trans (congrArg some (funext fun x => (row k x).symm)))]
  apply congrArg some
  funext x
  have stop (z : ι) (h : test z ≠ some (!b)) : ForwardTrace p z (returnChoice b (test z) (done z) zeroValue) :=
    .stop fun k => (row k z).trans (choice_stops h _ _ _)
  by_cases forwards : test x = some (!b)
  · rw [forwards, choice_recur]
    have jump (k) : p.eval k x = (next x).bind k := (row k x).trans (by rw [forwards, choice_recur])
    cases step : next x with
    | none => exact (ForwardTrace.stop fun k => (jump k).trans (by rw [step]; rfl)).value
    | some y =>
      have at_y (k) : p.eval k x = k y := (jump k).trans (by rw [step]; rfl)
      change programValueAt p x = returnChoice b (test y) (done y) zeroValue
      by_cases repeats : test y = some (!b)
      · rw [repeats, choice_recur]
        apply programValueAt_silent p {z | z = x ∨ z = y} _ (Or.inl rfl)
        intro z hz
        obtain rfl | rfl := hz
        · exact ⟨y, Or.inr rfl, at_y⟩
        · exact ⟨_, Or.inr rfl, fun k => (row k _).trans (by rw [repeats, choice_recur, stable _ _ step]; rfl)⟩
      · exact (ForwardTrace.step at_y (stop y repeats)).value
  · exact (stop x forwards).value.trans (choice_stops forwards _ _ _)

theorem reduce_forward_retract {a b : Binding.Ty} (onTrue : Bool)
    (src : Binding.Expr (.arrow a (.distribution b) :: Γ) (.arrow a (.distribution b)))
    (test : Binding.Expr (a :: Γ) (.scalar .bool)) (step : Binding.Expr (a :: Γ) a)
    (done later : Binding.Expr (a :: Γ) (.distribution b))
    (stable : ∀ ξ (ρ : Binding.Env Γ) x y, step.eval ξ (ρ.cons (some x)) = some y → step.eval ξ (ρ.cons (some y)) = some y)
    (shifted : ∀ ξ (ρ : Binding.Env Γ) x, later.eval ξ (ρ.cons (some x)) = (step.eval ξ (ρ.cons (some x))).bind
      (fun y => returnChoice onTrue (test.eval ξ (ρ.cons (some y))) (done.eval ξ (ρ.cons (some y))) zeroValue))
    (source : ∀ ξ (ρ : Binding.Env Γ) k, src.eval ξ (ρ.cons (some k)) = some (fun x =>
      returnChoice onTrue (test.eval ξ (ρ.cons (some x))) (done.eval ξ (ρ.cons (some x))) ((step.eval ξ (ρ.cons (some x))).bind k))) :
    Binding.Reduction (.unary (a := .arrow (.arrow a (.distribution b)) (.arrow a (.distribution b)))
      (b := .arrow a (.distribution b)) functionValue (.lam src))
      (.lam (if onTrue then .conditional test done later else .conditional test later done)) := by
  apply reduceFunction src _ functionValue (fun ξ ρ x => returnChoice onTrue (test.eval ξ (ρ.cons (some x)))
    (done.eval ξ (ρ.cons (some x))) (later.eval ξ (ρ.cons (some x))))
  · intro ξ ρ
    rw [functionValue_forward_retract onTrue _ _ _ (stable ξ ρ) (source ξ ρ)]
    apply congrArg some
    funext x
    rw [shifted]
  · intro ξ ρ x
    cases onTrue <;> rfl

/-- A common normal form for a partial update and its self-composition
certifies that every reached state stays fixed under the update. -/
theorem retract_checked (step twice : Binding.Expr (a :: Γ) a) {common : Binding.Expr Γ (.arrow a a)}
    (again : Binding.Reduction (.lam twice) common) (once : Binding.Reduction (.lam step) common)
    (compose : ∀ ξ (ρ : Binding.Env Γ) x, twice.eval ξ (ρ.cons (some x)) =
      (step.eval ξ (ρ.cons (some x))).bind (fun y => step.eval ξ (ρ.cons (some y))))
    (ξ : Env) (ρ : Binding.Env Γ) (x y) (hit : step.eval ξ (ρ.cons (some x)) = some y) :
    step.eval ξ (ρ.cons (some y)) = some y := by
  have same := (Binding.Reduction.sound again ξ ρ).trans (Binding.Reduction.sound once ξ ρ).symm
  have at_x := congrFun (Option.some.inj same) x
  change twice.eval ξ (ρ.cons (some x)) = step.eval ξ (ρ.cons (some x)) at at_x
  rw [compose, hit] at at_x
  exact at_x

/-- A unit counter reaches its first return at the cut from every input
below it. Above the cut the program either keeps returning or forwards forever. -/
theorem functionValue_forward_cut (b pastReturns : Bool) (cut : ℕ) (test : ℕ → Option Bool)
    (done : ℕ → Option (D α))
    (before : ∀ x < cut, test x = some (!b)) (hit : test cut = some b)
    (after : ∀ x > cut, test x = some (if pastReturns then b else !b))
    {f : (ℕ → Option (D α)) → Option (ℕ → Option (D α))}
    (source : ∀ k, f k = some (fun x => returnChoice b (test x) (done x) (k (x+1)))) :
    functionValue (some f) = some (fun x => if x ≤ cut then done cut else if pastReturns then done x else zeroValue) := by
  let p := returnProgram b test done (fun x => some (x+1))
  have row := returnProgram_eval b test done (fun x => some (x+1))
  have stop (x : ℕ) (h : test x = some b) : ForwardTrace p x (done x) :=
    .stop (fun k => (row k x).trans (by rw [h, choice_done]))
  have forward (x : ℕ) (h : test x = some (!b)) (k : ℕ → Option (D α)) : p.eval k x = k (x+1) :=
    (row k x).trans (by rw [h, choice_recur]; rfl)
  rw [functionValue_program p _ (fun k => (source k).trans (congrArg some (funext fun x => (row k x).symm)))]
  apply congrArg some
  funext x
  by_cases hx : x ≤ cut
  · rw [if_pos hx]
    apply ForwardTrace.value
    exact Nat.decreasingInduction (motive := fun y _ => ForwardTrace p y (done cut))
      (fun y hy rest => .step (forward y (before y hy)) rest) (stop cut hit) hx
  · rw [if_neg hx]
    have above := Nat.lt_of_not_ge hx
    cases hp : pastReturns with
    | true => exact (stop x (by simpa [hp] using after x above)).value
    | false =>
      apply programValueAt_silent p {y | cut < y} _ above
      intro y hy
      exact ⟨y+1, Nat.lt_succ_of_lt hy, forward y (by simpa [hp] using after y hy)⟩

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

private theorem holds_forwardingGuard (b : Bool) (p : Binding.Expr Γ (.scalar .bool)) (ξ : Env) (ρ : Binding.Env Γ) :
    Binding.holdsValue ((forwardingGuard b p).eval ξ ρ) = some true ↔ p.eval ξ ρ = some (!b) := by
  cases b <;> cases h : p.eval ξ ρ with
  | none => simp [forwardingGuard, Binding.Expr.eval, h, Binding.holdsValue, Value.not]
  | some c => cases c <;> simp [forwardingGuard, Binding.Expr.eval, h, Binding.holdsValue, Value.not]

theorem return_cut_before (b : Bool) (test : Binding.Expr (.scalar .natural :: Γ) (.scalar .bool)) (cut : ℕ)
    (checked : Binding.Reduction (.lam (.conditional (.binary Functions.ltN.apply (.var .here) (.scalar (.nat cut)))
      (.unary Binding.holdsValue (forwardingGuard b test)) (.scalar (.bool true)))) (.lam (.scalar (.bool true))))
    (ξ : Env) (ρ : Binding.Env Γ) (x : ℕ) (hx : x < cut) : test.eval ξ (ρ.cons (some x)) = some (!b) := by
  have h := congrFun (Option.some.inj (Binding.Reduction.sound checked ξ ρ)) x
  apply (holds_forwardingGuard b _ _ _).mp
  change Binding.conditionalValue (Functions.ltN.apply (some x) (some cut))
    (Binding.holdsValue ((forwardingGuard b test).eval ξ (ρ.cons (some x)))) (some true) = some true at h
  simpa [Functions.ltN, Function2.apply, Binding.conditionalValue, hx] using h

theorem return_cut_hit (b : Bool) (test : Binding.Expr (.scalar .natural :: Γ) (.scalar .bool)) (cut : ℕ)
    (checked : Binding.Reduction (.unary Binding.holdsValue (forwardingGuard (!b) (.app (.lam test) (.scalar (.nat cut)))))
      (.scalar (.bool true))) (ξ : Env) (ρ : Binding.Env Γ) : test.eval ξ (ρ.cons (some cut)) = some b := by
  have h := (holds_forwardingGuard (!b) _ ξ ρ).mp (Binding.Reduction.sound checked ξ ρ)
  simpa only [Binding.Expr.eval, Expr.eval, Option.some_bind, Bool.not_not] using h

theorem return_cut_after (b : Bool) (test later : Binding.Expr (.scalar .natural :: Γ) (.scalar .bool)) (cut : ℕ)
    (checked : Binding.Reduction (.lam (.unary Binding.holdsValue (forwardingGuard (!b) later))) (.lam (.scalar (.bool true))))
    (shift : ∀ ξ (ρ : Binding.Env Γ) (i : ℕ), later.eval ξ (ρ.cons (some i)) =
      (Functions.addN.apply (some (cut+1)) (some i)).bind (fun y => test.eval ξ (ρ.cons (some y))))
    (ξ : Env) (ρ : Binding.Env Γ) (x : ℕ) (hx : cut < x) : test.eval ξ (ρ.cons (some x)) = some b := by
  have h := congrFun (Option.some.inj (Binding.Reduction.sound checked ξ ρ)) (x-(cut+1))
  have value := (holds_forwardingGuard (!b) later ξ (ρ.cons (some (x-(cut+1))))).mp h
  simpa [shift, Functions.addN, Function2.apply, Nat.add_sub_of_le (Nat.succ_le_of_lt hx)] using value

theorem return_cut_after_guard (b : Bool) (test : Binding.Expr (.scalar .natural :: Γ) (.scalar .bool)) (cut : ℕ)
    (checked : Binding.Reduction (.lam (.conditional (.binary Functions.ltN.apply (.scalar (.nat cut)) (.var .here))
      (.unary Binding.holdsValue (forwardingGuard (!b) test)) (.scalar (.bool true)))) (.lam (.scalar (.bool true))))
    (ξ : Env) (ρ : Binding.Env Γ) (x : ℕ) (hx : cut < x) : test.eval ξ (ρ.cons (some x)) = some b := by
  have h := congrFun (Option.some.inj (Binding.Reduction.sound checked ξ ρ)) x
  change Binding.conditionalValue (Functions.ltN.apply (some cut) (some x))
    (Binding.holdsValue ((forwardingGuard (!b) test).eval ξ (ρ.cons (some x)))) (some true) = some true at h
  have ok := (holds_forwardingGuard (!b) test ξ (ρ.cons (some x))).mp
    (by simpa [Functions.ltN, Function2.apply, Binding.conditionalValue, hx] using h)
  simpa using ok

theorem return_succ_input (left : Bool) (x : ℕ) :
    (if left then Functions.addN.apply (some 1) (some x) else Functions.addN.apply (some x) (some 1)) = some (x+1) :=
  shiftInput_add left 1 x

theorem reduce_forward_cut {b : Binding.Ty} (onTrue pastReturns : Bool) (cut : ℕ)
    (src : Binding.Expr (.arrow (.scalar .natural) (.distribution b) :: Γ) (.arrow (.scalar .natural) (.distribution b)))
    (test : Binding.Expr (.scalar .natural :: Γ) (.scalar .bool)) (done sample : Binding.Expr (.scalar .natural :: Γ) (.distribution b))
    (step : Binding.Expr (.scalar .natural :: Γ) (.scalar .natural))
    (before : ∀ ξ (ρ : Binding.Env Γ) x, x < cut → test.eval ξ (ρ.cons (some x)) = some (!onTrue))
    (hit : ∀ ξ (ρ : Binding.Env Γ), test.eval ξ (ρ.cons (some cut)) = some onTrue)
    (after : ∀ ξ (ρ : Binding.Env Γ) x, cut < x → test.eval ξ (ρ.cons (some x)) = some (if pastReturns then onTrue else !onTrue))
    (input : ∀ ξ (ρ : Binding.Env Γ) (x : ℕ), step.eval ξ (ρ.cons (some x)) = some (x+1))
    (sampled : ∀ ξ (ρ : Binding.Env Γ) (x : ℕ), sample.eval ξ (ρ.cons (some x)) = done.eval ξ (ρ.cons (some cut)))
    (source : ∀ ξ (ρ : Binding.Env Γ) k, src.eval ξ (ρ.cons (some k)) = some (fun x =>
      returnChoice onTrue (test.eval ξ (ρ.cons (some x))) (done.eval ξ (ρ.cons (some x))) ((step.eval ξ (ρ.cons (some x))).bind k))) :
    Binding.Reduction (.unary (a := .arrow (.arrow (.scalar .natural) (.distribution b)) (.arrow (.scalar .natural) (.distribution b)))
      (b := .arrow (.scalar .natural) (.distribution b)) functionValue (.lam src))
      (.lam (.conditional (.binary Functions.leN.apply (.var .here) (.scalar (.nat cut)))
        sample (if pastReturns then done else .constant zeroValue))) := by
  apply reduceFunction src _ functionValue (fun ξ ρ x => if x ≤ cut then done.eval ξ (ρ.cons (some cut))
    else if pastReturns then done.eval ξ (ρ.cons (some x)) else zeroValue)
  · intro ξ ρ
    apply functionValue_forward_cut onTrue pastReturns cut _ _ (before ξ ρ) (hit ξ ρ) (after ξ ρ)
    intro k
    simpa only [input, Option.some_bind] using source ξ ρ k
  · intro ξ ρ x
    cases pastReturns <;> by_cases hx : x ≤ cut <;>
      simp [Binding.Expr.eval, Binding.Env.cons, Expr.eval, Functions.leN, Function2.apply, Binding.conditionalValue, hx, sampled]

end QSym.Distribution.Atomic
