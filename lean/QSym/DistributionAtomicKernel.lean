import QSym.DistributionAtomicIteration

/-! Least fixed points of state-indexed atomic kernels. One call emits a seed
and continues at the next state with a nonnegative weight. Only states reachable
from the query need a certificate for the evaluated body. -/
noncomputable section
namespace QSym.Distribution.Atomic
open scoped ENNReal
open OmegaCompletePartialOrder

abbrev Kernel (ι α : Type) := ι → Model α

def kernelStep (b : Kernel ι α) (r : ι → ℝ≥0∞) (next : ι → ι) : Kernel ι α →o Kernel ι α where
  toFun k x := strictRetryStep (b x) (r x) (k (next x))
  monotone' _ _ h x := (strictRetryStep (b x) (r x)).monotone (h (next x))

theorem kernel_continuous (b : Kernel ι α) (r : ι → ℝ≥0∞) (next : ι → ι) :
    ωScottContinuous (kernelStep b r next) := by
  apply ωScottContinuous_iff_map_ωSup_of_orderHom.mpr
  intro c
  funext x
  apply Prod.ext
  · funext y
    change (b x).1 y + r x * (⨆ n : ℕ, (c n (next x)).1 y) = ⨆ n : ℕ, (b x).1 y + r x * (c n (next x)).1 y
    rw [ENNReal.mul_iSup, ENNReal.add_iSup]
  · ext y
    change y ∈ (b x).2 ∪ (⨆ n : ℕ, (c n (next x)).2) ↔ y ∈ (⨆ n : ℕ, (b x).2 ∪ (c n (next x)).2)
    simp only [Set.iSup_eq_iUnion, Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (h | ⟨n, h⟩)
      · exact ⟨0, Or.inl h⟩
      · exact ⟨n, Or.inr h⟩
    · rintro ⟨n, h | h⟩
      · exact Or.inl h
      · exact Or.inr ⟨n, h⟩

def reachWeight {R : Type*} [Monoid R] (r : ι → R) (next : ι → ι) : ℕ → ι → R
  | 0, _ => 1
  | n+1, x => r x * reachWeight r next n (next x)

theorem reachWeight_prod {R : Type*} [CommMonoid R] (r : ι → R) (next : ι → ι) (n : ℕ) (x : ι) :
    reachWeight r next n x = ∏ i ∈ Finset.range n, r (next^[i] x) := by
  induction n generalizing x with
  | zero => simp [reachWeight]
  | succ n ih =>
    rw [reachWeight, ih, Finset.prod_range_succ']
    exact mul_comm _ _

theorem reachWeight_const {R : Type*} [Monoid R] (r : R) (next : ι → ι) (n : ℕ) (x : ι) :
    reachWeight (fun _ => r) next n x = r^n := by
  induction n generalizing x with
  | zero => simp [reachWeight]
  | succ n ih => rw [reachWeight, ih, pow_succ']

private theorem iterate_kernel_weights (b : Kernel ι α) (r : ι → ℝ≥0∞) (next : ι → ι) (n : ℕ) (x : ι) (y : α) :
    (((kernelStep b r next)^[n] ⊥) x).1 y = ∑ i ∈ Finset.range n, reachWeight r next i x * (b (next^[i] x)).1 y := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Finset.sum_range_succ']
    change (b x).1 y + r x * (((kernelStep b r next)^[n] ⊥) (next x)).1 y = _
    rw [ih, Finset.mul_sum]
    simp [reachWeight, Function.iterate_succ_apply, mul_assoc, add_comm]

theorem kernel_lfp_weight (b : Kernel ι α) (r : ι → ℝ≥0∞) (next : ι → ι) (x : ι) (y : α) :
    ((kernelStep b r next).lfp x).1 y = ∑' n : ℕ, reachWeight r next n x * (b (next^[n] x)).1 y := by
  rw [fixedPoints.lfp_eq_sSup_iterate _ (kernel_continuous b r next)]
  simp only [iSup_apply, Prod.fst_iSup]
  simp_rw [iterate_kernel_weights]
  rw [ENNReal.tsum_eq_iSup_nat]

private theorem iterate_kernel_visits (b : Kernel ι α) (r : ι → ℝ≥0∞) (next : ι → ι) (n : ℕ) (x : ι) (y : α) :
    y ∈ (((kernelStep b r next)^[n] ⊥) x).2 ↔ ∃ i < n, y ∈ (b (next^[i] x)).2 := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change y ∈ (b x).2 ∪ (((kernelStep b r next)^[n] ⊥) (next x)).2 ↔ _
    rw [Set.mem_union, ih]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact ⟨0, Nat.zero_lt_succ _, h⟩
      · exact ⟨i+1, Nat.succ_lt_succ hi, by simpa [Function.iterate_succ_apply] using h⟩
    · rintro ⟨i, hi, h⟩
      cases i with
      | zero => exact Or.inl h
      | succ i => exact Or.inr ⟨i, Nat.lt_of_succ_lt_succ hi, by simpa [Function.iterate_succ_apply] using h⟩

theorem kernel_lfp_visits (b : Kernel ι α) (r : ι → ℝ≥0∞) (next : ι → ι) (x : ι) (y : α) :
    y ∈ ((kernelStep b r next).lfp x).2 ↔ ∃ n : ℕ, y ∈ (b (next^[n] x)).2 := by
  rw [fixedPoints.lfp_eq_sSup_iterate _ (kernel_continuous b r next)]
  rw [iSup_apply, Prod.snd_iSup]
  simp only [Set.iSup_eq_iUnion, Set.mem_iUnion, iterate_kernel_visits]
  exact ⟨fun ⟨_, i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i+1, i, Nat.lt_succ_self _, h⟩⟩

def iterateKernel (body : (ι → Option (D α)) → ι → Option (D α)) : ℕ → ι → Option (D α)
  | 0 => fun _ => some .zero
  | n+1 => body (iterateKernel body n)

def kernelModelAt (body : (ι → Option (D α)) → ι → Option (D α)) (x : ι) : Option (Model α) :=
  limitModel (fun n => iterateKernel body n x)

/-- Use the same reification for a state of a recursive kernel and a bare distribution. -/
def kernelValueAt (body : (ι → Option (D α)) → ι → Option (D α)) (x : ι) : Option (D α) :=
  limitValue (fun n => iterateKernel body n x)

/-- If the body only reads its own state, the local distribution fixed point gives
its exact value. A missing stage at this state invalidates both chains. Other
states may be missing at any depth. -/
theorem kernelValueAt_pointwise (body : (ι → Option (D α)) → ι → Option (D α))
    (x : ι) (step : D α → Option (D α))
    (at_x : ∀ k d, k x = some d → body k x = step d) :
    kernelValueAt body x = fixedValue (some step) := by
  let missing := ∃ n, iterateKernel body n x = none ∧ iterateBody step n = none
  by_cases h : missing
  · obtain ⟨n, hk, hs⟩ := h
    exact (limitValue_missing (v := fun j => iterateKernel body j x) hk).trans (fixed_missing hs).symm
  · have same (n : ℕ) : iterateKernel body n x = iterateBody step n := by
      induction n with
      | zero => rfl
      | succ n ih =>
        cases hd : iterateBody step n with
        | none => exact (h ⟨n, ih.trans hd, hd⟩).elim
        | some d =>
          simpa only [iterateKernel, iterateBody, hd, Option.some_bind] using
            (at_x (iterateKernel body n) d (ih.trans hd))
    exact congrArg limitValue (funext same)

/-- Preserve a completed return in its original presentation. Otherwise collect
the contributions emitted by the zero-initialized approximants at this input. -/
def functionValue {ι α : Type} (f : Option ((ι → Option (D α)) → Option (ι → Option (D α)))) :
    Option (ι → Option (D α)) :=
  f.bind fun body => (Recursion.fixedValue (some body)).map fun complete x =>
    (complete x).orElse fun _ => kernelValueAt (fun k y => (body k).bind (· y)) x

/-- A state-local body can return its result before requesting another round. -/
def localValue (f : Option (D α) → Option (D α)) : Option (D α) :=
  (f none).orElse fun _ => fixedValue (some fun d => f (some d))

/-- Once an ordinary unfolding returns a complete value, all sufficiently deep
zero-initialized unfoldings return that exact presentation, including its chart. -/
theorem complete_stabilizes (p : Recursion.Program ι (D α) (D α)) {x : ι} {d : D α}
    (h : FixedPoint.value p.functional x = some d) :
    ∃ n, ∀ m ≥ n, iterateKernel (fun k y => p.eval k y) m x = some d := by
  classical
  let z : ι → Part (D α) := fun _ => Part.some .zero
  have stages (m : ℕ) : iterateKernel (fun k y => p.eval k y) m =
      fun y => ((p.functional^[m] z) y).toOption := by
    induction m with
    | zero => funext y; simp [iterateKernel, z]
    | succ m ih =>
      funext y
      rw [iterateKernel, ih, Function.iterate_succ_apply']
      exact (p.toOption_continuous y _).symm
  obtain ⟨n, hn⟩ := (FixedPoint.value_eq_some_iff _ _ _).mp h
  refine ⟨n, fun m hnm => ?_⟩
  rw [stages]
  apply Part.toOption_eq_some_iff.mpr
  have grows : FixedPoint.approx p.functional n ≤ FixedPoint.approx p.functional m :=
    (fixedPoints.iterateChain p.functional.toOrderHom ⊥ bot_le).monotone hnm
  have below : FixedPoint.approx p.functional m ≤ p.functional^[m] z :=
    (p.functional.monotone.iterate m) bot_le
  exact ((grows.trans below) x) d hn

theorem pointwise_unit (p : Recursion.Program Unit β γ) : p.Pointwise :=
  fun k g x h => congrArg (fun f => p.eval f x) (funext (fun y => by cases x; cases y; exact h))

theorem functionValue_local (p : Recursion.Program ι (D α) (D α))
    (f : (ι → Option (D α)) → Option (ι → Option (D α)))
    (step : ι → Option (D α) → Option (D α))
    (body : ∀ k, f k = some (fun x => p.eval k x))
    (factor : ∀ k x, p.eval k x = step x (k x)) :
    functionValue (some f) = some (fun x => localValue (step x)) := by
  have hp : p.Pointwise := fun g k x h => (factor g x).trans ((congrArg (step x) h).trans (factor k x).symm)
  simp only [functionValue, Option.some_bind, Recursion.fixed_pointwise_first p f body hp, body,
    Option.map_some]
  apply congrArg some
  funext x
  change (p.eval (fun _ => none) x).orElse _ = (step x none).orElse _
  rw [factor]
  apply congrArg (fun d => (step x none).orElse fun _ => d)
  apply kernelValueAt_pointwise
  intro k d hk
  exact (factor k x).trans (congrArg (step x) hk)

theorem functionValue_local_source (p : Recursion.Program ι (D α) (D α))
    (f : (ι → Option (D α)) → Option (ι → Option (D α)))
    (step : ι → Option (D α) → Option (D α))
    (body : ∀ k, f k = some (fun x => p.eval k x)) (hp : p.Pointwise)
    (substitute : ∀ d, f (fun _ => d) = some (fun x => step x d)) :
    functionValue (some f) = some (fun x => localValue (step x)) :=
  functionValue_local p f step body fun k x =>
    (hp k (fun _ => k x) x rfl).trans
      (congrFun (Option.some.inj ((body _).symm.trans (substitute (k x)))) x)

/-- A strict recursive program never returns a complete distribution at finite
depth. Its function value therefore uses the kernel limit at every input. -/
theorem functionValue_strict (p : Recursion.Program ι (D α) (D α))
    (f : (ι → Option (D α)) → Option (ι → Option (D α)))
    (body : ∀ k, f k = some (fun x => p.eval k x))
    (missing : ∀ x, p.eval (fun _ => none) x = none) :
    functionValue (some f) = some (fun x => kernelValueAt (fun k y => p.eval k y) x) := by
  classical
  have empty (x : ι) : ((⊥ : ι → Part (D α)) x).toOption = none :=
    Part.toOption_eq_none_iff.mpr (fun h => h.elim)
  have first : p.functional ⊥ = ⊥ := by
    funext x
    have e := p.toOption_continuous x (⊥ : ι → Part (D α))
    simp only [empty, missing] at e
    exact (Part.of_toOption _).symm.trans (congrArg Part.ofOption e)
  have least : FixedPoint.least p.functional = ⊥ :=
    le_antisymm (FixedPoint.least_le p.functional first.le) bot_le
  rw [functionValue, Option.some_bind, Recursion.fixed_program p f body]
  apply congrArg some
  funext x
  have completed : FixedPoint.value p.functional x = none := by
    unfold FixedPoint.value
    simpa only [least] using empty x
  change (FixedPoint.value p.functional x).orElse _ = _
  simp only [completed, body, Option.some_bind]
  rfl

/-- The result of following exactly this many calls of a partial state transition. -/
def followInput (next : ι → Option ι) : ℕ → ι → Option ι
  | 0, x => some x
  | n+1, x => (next x).bind (followInput next n)

theorem iterateKernel_forward (next : ι → Option ι) (n : ℕ) (x : ι) :
    iterateKernel (α := α) (fun k y => (next y).bind k) n x =
      (followInput next n x).map (fun _ => (.zero : D α)) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    cases h : next x with
    | none => simp [iterateKernel, followInput, h]
    | some y => simpa only [iterateKernel, followInput, h, Option.some_bind] using ih y

theorem limitValue_zero : limitValue (fun _ => zeroValue (α := α)) = zeroValue := by
  have stages (n : ℕ) : iterateBody (fun d : D α => some d) n = zeroValue := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterateBody, ih]; rfl
  exact (congrArg limitValue (funext stages)).symm.trans (fixed_tail Tail.self (fun _ => rfl))

open scoped Classical in
/-- A loop with no emission produces zero exactly where its next-state
calculation can run to arbitrary depth. Any finite failing input is observable. -/
theorem functionValue_forward (next : ι → Option ι)
    {f : (ι → Option (D α)) → Option (ι → Option (D α))}
    (source : ∀ k, f k = some (fun x => (next x).bind k)) :
    functionValue (some f) = some (fun x =>
      if ∀ n, (followInput next n x).isSome then zeroValue else none) := by
  classical
  let p : Recursion.Program ι (D α) (D α) := .call (.constant next)
  have strict (x : ι) : p.eval (fun _ => none) x = none := by
    change (next x).bind _ = none
    cases next x <;> rfl
  rw [functionValue_strict p f source strict]
  apply congrArg some
  funext x
  change limitValue (fun n => iterateKernel (fun k y => (next y).bind k) n x) = _
  simp only [iterateKernel_forward]
  split
  · rename_i h
    have same (n : ℕ) : (followInput next n x).map (fun _ => (.zero : D α)) = zeroValue := by
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (h n)
      rw [hy]; rfl
    exact (congrArg limitValue (funext same)).trans limitValue_zero
  · rename_i h
    obtain ⟨n, hn⟩ := not_forall.mp h
    apply limitValue_missing (n := n)
    cases e : followInput next n x with
    | none => rfl
    | some y => exact (hn (by simp [e])).elim

theorem functionValue_forward_total (next : ι → Option ι) (total : ∀ x, Value.Defined (next x))
    {f : (ι → Option (D α)) → Option (ι → Option (D α))}
    (source : ∀ k, f k = some (fun x => (next x).bind k)) :
    functionValue (some f) = some (fun _ => zeroValue) := by
  rw [functionValue_forward next source]
  apply congrArg some
  funext x
  apply if_pos
  intro n
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    obtain ⟨y, hy⟩ := total x
    simpa only [followInput, hy, Option.some_bind] using ih y

/-- Prove a reduction of a function binder by giving its result at each
input. Abstracting the operator here avoids conversion through its definition
when the exported kernel proof matches the two pieces of syntax. -/
theorem reduceFunction {a b : Binding.Ty} (src : Binding.Expr (.arrow a b :: Γ) (.arrow a b))
    (out : Binding.Expr (a :: Γ) b)
    (fix : Option ((a.denote → Option b.denote) → Option (a.denote → Option b.denote)) →
        Option (a.denote → Option b.denote))
    (value : Env → Binding.Env Γ → a.denote → Option b.denote)
    (solved : ∀ ξ (ρ : Binding.Env Γ), fix (some (fun k => src.eval ξ (ρ.cons (some k)))) = some (value ξ ρ))
    (output : ∀ ξ (ρ : Binding.Env Γ) x, out.eval ξ (ρ.cons (some x)) = value ξ ρ x) :
    Binding.Reduction (.unary (a := .arrow (.arrow a b) (.arrow a b)) (b := .arrow a b) fix (.lam src)) (.lam out) :=
  .ofEq fun ξ ρ => (solved ξ ρ).trans (congrArg some (funext fun x => (output ξ ρ x).symm))

/-- A source reduction of the transition's domain to the constant true
predicate supplies totality at every state in the current environment. -/
theorem total_of_forward_check {a c : Binding.Ty} (step : Binding.Expr (a :: Γ) c)
    (check : Binding.Reduction (.lam (.unary (b := .scalar .bool) Binding.definedValue step))
      (.lam (.scalar (.bool true)))) (ξ : Env) (ρ : Binding.Env Γ) (x : a.denote) :
    Value.Defined (step.eval ξ (ρ.cons (some x))) := by
  have eq := Binding.Reduction.sound check ξ ρ
  have at_x := congrFun (Option.some.inj eq) x
  exact Option.isSome_iff_exists.mp (Option.some.inj at_x)

/-- A kernel that advances neither its undefined nor its zero approximation
has no completed returns and emits no mass at any finite stage. -/
theorem functionValue_zero_invariant {f : (ι → Option (D α)) → Option (ι → Option (D α))}
    (empty : f (fun _ => none) = some (fun _ => none))
    (zero : f (fun _ => zeroValue) = some (fun _ => zeroValue)) :
    functionValue (some f) = some (fun _ => zeroValue) := by
  have missing (n : ℕ) : Recursion.iterate f n = fun _ => none := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Recursion.iterate, ih, empty]; rfl
  have incomplete (x : ι) : Recursion.settle (fun n => Recursion.iterate f n x) = none := by
    apply Recursion.settle_eq_none
    rintro ⟨_, n, h⟩
    have hn := h n le_rfl
    rw [missing] at hn
    contradiction
  have noMass (n : ℕ) : iterateKernel (fun k x => (f k).bind (· x)) n = fun _ => zeroValue := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterateKernel, ih, zero]; rfl
  apply congrArg some
  funext x
  change (Recursion.settle (fun n => Recursion.iterate f n x)).orElse _ = _
  rw [incomplete]
  change limitValue (fun n => iterateKernel (fun k x => (f k).bind (· x)) n x) = _
  simpa only [noMass] using (limitValue_zero (α := α))

theorem reduce_zero_invariant {a b : Binding.Ty}
    (src : Binding.Expr (.arrow a (.distribution b) :: Γ) (.arrow a (.distribution b)))
    (empty : Binding.Reduction (.app (.lam src) (.lam (.constant none))) (.lam (.constant none)))
    (zero : Binding.Reduction (.app (.lam src) (.lam (.constant zeroValue))) (.lam (.constant zeroValue))) :
    Binding.Reduction (.unary (a := .arrow (.arrow a (.distribution b)) (.arrow a (.distribution b)))
      (b := .arrow a (.distribution b)) functionValue (.lam src)) (.lam (.constant zeroValue)) :=
  reduceFunction src _ functionValue (fun _ _ _ => zeroValue)
    (fun ξ ρ => functionValue_zero_invariant (empty.sound ξ ρ) (zero.sound ξ ρ)) (fun _ _ _ => rfl)

theorem functionValue_forward_fails (next : ι → Option ι)
    (fails : ∀ x, ∃ n, followInput next n x = none)
    {f : (ι → Option (D α)) → Option (ι → Option (D α))}
    (source : ∀ k, f k = some (fun x => (next x).bind k)) :
    functionValue (some f) = some (fun _ => none) := by
  rw [functionValue_forward next source]
  apply congrArg some
  funext x
  apply if_neg
  obtain ⟨n, hn⟩ := fails x
  intro all
  simpa only [hn, Option.isSome_none, Bool.false_eq_true] using all n

/-- A call that always descends when defined must eventually encounter a
missing input if there is no returning branch. -/
theorem functionValue_forward_wellFounded (next : ι → Option ι) {r : ι → ι → Prop}
    (wf : WellFounded r) (decreases : ∀ x y, next x = some y → r y x)
    {f : (ι → Option (D α)) → Option (ι → Option (D α))}
    (source : ∀ k, f k = some (fun x => (next x).bind k)) :
    functionValue (some f) = some (fun _ => none) := by
  apply functionValue_forward_fails next _ source
  intro x
  apply wf.induction x
  intro a ih
  cases e : next a with
  | none => exact ⟨1, by simp [followInput, e]⟩
  | some b =>
    obtain ⟨n, hn⟩ := ih b (decreases a b e)
    exact ⟨n+1, by simpa only [followInput, e, Option.some_bind] using hn⟩

/-- If every successful call increases a natural-valued rank and can only
start at a bounded rank, a forwarding loop eventually requests a missing input. -/
theorem functionValue_forward_bounded (next : ι → Option ι) (rank : ι → ℕ) (bound : ℕ)
    (progress : ∀ x y, next x = some y → rank x < rank y ∧ rank x ≤ bound)
    {f : (ι → Option (D α)) → Option (ι → Option (D α))}
    (source : ∀ k, f k = some (fun x => (next x).bind k)) :
    functionValue (some f) = some (fun _ => none) := by
  apply functionValue_forward_wellFounded next (measure (fun x => bound + 1 - rank x)).wf _ source
  intro x y h
  obtain ⟨advance, live⟩ := progress x y h
  change bound + 1 - rank y < bound + 1 - rank x
  omega

def shiftInput (left : Bool) (stride i : ℕ) : Option ℕ :=
  if left then Functions.addN.apply (some stride) (some i) else Functions.addN.apply (some i) (some stride)

theorem shiftInput_add (left : Bool) (stride x : ℕ) : shiftInput left stride x = some (x+stride) := by
  cases left <;> simp [shiftInput, Functions.addN, Function2.apply, Nat.add_comm]

theorem functionValue_forward_sub (stride : ℕ) (pos : 0 < stride)
    {f : (ℕ → Option (D α)) → Option (ℕ → Option (D α))}
    (source : ∀ k, f k = some (fun x => (Functions.subN.apply (some x) (some stride)).bind k)) :
    functionValue (some f) = some (fun _ => none) := by
  apply functionValue_forward_wellFounded _ Nat.lt_wfRel.wf _ source
  intro x y h
  by_cases enough : stride ≤ x
  · simp [Functions.subN, Function2.apply, enough] at h
    subst y
    exact Nat.sub_lt (pos.trans_le enough) pos
  · simp [Functions.subN, Function2.apply, enough] at h

theorem functionValue_forward_constant (a : Option ι)
    {f : (ι → Option (D α)) → Option (ι → Option (D α))}
    (source : ∀ k, f k = some (fun _ => a.bind k)) :
    functionValue (some f) = some (fun _ => a.bind (fun _ => zeroValue)) := by
  cases a with
  | none => exact functionValue_forward_fails _ (fun _ => ⟨1, rfl⟩) source
  | some y => exact functionValue_forward_total _ (fun _ => ⟨y, rfl⟩) source

section
private abbrev kernelTy (a b : Binding.Ty) := Binding.Ty.arrow a (.distribution b)

-- These bridges are compiled once. An export checks its transition and the
-- branch it returns without reducing functionValue during kernel conversion.
theorem reduce_forward_total {a b : Binding.Ty} (src : Binding.Expr (kernelTy a b :: Γ) (kernelTy a b))
    (step : Binding.Expr (a :: Γ) a)
    (check : Binding.Reduction (.lam (.unary (b := .scalar .bool) Binding.definedValue step))
      (.lam (.scalar (.bool true))))
    (source : ∀ ξ (ρ : Binding.Env Γ) k, src.eval ξ (ρ.cons (some k)) =
      some (fun x => (step.eval ξ (ρ.cons (some x))).bind k)) :
    Binding.Reduction (.unary (a := .arrow (kernelTy a b) (kernelTy a b)) (b := kernelTy a b) functionValue (.lam src))
      (.lam (.constant (a := .distribution b) zeroValue)) :=
  reduceFunction src _ functionValue (fun _ _ _ => zeroValue)
    (fun ξ ρ => functionValue_forward_total _ (total_of_forward_check step check ξ ρ) (source ξ ρ))
    (fun _ _ _ => rfl)

theorem reduce_forward_constant {a b : Binding.Ty} (src : Binding.Expr (kernelTy a b :: Γ) (kernelTy a b))
    (capture : Binding.Expr Γ a) (step : Binding.Expr (a :: Γ) a)
    (source : ∀ ξ (ρ : Binding.Env Γ) k, src.eval ξ (ρ.cons (some k)) =
      some (fun _ => (capture.eval ξ ρ).bind k))
    (same : ∀ ξ (ρ : Binding.Env Γ) x, step.eval ξ (ρ.cons (some x)) = capture.eval ξ ρ) :
    Binding.Reduction (.unary (a := .arrow (kernelTy a b) (kernelTy a b)) (b := kernelTy a b) functionValue (.lam src))
      (.lam (.seq step (.constant (a := .distribution b) zeroValue))) :=
  reduceFunction src _ functionValue (fun ξ ρ _ => (capture.eval ξ ρ).bind (fun _ => zeroValue))
    (fun ξ ρ => functionValue_forward_constant _ (source ξ ρ))
    (fun ξ ρ x => congrArg (fun v : Option a.denote => v.bind (fun _ => (zeroValue : Option (D b.denote)))) (same ξ ρ x))

theorem reduce_forward_sub {b : Binding.Ty} (src : Binding.Expr (kernelTy (.scalar .natural) b :: Γ) (kernelTy (.scalar .natural) b))
    (stride : ℕ) (pos : 0 < stride)
    (source : ∀ ξ (ρ : Binding.Env Γ) k, src.eval ξ (ρ.cons (some k)) =
      some (fun x => (Functions.subN.apply (some x) (some stride)).bind k)) :
    Binding.Reduction (.unary (a := .arrow (kernelTy (.scalar .natural) b) (kernelTy (.scalar .natural) b))
      (b := kernelTy (.scalar .natural) b) functionValue (.lam src))
      (.lam (.constant (a := .distribution b) none)) :=
  reduceFunction src _ functionValue (fun _ _ _ => none)
    (fun ξ ρ => functionValue_forward_sub stride pos (source ξ ρ)) (fun _ _ _ => rfl)
end

theorem localValue_const (d : Option (D α)) : localValue (fun _ => d) = d := by
  cases d with
  | none => exact fixed_missing (n := 1) rfl
  | some d => rfl

theorem localValue_strict (f : Option (D α) → Option (D α)) (h : f none = none) :
    localValue f = fixedValue (some fun d => f (some d)) := by rw [localValue, h]; rfl

/-- Adding a dummy argument to a bare binder preserves both an exact
completed return and the zero-based limit on a continuing branch. -/
theorem functionValue_unit (p : Recursion.Program Unit (D α) (D α))
    (f : (Unit → Option (D α)) → Option (Unit → Option (D α)))
    (body : ∀ k, f k = some (fun x => p.eval k x)) :
    (functionValue (some f)).bind (· ()) = localValue (fun d => p.eval (fun _ => d) ()) := by
  rw [functionValue_local_source p f (fun x d => p.eval (fun _ => d) x) body (pointwise_unit p) (fun _ => body _)]
  rfl

theorem functionValue_unit_strict (p : Recursion.Program Unit (D α) (D α))
    (f : (Unit → Option (D α)) → Option (Unit → Option (D α)))
    (body : ∀ k, f k = some (fun x => p.eval k x)) (strict : p.eval (fun _ => none) () = none) :
    (functionValue (some f)).bind (· ()) = fixedValue (some fun d => p.eval (fun _ => some d) ()) :=
  (functionValue_unit p f body).trans (localValue_strict _ strict)

theorem localValue_choice (f : Option (D α) → Option (D α)) :
    localValue f = Binding.conditionalValue (Binding.definedValue (f none)) (f none)
      (fixedValue (some fun d => f (some d))) := by
  cases h : f none <;> simp only [localValue, h] <;> rfl

theorem localValue_seq (p : Option γ) (f : Option (D α) → Option (D α)) :
    localValue (fun d => p.bind fun _ => f d) = p.bind (fun _ => localValue f) := by
  cases p with
  | none => exact localValue_const none
  | some _ => rfl

theorem localValue_conditional (p : Option Bool) (f g : Option (D α) → Option (D α)) :
    localValue (fun d => Binding.conditionalValue p (f d) (g d)) =
      Binding.conditionalValue p (localValue f) (localValue g) := by
  cases p with
  | none => exact localValue_const none
  | some b => cases b <;> rfl

theorem localValue_guard (p : Option Bool) (f : Option (D α) → Option (D α)) :
    localValue (fun d => Binding.guardValue p (f d)) = Binding.guardValue p (localValue f) := by
  cases p with
  | none => exact localValue_const none
  | some b => cases b with
    | false => exact localValue_const none
    | true => rfl

/-- Stage-by-stage correspondence on reachable inputs. The map need only be
monotone to track these finite approximants. -/
theorem kernel_approximates_on (body : (ι → Option (D α)) → ι → Option (D α))
    (g : Kernel ι α →o Kernel ι α) (states : Set ι)
    (lift : ∀ (k : ι → Option (D α)) (m : Kernel ι α),
      (∀ a ∈ states, ∃ d, k a = some d ∧ Presents d (m a)) →
        ∀ a ∈ states, ∃ e, body k a = some e ∧ Presents e (g m a))
    {x : ι} (hx : x ∈ states) : Approximates (fun n => iterateKernel body n x) (fun n => (g^[n] ⊥) x) := by
  have data : ∀ n a, a ∈ states → ∃ d, iterateKernel body n a = some d ∧ Presents d ((g^[n] ⊥) a) := by
    intro n
    induction n with
    | zero => exact fun _ _ => ⟨.zero, rfl, Represents.zero, visited_zero⟩
    | succ n ih => simpa only [iterateKernel, Function.iterate_succ_apply'] using lift _ _ ih
  exact ⟨fun _ _ hij => g.monotone.monotone_iterate_of_le_map bot_le hij x, fun n => data n x hx⟩

/-- The actual finite source approximants recover the least fixed point of a
continuous model step. The step only has to realize its inputs and outputs at
the states relevant to the query. -/
theorem kernelModelAt_of_step_on (body : (ι → Option (D α)) → ι → Option (D α))
    (g : Kernel ι α →o Kernel ι α) (continuous : ωScottContinuous g) (states : Set ι)
    (lift : ∀ (k : ι → Option (D α)) (m : Kernel ι α),
      (∀ a ∈ states, ∃ d, k a = some d ∧ Presents d (m a)) →
        ∀ a ∈ states, ∃ e, body k a = some e ∧ Presents e (g m a))
    {x : ι} (hx : x ∈ states) : kernelModelAt body x = some (g.lfp x) := by
  rw [kernelModelAt, limitModel_eq (kernel_approximates_on body g states lift hx),
    fixedPoints.lfp_eq_sSup_iterate _ continuous, iSup_apply]

/-- A single recursive call needs a seed and a transition only on reachable states. -/
theorem kernelModelAt_on (body : (ι → Option (D α)) → ι → Option (D α))
    (b : Kernel ι α) (r : ι → ℝ≥0∞) (next : ι → ι) (states : Set ι) (closed : Set.MapsTo next states states)
    (lift : ∀ x ∈ states, ∀ (k : ι → Option (D α)) d m, k (next x) = some d → Presents d m →
      ∃ e, body k x = some e ∧ Presents e (strictRetryStep (b x) (r x) m))
    {x : ι} (hx : x ∈ states) : kernelModelAt body x = some ((kernelStep b r next).lfp x) := by
  apply kernelModelAt_of_step_on _ _ (kernel_continuous b r next) states _ hx
  intro k m hm a ha
  obtain ⟨d, hd, hp⟩ := hm (next a) (closed ha)
  exact lift a ha k d _ hd hp

end QSym.Distribution.Atomic
