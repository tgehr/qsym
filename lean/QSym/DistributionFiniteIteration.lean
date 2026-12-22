import QSym.DistributionForwardReturn
import QSym.DistributionAtomicObservation
import QSym.BindingEval

noncomputable section
namespace QSym.Distribution.Atomic

/-- A defined total mass certifies the existence of the input law.
    No assumption about the support or the value of that mass is needed. -/
theorem defined_of_mass (d : Option (D α)) (h : Binding.definedValue (massValue d) = some true) :
    Binding.definedValue d = some true := by
  cases d with
  | none => cases h
  | some _ => rfl

/-- A call whose mass is defined exactly where its argument is, is defined
there too. -/
theorem defined_call_of_mass {α β : Type} (H : Option (α → Option (D β))) (a : Option α) {c : Option Bool}
    (h : Binding.definedValue (massValue (H.bind fun f => a.bind f)) = c) (hc : Binding.definedValue a = c) :
    Binding.definedValue (H.bind fun f => a.bind f) = Binding.definedValue a := by
  subst hc
  cases a with
  | none => cases H <;> rfl
  | some x => exact defined_of_mass _ h

/-- Evaluating finitely many rounds at an optional input leaves the indicated
expression in the arbitrary continuation supplied to the last round. -/
def IteratesAt (step : (ι → Option β) → ι → Option β) (input : Option ι)
    (result : (ι → Option β) → Option β) : Prop :=
  ∃ n : ℕ, ∀ k, input.bind (step^[n] k) = result k

theorem IteratesAt.first {step : (ι → Option β) → ι → Option β} {input result}
    (row : ∀ k, input.bind (step k) = result k) : IteratesAt step input result :=
  ⟨1, row⟩

theorem IteratesAt.next {step : (ι → Option β) → ι → Option β} {input before after}
    (prior : IteratesAt step input before) (row : ∀ k, before (step k) = after k) :
    IteratesAt step input after := by
  obtain ⟨n, h⟩ := prior
  exact ⟨n + 1, fun k => (h (step k)).trans (row k)⟩

theorem IteratesAt.value_eq {step : (ι → Option β) → ι → Option β} {input u v}
    (h : IteratesAt step input (fun _ => u)) (value : u = v) : IteratesAt step input (fun _ => v) :=
  value ▸ h

/-- Two successors can stabilize at different depths. Evaluating at their
combined depth supplies both stable values to the source operation. -/
theorem IteratesAt.join {step : (ι → Option β) → ι → Option β}
    {input a b : Option ι} {u v : Option β} (combine : Option β → Option β → Option β)
    (left : IteratesAt step a (fun _ => u)) (right : IteratesAt step b (fun _ => v))
    (row : ∀ k, input.bind (step k) = combine (a.bind k) (b.bind k)) :
    IteratesAt step input (fun _ => combine u v) := by
  obtain ⟨m, hu⟩ := left
  obtain ⟨n, hv⟩ := right
  refine ⟨m + n + 1, fun k => ?_⟩
  have l : a.bind (step^[m+n] k) = u := by
    rw [Function.iterate_add_apply]
    exact hu _
  have r : b.bind (step^[m+n] k) = v := by
    rw [Nat.add_comm m n, Function.iterate_add_apply]
    exact hv _
  rw [Function.iterate_succ_apply', row, l, r]

/-- Independence from the last continuation determines the actual pointwise
kernel value, including an undefined result or an undefined input. -/
theorem functionValue_iterates_at (p : Recursion.Program ι (D α) (D α))
    (step : (ι → Option (D α)) → ι → Option (D α))
    (source : ∀ k, some (step k) = some (fun x => p.eval k x)) (input : Option ι) (v : Option (D α))
    (finite : IteratesAt step input (fun _ => v)) :
    (functionValue (some (fun k => some (step k)))).bind (fun g => input.bind g) = v := by
  rw [functionValue_program p _ source]
  have agree : step = fun k x => p.eval k x := funext fun k => Option.some.inj (source k)
  obtain ⟨n, stable⟩ := finite
  rw [agree] at stable
  cases input with
  | none => exact stable (fun _ => none)
  | some x => exact programValueAt_stable p x v n stable

/-- A finite return indexed by its binding syntax. Shared subdistributions
can be matched by their expression before evaluating their presentations. -/
structure BindingIteratesAt {Γ : List Binding.Ty} {s t : Binding.Ty}
    (step : (s.denote → Option t.denote) → s.denote → Option t.denote)
    (ξ : QSym.Env) (ρ : Binding.Env Γ) (input : Binding.Expr Γ s) (value : Binding.Expr Γ t) : Prop where
  stable : IteratesAt step (input.evalDirect ξ ρ) (fun _ => value.evalDirect ξ ρ)

variable {Γ : List Binding.Ty} {s t : Binding.Ty}
  {step : (s.denote → Option t.denote) → s.denote → Option t.denote}
  {ξ : QSym.Env} {ρ : Binding.Env Γ} {input a b : Binding.Expr Γ s} {u v w : Binding.Expr Γ t}

theorem BindingIteratesAt.first
    (row : ∀ k, (input.evalDirect ξ ρ).bind (step k) = v.evalDirect ξ ρ) :
    BindingIteratesAt step ξ ρ input v := ⟨.first row⟩

theorem BindingIteratesAt.join (merge : Binding.Expr Γ t → Binding.Expr Γ t → Binding.Expr Γ t)
    (combine : Option t.denote → Option t.denote → Option t.denote)
    (eval : ∀ x y, (merge x y).evalDirect ξ ρ = combine (x.evalDirect ξ ρ) (y.evalDirect ξ ρ))
    (left : BindingIteratesAt step ξ ρ a u) (right : BindingIteratesAt step ξ ρ b v)
    (row : ∀ k, (input.evalDirect ξ ρ).bind (step k) =
      combine ((a.evalDirect ξ ρ).bind k) ((b.evalDirect ξ ρ).bind k)) :
    BindingIteratesAt step ξ ρ input (merge u v) :=
  ⟨(IteratesAt.join combine left.stable right.stable row).value_eq (eval u v).symm⟩

theorem BindingIteratesAt.reduce (h : BindingIteratesAt step ξ ρ input u) (reduction : Binding.Reduction u w) :
    BindingIteratesAt step ξ ρ input w := ⟨h.stable.value_eq (reduction.soundDirect ξ ρ)⟩


/-- A source step only queries smaller ranks. Its observed value agrees with a
second step whenever their continuations agree under the observation there. -/
structure RankedObservation (rank : ι → ℕ) (observe : Option α → Option β)
    (source : (ι → Option α) → ι → Option α) (target : (ι → Option β) → ι → Option β) : Prop where
  smaller : ∀ x u v, (∀ y, rank y < rank x → u y = v y) → source u x = source v x
  project : ∀ x u v, (∀ y, rank y < rank x → observe (u y) = v y) → observe (source u x) = target v x

/-- Rank induction also transports relations that retain a separate scalar
coefficient, for example all partial observations of a common terminal. -/
structure RankedRelation (rank : ι → ℕ) (rel : Option α → Option β → Prop)
    (source : (ι → Option α) → ι → Option α) (target : (ι → Option β) → ι → Option β) : Prop where
  smaller : ∀ x u v, (∀ y, rank y < rank x → u y = v y) → source u x = source v x
  project : ∀ x u v, (∀ y, rank y < rank x → rel (u y) (v y)) → rel (source u x) (target v x)

/-- A checked program queries its continuation only at smaller ranks. -/
def ReadsBelow (rank : ι → ℕ) (p : Recursion.Program ι β γ) : Prop :=
  ∀ x u v, (∀ y, rank y < rank x → u y = v y) → p.eval u x = p.eval v x

namespace ReadsBelow
theorem constant {rank : ι → ℕ} {f : ι → Option γ} : ReadsBelow rank (.constant f : Recursion.Program ι β γ) :=
  fun _ _ _ _ => rfl

theorem sub (s : ℕ) (positive : 0 < s) :
    ReadsBelow id (.call (.constant (fun n => Functions.subN.apply (some n) (some s))) : Recursion.Program ℕ β β) := by
  intro n u v ih
  by_cases fits : s ≤ n
  · simpa [Recursion.Program.eval, Functions.subN, Function2.apply, fits] using ih (n-s) (by change n-s < n; omega)
  · simp [Recursion.Program.eval, Functions.subN, Function2.apply, fits]

theorem binary {a : Recursion.Program ι β γ} {b : Recursion.Program ι β δ} {rank : ι → ℕ} {f hl hr}
    (x : ReadsBelow rank a) (y : ReadsBelow rank b) : ReadsBelow rank (.binary f hl hr a b : Recursion.Program ι β ε) :=
  fun n u v h => congrArg₂ f (x n u v h) (y n u v h)

theorem branch {t : Recursion.Program ι β Bool} {a b : Recursion.Program ι β γ} {rank : ι → ℕ}
    (test : ReadsBelow rank t) (yes : ReadsBelow rank a) (no : ReadsBelow rank b) : ReadsBelow rank (.branch t a b) := by
  intro n u v h
  simp only [Recursion.Program.eval, test n u v h, yes n u v h, no n u v h]
end ReadsBelow

/-- At finite rank all initial continuations agree after sufficiently many
rounds. The zero-initialized distribution kernel and the ordinary partial
function fixed point therefore agree at every input. -/
theorem programValueAt_ranked (p : Recursion.Program ι (D α) (D α)) (rank : ι → ℕ)
    (smaller : ReadsBelow rank p) (x : ι) : programValueAt p x = FixedPoint.value p.functional x := by
  let value := FixedPoint.value p.functional
  have stable (n : ℕ) : ∀ y, rank y < n → ∀ k, (fun g z => p.eval g z)^[n] k y = value y := by
    induction n with
    | zero => intro y hy; omega
    | succ n ih =>
      intro y hy k
      rw [Function.iterate_succ_apply']
      exact (smaller y _ value (fun z hz => ih z (by omega) k)).trans (p.unfold y)
  exact programValueAt_stable p x (value x) (rank x + 1) (stable _ x (by omega))

theorem ranked_fixed_kernel (p : Recursion.Program ι (D α) (D α))
    (f : (ι → Option (D α)) → Option (ι → Option (D α))) (body : ∀ k, f k = some (fun x => p.eval k x))
    (rank : ι → ℕ) (smaller : ReadsBelow rank p) : Recursion.fixedValue (some f) = functionValue (some f) := by
  rw [Recursion.fixed_program p f body, functionValue_program p f body]
  exact congrArg some (funext fun x => (programValueAt_ranked p rank smaller x).symm)

theorem programValueAt_ranked_relation (p : Recursion.Program ι (D α) (D α)) (q : Recursion.Program ι β β)
    (rank : ι → ℕ) (rel : Option (D α) → Option β → Prop)
    (row : RankedRelation rank rel (fun k x => p.eval k x) (fun k x => q.eval k x)) (x : ι) :
    rel (programValueAt p x) (FixedPoint.value q.functional x) := by
  let value := FixedPoint.value p.functional
  have project (n : ℕ) : ∀ y, rank y = n → rel (value y) (FixedPoint.value q.functional y) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro y hy
      change rel (FixedPoint.value p.functional y) (FixedPoint.value q.functional y)
      rw [← p.unfold y, ← q.unfold y]
      exact row.project y _ _ (fun z hz => ih (rank z) (by omega) z rfl)
  rw [programValueAt_ranked p rank row.smaller x]
  exact project _ x rfl

/-- Finite rank makes the choice of the initial distribution irrelevant. The
scalar recurrence can compute observations without building the distribution. -/
theorem programValueAt_ranked_observation (p : Recursion.Program ι (D α) (D α)) (q : Recursion.Program ι β β)
    (rank : ι → ℕ) (observe : Option (D α) → Option β)
    (row : RankedObservation rank observe (fun k x => p.eval k x) (fun k x => q.eval k x)) (x : ι) :
    observe (programValueAt p x) = FixedPoint.value q.functional x :=
  programValueAt_ranked_relation p q rank (fun d v => observe d = v) ⟨row.smaller,row.project⟩ x

/-- An optional input stays strict on both sides of a ranked observation. -/
theorem functionValue_ranked_observation (p : Recursion.Program ι (D α) (D α)) (q : Recursion.Program ι β β)
    (f : (ι → Option (D α)) → Option (ι → Option (D α))) (source : ∀ k, f k = some (fun x => p.eval k x))
    (g : Option (ι → Option β)) (target : g = some (FixedPoint.value q.functional))
    (rank : ι → ℕ) (observe : Option (D α) → Option β) (strict : observe none = none)
    (row : RankedObservation rank observe (fun k x => p.eval k x) (fun k x => q.eval k x)) (input : Option ι) :
    observe ((functionValue (some f)).bind fun k => input.bind k) = g.bind fun k => input.bind k := by
  rw [functionValue_program p f source, target]
  cases input with
  | none => exact strict
  | some x => exact programValueAt_ranked_observation p q rank observe row x

namespace RankedObservation
variable {ι : Type} {rank : ι → ℕ} {observe : Option (D α) → Option ℝ}
  {f₁ f₂ : (ι → Option (D α)) → ι → Option (D α)} {g₁ g₂ : (ι → Option ℝ) → ι → Option ℝ}

theorem constant (observe : Option (D α) → Option ℝ) (value : ι → Option (D α)) (out : ι → Option ℝ)
    (checked : some (fun x => observe (value x)) = some out) :
    RankedObservation rank observe (fun _ x => value x) (fun _ x => out x) :=
  ⟨fun _ _ _ _ => rfl, fun x _ _ _ => congrFun (Option.some.inj checked) x⟩

theorem call (obs : Observation observe) (next : ι → Option ι) (below : ∀ x y, next x = some y → rank y < rank x) :
    RankedObservation rank observe (fun k x => (next x).bind k) (fun k x => (next x).bind k) := by
  constructor
  · intro x u v agree
    cases h : next x with
    | none => rfl
    | some y => exact agree y (below x y h)
  · intro x u v agree
    cases h : next x with
    | none => exact obs.missing
    | some y => exact agree y (below x y h)

theorem sub (obs : Observation observe) (stride : ℕ) (pos : 0 < stride) :
    RankedObservation id observe
      (fun k x => (Functions.subN.apply (some x) (some stride)).bind k)
      (fun k x => (Functions.subN.apply (some x) (some stride)).bind k) := by
  apply call obs
  intro x y h
  by_cases fits : stride ≤ x
  · simp [Functions.subN, Function2.apply, fits] at h
    change y < x
    omega
  · simp [Functions.subN, Function2.apply, fits] at h

theorem add (obs : Observation observe) (a : RankedObservation rank observe f₁ g₁) (b : RankedObservation rank observe f₂ g₂) :
    RankedObservation rank observe (fun k x => addValue (f₁ k x) (f₂ k x))
      (fun k x => Value.add (g₁ k x) (g₂ k x)) :=
  ⟨fun x u v h => congrArg₂ addValue (a.smaller x u v h) (b.smaller x u v h),
   fun x u v h => (obs.add _ _).trans (congrArg₂ Value.add (a.project x u v h) (b.project x u v h))⟩

theorem scale (obs : Observation observe) (w : ι → Option ℝ) (a : RankedObservation rank observe f₁ g₁) :
    RankedObservation rank observe (fun k x => scaleValue (w x) (f₁ k x))
      (fun k x => Value.mul (w x) (g₁ k x)) :=
  ⟨fun x u v h => congrArg (scaleValue (w x)) (a.smaller x u v h),
   fun x u v h => (obs.scale _ _).trans (congrArg (Value.mul (w x)) (a.project x u v h))⟩

theorem branch (obs : Observation observe) (test : ι → Option Bool) (a : RankedObservation rank observe f₁ g₁)
    (b : RankedObservation rank observe f₂ g₂) :
    RankedObservation rank observe (fun k x => Binding.conditionalValue (test x) (f₁ k x) (f₂ k x))
      (fun k x => Binding.conditionalValue (test x) (g₁ k x) (g₂ k x)) := by
  refine ⟨fun x u v h => congrArg₂ (Binding.conditionalValue (test x)) (a.smaller x u v h) (b.smaller x u v h), ?_⟩
  intro x u v h
  cases test x with
  | none => exact obs.missing
  | some p => cases p
              · exact b.project x u v h
              · exact a.project x u v h
end RankedObservation

namespace RankedMass
variable {ι : Type} {rank : ι → ℕ}
  {f₁ f₂ : (ι → Option (D α)) → ι → Option (D α)} {g₁ g₂ : (ι → Option ℝ) → ι → Option ℝ}

theorem constant (value : ι → Option (D α)) (out : ι → Option ℝ)
    (checked : some (fun x => massValue (value x)) = some out) :
    RankedObservation rank massValue (fun _ x => value x) (fun _ x => out x) :=
  RankedObservation.constant massValue value out checked

theorem call (next : ι → Option ι) (below : ∀ x y, next x = some y → rank y < rank x) :
    RankedObservation rank (@massValue α) (fun k x => (next x).bind k) (fun k x => (next x).bind k) :=
  RankedObservation.call Observation.mass next below

theorem sub (stride : ℕ) (pos : 0 < stride) :
    RankedObservation id (@massValue α)
      (fun k x => (Functions.subN.apply (some x) (some stride)).bind k)
      (fun k x => (Functions.subN.apply (some x) (some stride)).bind k) :=
  RankedObservation.sub Observation.mass stride pos

theorem add (a : RankedObservation rank massValue f₁ g₁) (b : RankedObservation rank massValue f₂ g₂) :
    RankedObservation rank massValue (fun k x => addValue (f₁ k x) (f₂ k x))
      (fun k x => Value.add (g₁ k x) (g₂ k x)) :=
  RankedObservation.add Observation.mass a b

theorem scale (w : ι → Option ℝ) (a : RankedObservation rank massValue f₁ g₁) :
    RankedObservation rank massValue (fun k x => scaleValue (w x) (f₁ k x))
      (fun k x => Value.mul (w x) (g₁ k x)) :=
  RankedObservation.scale Observation.mass w a

theorem branch (test : ι → Option Bool) (a : RankedObservation rank massValue f₁ g₁)
    (b : RankedObservation rank massValue f₂ g₂) :
    RankedObservation rank massValue (fun k x => Binding.conditionalValue (test x) (f₁ k x) (f₂ k x))
      (fun k x => Binding.conditionalValue (test x) (g₁ k x) (g₂ k x)) :=
  RankedObservation.branch Observation.mass test a b
end RankedMass

abbrev RankedScaling (rank : ι → ℕ) (seed : Option (D α)) :=
  RankedRelation rank (ObservedScale seed)

namespace RankedScaling
variable {ι : Type} {rank : ι → ℕ} {seed : Option (D α)}
  {f₁ f₂ : (ι → Option (D α)) → ι → Option (D α)} {g₁ g₂ : (ι → Option ℝ) → ι → Option ℝ}

private theorem missing (seed : Option (D α)) : ObservedScale seed none none :=
  fun obs => obs.missing

theorem constant (seed : Option (D α)) :
    RankedScaling rank seed (fun _ _ => seed) (fun _ _ => some ((1 : ℤ) : ℝ)) := by
  refine ⟨fun _ _ _ _ => rfl, ?_⟩
  intro _ _ _ _ o _
  cases h : o seed <;> simp [Value.mul]

theorem sub (seed : Option (D α)) (stride : ℕ) (pos : 0 < stride) :
    RankedScaling id seed
      (fun k x => (Functions.subN.apply (some x) (some stride)).bind k)
      (fun k x => (Functions.subN.apply (some x) (some stride)).bind k) := by
  refine ⟨(RankedMass.sub (α := α) stride pos).smaller, ?_⟩
  intro x u v agree
  by_cases fits : stride ≤ x
  · simpa [Functions.subN, Function2.apply, fits] using agree (x-stride) (by change x-stride < x; omega)
  · simpa [Functions.subN, Function2.apply, fits] using missing seed

theorem add (a : RankedScaling rank seed f₁ g₁) (b : RankedScaling rank seed f₂ g₂) :
    RankedScaling rank seed (fun k x => addValue (f₁ k x) (f₂ k x))
      (fun k x => Value.add (g₁ k x) (g₂ k x)) := by
  refine ⟨fun x u v h => congrArg₂ addValue (a.smaller x u v h) (b.smaller x u v h), ?_⟩
  intro x u v h o obs
  rw [obs.add, a.project x u v h obs, b.project x u v h obs]
  cases g₁ v x <;> cases g₂ v x <;> cases o seed <;> simp [Value.add,Value.mul,add_mul]

theorem scale (w : ι → Option ℝ) (a : RankedScaling rank seed f₁ g₁) :
    RankedScaling rank seed (fun k x => scaleValue (w x) (f₁ k x))
      (fun k x => Value.mul (w x) (g₁ k x)) := by
  refine ⟨fun x u v h => congrArg (scaleValue (w x)) (a.smaller x u v h), ?_⟩
  intro x u v h o obs
  rw [obs.scale, a.project x u v h obs]
  cases w x <;> cases g₁ v x <;> cases o seed <;> simp [Value.mul,mul_assoc]

theorem branch (p : ι → Option Bool) (a : RankedScaling rank seed f₁ g₁) (b : RankedScaling rank seed f₂ g₂) :
    RankedScaling rank seed (fun k x => Binding.conditionalValue (p x) (f₁ k x) (f₂ k x))
      (fun k x => Binding.conditionalValue (p x) (g₁ k x) (g₂ k x)) := by
  refine ⟨fun x u v h => congrArg₂ (Binding.conditionalValue (p x)) (a.smaller x u v h) (b.smaller x u v h), ?_⟩
  intro x u v h
  cases p x with
  | none => exact missing seed
  | some test => cases test
                 · exact b.project x u v h
                 · exact a.project x u v h

end RankedScaling

theorem functionValue_ranked_scaling (p : Recursion.Program ι (D α) (D α)) (q : Recursion.Program ι ℝ ℝ)
    (f : (ι → Option (D α)) → Option (ι → Option (D α))) (source : ∀ k, f k = some (fun x => p.eval k x))
    (g : Option (ι → Option ℝ)) (target : g = some (FixedPoint.value q.functional))
    (rank : ι → ℕ) (seed : Option (D α))
    (row : RankedScaling rank seed (fun k x => p.eval k x) (fun k x => q.eval k x)) (input : Option ι) :
    ObservedScale seed ((functionValue (some f)).bind fun k => input.bind k) (g.bind fun k => input.bind k) := by
  rw [functionValue_program p f source, target]
  cases input with
  | none => exact fun obs => obs.missing
  | some x => exact programValueAt_ranked_relation p q rank _ row x


end QSym.Distribution.Atomic
