import QSym.DistributionRankedInspection

/-! Exact inspection along any well-founded call relation. A single input
can depend on infinitely many predecessors without a uniform finite bound on
their ranks. The callback is allowed to inspect their entire joint answer. -/
noncomputable section
namespace QSym.Distribution.Atomic

variable {ι β : Type} {r : ι → ι → Prop}

def ReadsPredecessors (r : ι → ι → Prop) (step : (ι → Option β) → ι → Option β) :=
  ∀ x f g, (∀ y, r y x → f y = g y) → step f x = step g x

private noncomputable def extendBelow (x : ι) (f : ∀ y, r y x → Option β) (y : ι) : Option β := by
  classical
  exact if h : r y x then f y h else none

def wellFoundedValue (wf : WellFounded r) (step : (ι → Option β) → ι → Option β) :
    ι → Option β := wf.fix fun x prior => step (extendBelow x prior) x

theorem wellFoundedValue_unfold (wf : WellFounded r) (step : (ι → Option β) → ι → Option β)
    (h : ReadsPredecessors r step) (x : ι) :
    wellFoundedValue wf step x = step (wellFoundedValue wf step) x := by
  unfold wellFoundedValue
  rw [WellFounded.fix_eq]
  apply h
  intro y hy
  simp [extendBelow, hy]

/-- Each input consults only finitely many predecessors. This permits
an arbitrary observation of the answers, including a discontinuous one. -/
def ReadsFinite (r : ι → ι → Prop) (step : (ι → Option β) → ι → Option β) :=
  ∀ x, ∃ ys : List ι, ∀ f g,
    (∀ y, y ∈ ys → r y x → f y = g y) → step f x = step g x

theorem ReadsFinite.below {step : (ι → Option β) → ι → Option β} (h : ReadsFinite r step) :
    ReadsPredecessors r step := by
  intro x f g agree
  obtain ⟨_, eq⟩ := h x
  exact eq f g (fun y _ => agree y)

/-- A finite list of dependencies at each node gives a finite evaluation
depth for each input, independently of the seed. The well-founded order need
not have finite height. For two subcomputations, adding their depths supplies
a common depth because either calculation accepts an arbitrary continuation. -/
theorem ReadsFinite.stable {step : (ι → Option β) → ι → Option β}
    (h : ReadsFinite r step) (wf : WellFounded r) (x : ι) :
    ∃ n : ℕ, ∀ k, step^[n] k x = wellFoundedValue wf step x := by
  induction x using wf.induction with
  | h x ih =>
    obtain ⟨ys, eq⟩ := h x
    have common (zs : List ι) : ∃ n : ℕ, ∀ k y, y ∈ zs → r y x →
        step^[n] k y = wellFoundedValue wf step y := by
      induction zs with
      | nil => exact ⟨0, fun _ _ h => by cases h⟩
      | cons z zs rest =>
        obtain ⟨n, tail⟩ := rest
        by_cases hz : r z x
        · obtain ⟨m, head⟩ := ih z hz
          refine ⟨m+n, fun k y member rel => ?_⟩
          rcases List.mem_cons.mp member with e | member
          · rw [e, Function.iterate_add_apply, head]
          · rw [Nat.add_comm m n, Function.iterate_add_apply, tail _ y member rel]
        · refine ⟨n, fun k y member rel => ?_⟩
          rcases List.mem_cons.mp member with e | member
          · exact False.elim (hz (e ▸ rel))
          · exact tail k y member rel
    obtain ⟨n, all⟩ := common ys
    refine ⟨n+1, fun k => ?_⟩
    rw [Function.iterate_succ_apply', wellFoundedValue_unfold wf step h.below x]
    exact eq _ _ (all k)

theorem wellFoundedValue_unique (wf : WellFounded r) (step : (ι → Option β) → ι → Option β)
    (h : ReadsPredecessors r step) {f : ι → Option β} (hf : step f = f) :
    f = wellFoundedValue wf step := by
  funext x
  induction x using wf.induction with
  | h x ih =>
    conv_lhs => rw [← congrFun hf x]
    rw [wellFoundedValue_unfold wf step h x]
    exact h x _ _ ih

theorem ranked_eq_wellFounded (rank : ι → ℕ) (step : (ι → Option β) → ι → Option β)
    (h : ReadsLower rank step) :
    rankedValue rank step = wellFoundedValue (measure rank).wf step := by
  apply wellFoundedValue_unique (measure rank).wf step h
  funext x
  exact rankedValue_unfold h x

/-! A well-founded limit query need not be continuous in the sequence of
finite approximations. Its unique exact answer may differ even from an
eventually constant observation of those approximations. -/
namespace LimitQuery

inductive Index
  | point (n : ℕ)
  | all

private def below : Index → Index → Prop
  | .point m, .point n => m < n
  | .point _, .all => True
  | .all, _ => False

private theorem accPoint (n : ℕ) : Acc below (.point n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    constructor
    intro y hy
    cases y with
    | point m => exact ih m hy
    | all => exact False.elim hy

private theorem wf : WellFounded below := by
  constructor
  intro i
  cases i with
  | point n => exact accPoint n
  | all =>
    constructor
    intro y hy
    cases y with
    | point n => exact accPoint n
    | all => exact False.elim hy

private def query (f : Index → Option Bool) : Index → Option Bool := by
  classical
  exact fun i => match i with
    | .point 0 => some true
    | .point (n+1) => f (.point n)
    | .all => some (decide (∀ n, f (.point n) = some true))

private theorem reads : ReadsPredecessors below query := by
  intro x f g h
  cases x with
  | point n =>
    cases n with
    | zero => rfl
    | succ n => exact h (.point n) (Nat.lt_succ_self n)
  | all =>
    have same (n : ℕ) : f (.point n) = g (.point n) := h _ trivial
    have eqv : (∀ n, f (.point n) = some true) ↔ ∀ n, g (.point n) = some true := by
      constructor
      · intro a n; rw [← same n]; exact a n
      · intro a n; rw [same n]; exact a n
    simp [query, eqv]

theorem exact_answer : wellFoundedValue wf query = fun _ => some true := by
  symm
  apply wellFoundedValue_unique wf query reads
  funext x
  cases x with
  | point n => cases n <;> rfl
  | all => simp [query]

private theorem finite_point (k n : ℕ) :
    query^[k] (fun _ => none) (.point n) = if n < k then some true else none := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    cases n with
    | zero => simp [query]
    | succ n => simpa only [query, Nat.succ_lt_succ_iff] using ih n

theorem finite_limit (k : ℕ) : query^[k+1] (fun _ => none) .all = some false := by
  rw [Function.iterate_succ_apply']
  have missing : ¬ ∀ n, query^[k] (fun _ => none) (.point n) = some true := by
    intro all
    simpa [finite_point] using all k
  simp [query, missing]

end LimitQuery

end QSym.Distribution.Atomic
end
