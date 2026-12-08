import QSym.DistributionAtomicKernel

/-! Recursive inference may inspect entire distributions at smaller inputs.
Finite rank suffices even for discontinuous observations and for continuous
outcome spaces. The proof keeps the exact presentation returned at each point. -/
noncomputable section
namespace QSym.Distribution.Atomic

/-- Changing the candidate callback outside lower ranks has no effect here. -/
def ReadsLower (rank : ι → ℕ) (step : (ι → σ) → ι → σ) : Prop :=
  ∀ x f g, (∀ y, rank y < rank x → f y = g y) → step f x = step g x

variable {ι σ β α : Type} {rank : ι → ℕ}

private theorem same_after {step : (ι → σ) → ι → σ} (h : ReadsLower rank step) (n : ℕ) (f g : ι → σ) :
    ∀ x, rank x < n → step^[n] f x = step^[n] g x := by
  induction n generalizing f g with
  | zero => intro x hx; exact (Nat.not_lt_zero _ hx).elim
  | succ n ih =>
    intro x hx
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact h x _ _ (fun y hy => ih f g y (by omega))

def rankedValue (rank : ι → ℕ) (step : (ι → Option β) → ι → Option β) (x : ι) : Option β :=
  step^[rank x + 1] (fun _ => none) x

theorem rankedValue_stable {step : (ι → Option β) → ι → Option β} (h : ReadsLower rank step) (x : ι) (k : ℕ)
    (enough : rank x < k) (seed : ι → Option β) :
    step^[k] seed x = rankedValue rank step x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt enough)
  rw [Function.iterate_add_apply]
  exact same_after h _ _ _ x (Nat.lt_succ_self _)

theorem rankedValue_unfold {step : (ι → Option β) → ι → Option β} (h : ReadsLower rank step) (x : ι) :
    step (rankedValue rank step) x = rankedValue rank step x := by
  conv_rhs => unfold rankedValue; rw [Function.iterate_succ_apply']
  exact h x _ _ (fun y hy => (rankedValue_stable h y _ hy _).symm)

theorem rankedValue_unique {step : (ι → Option β) → ι → Option β} (h : ReadsLower rank step) {f : ι → Option β} (fixed : step f = f) :
    f = rankedValue rank step := by
  funext x
  rw [← rankedValue_stable h x _ (Nat.lt_succ_self _) f]
  exact (congrFun ((Function.IsFixedPt.iterate fixed (rank x + 1)).eq) x).symm

private theorem iterate_eq (step : (ι → Option β) → ι → Option β) (k : ℕ) :
    Recursion.iterate (fun f => some (step f)) k = step^[k] (fun _ => none) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ← ih]; rfl

theorem ranked_fixedValue {step : (ι → Option β) → ι → Option β} (h : ReadsLower rank step) :
    Recursion.fixedValue (some (fun f => some (step f))) = some (rankedValue rank step) := by
  apply congrArg some
  funext x
  change Recursion.settle _ = _
  cases v : rankedValue rank step x with
  | some d =>
    apply Recursion.settle_eq_some (rank x + 1)
    intro k hk
    rw [iterate_eq, rankedValue_stable h x k (by omega), v]
  | none =>
    apply Recursion.settle_eq_none
    rintro ⟨d, k, hk⟩
    have bad := hk (max k (rank x + 1)) (le_max_left _ _)
    rw [iterate_eq, rankedValue_stable h x _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)), v] at bad
    contradiction

/-- The production zero-seeded kernel gives the same unique answer. When
a lower-rank query is undefined, the zero-seeded fallback also sees a
missing stage, so it cannot manufacture a valid density. -/
theorem ranked_functionValue {step : (ι → Option (D α)) → ι → Option (D α)}
    (h : ReadsLower rank step) :
    functionValue (some (fun f => some (step f))) = some (rankedValue rank step) := by
  unfold functionValue
  simp only [Option.some_bind, ranked_fixedValue h, Option.map_some]
  apply congrArg some
  funext x
  cases v : rankedValue rank step x with
  | some d => simp [v]
  | none =>
    simp only [v, Option.orElse_none]
    apply limitValue_missing (n := rank x + 1)
    have stages (k : ℕ) : iterateKernel step k = step^[k] (fun _ => some .zero) := by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ← ih]; rfl
    exact (congrFun (stages _) x).trans ((rankedValue_stable h x _ (Nat.lt_succ_self _) _).trans v)

/-- Construct a callback by finite iteration before invoking it. The callback
can perform an arbitrary inspection when invoked. Creating it is total. -/
def callbackStep (step : σ → σ) (seed : σ) (previous : ℕ → Option σ) : ℕ → Option σ
  | 0 => some seed
  | n+1 => (previous n).map step

private theorem callback_reads (step : σ → σ) (seed : σ) : ReadsLower id (callbackStep step seed) := by
  intro n f g h
  cases n with
  | zero => rfl
  | succ n => simp only [callbackStep, h n (Nat.lt_succ_self n)]

theorem callback_fixed (step : σ → σ) (seed : σ) :
    Recursion.fixedValue (some (fun f => some (callbackStep step seed f))) =
      some (fun n => some (step^[n] seed)) := by
  rw [ranked_fixedValue (callback_reads step seed)]
  apply congrArg some
  apply Eq.symm
  apply rankedValue_unique (callback_reads step seed)
  funext n
  cases n with
  | zero => rfl
  | succ n => rw [Function.iterate_succ_apply']; rfl

theorem run_ranked_callback {step : (ι → Option (D α)) → ι → Option (D α)}
    (h : ReadsLower rank step) (x : ι) (seed : ι → Option (D α)) :
    ((Recursion.fixedValue (some (fun f => some (callbackStep step seed f)))).bind
        (fun g => g (rank x + 1))).bind (fun callback => callback x) =
      (functionValue (some (fun f => some (step f)))).bind (fun g => g x) := by
  rw [callback_fixed, ranked_functionValue h]
  exact rankedValue_stable h x _ (Nat.lt_succ_self _) seed

/-- The PSI lowering stores each unfolded callback as a Dirac at a function.
Only constructing the next callback is strict; its body runs on application. -/
def stageStep (step : σ → σ) (seed : σ) (prev : ℕ → Option (D σ)) :
    ℕ → Option (D σ)
  | 0 => some (.dirac seed)
  | n+1 => bindValue (prev n) (some (fun f => some (.dirac (step f))))

private theorem stage_reads (step : σ → σ) (seed : σ) : ReadsLower id (stageStep step seed) := by
  intro n f g h
  cases n with
  | zero => rfl
  | succ n => simp only [stageStep, h n (Nat.lt_succ_self n)]

theorem stage_fixed (step : σ → σ) (seed : σ) :
    Recursion.fixedValue (some (fun f => some (stageStep step seed f))) =
      some (fun n => some (.dirac (step^[n] seed))) := by
  rw [ranked_fixedValue (stage_reads step seed)]
  apply congrArg some
  apply Eq.symm
  apply rankedValue_unique (stage_reads step seed)
  funext n
  cases n with
  | zero => rfl
  | succ n => rw [Function.iterate_succ_apply']; rfl

/-- A finite stage only needs an endomorphism on callbacks. In particular,
the body may inspect its argument discontinuously. Its output at this depth
is an exact finite unfolding even if there is no unguarded fixed point. -/
theorem run_finite_stage (step : (ι → Option (D α)) → ι → Option (D α))
    (seed : ι → Option (D α)) (n : ℕ) (x : ι) :
    bindValue ((Recursion.fixedValue (some (fun f => some (stageStep step seed f)))).bind
        (fun g => g n)) (some (fun callback => callback x)) = step^[n] seed x := by
  rw [stage_fixed]
  rfl

/-- A recursive distribution value is strict in its previous approximation,
as in `iterateBody`. This also preserves a missing intermediate value. -/
def valueStageStep (step : D α → Option (D α)) (previous : ℕ → Option (D (D α))) : ℕ → Option (D (D α))
  | 0 => some (.dirac .zero)
  | n+1 => bindValue (previous n) (some fun prior => diracValue (step prior))

private theorem valueStageStep_reads (step : D α → Option (D α)) : ReadsLower id (valueStageStep step) := by
  intro n a b h
  cases n with
  | zero => rfl
  | succ n => simp only [valueStageStep, h n (Nat.lt_succ_self n)]

theorem run_value_stage (step : D α → Option (D α)) (n : ℕ) :
    bindValue ((Recursion.fixedValue (some fun f => some (valueStageStep step f))).bind (fun g => g n))
      (some some) = iterateBody step n := by
  rw [ranked_fixedValue (valueStageStep_reads step)]
  have eq : (fun i => diracValue (iterateBody step i)) = rankedValue id (valueStageStep step) := by
    apply rankedValue_unique (valueStageStep_reads step)
    funext i
    cases i with
    | zero => rfl
    | succ i =>
      simp only [valueStageStep,iterateBody]
      cases iterateBody step i <;> rfl
  rw [← eq]
  change bindValue (diracValue (iterateBody step n)) (some some) = iterateBody step n
  cases iterateBody step n <;> rfl

/-- Sampling the stage number rank(x)+1 and invoking its callback at x
gives the production zero-seeded kernel at x, for every chart and outcome. -/
theorem run_ranked_stages {step : (ι → Option (D α)) → ι → Option (D α)}
    (h : ReadsLower rank step) (x : ι) (seed : ι → Option (D α)) :
    bindValue ((Recursion.fixedValue (some (fun f => some (stageStep step seed f)))).bind
        (fun g => g (rank x + 1))) (some (fun callback => callback x)) =
      (functionValue (some (fun f => some (step f)))).bind (fun g => g x) := by
  rw [stage_fixed, ranked_functionValue h]
  exact rankedValue_stable h x _ (Nat.lt_succ_self _) seed

end QSym.Distribution.Atomic
