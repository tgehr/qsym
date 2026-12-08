import QSym.Binding
import QSym.DistributionRecursiveInspection

/-! Interpret an expression in each candidate environment before collecting its
possible observations. Function application, sampling and repeated reads of an
unknown recursive kernel use the same candidate throughout a program run. -/
noncomputable section
namespace QSym.Distribution.RecursiveInspection
open QSym.Binding

variable {ω α β : Type}

def observations (worlds : Set ω) (read : ω → α) : Set α := possible read worlds

/-- Nonemptiness distinguishes an exact observation from an inconsistent
specification with no candidate executions. -/
def Determines (worlds : Set ω) (read : ω → α) (a : α) : Prop :=
  worlds.Nonempty ∧ ∀ w ∈ worlds, read w = a

theorem determines_iff (worlds : Set ω) (read : ω → α) (a : α) :
    Determines worlds read a ↔ observations worlds read = {a} := by
  constructor
  · rintro ⟨⟨w, hw⟩, h⟩
    apply Set.Subset.antisymm
    · rintro _ ⟨v, hv, rfl⟩
      exact Set.mem_singleton_iff.mpr (h v hv)
    · rintro _ rfl
      exact ⟨w, hw, h w hw⟩
  · intro h
    obtain ⟨w, hw, _⟩ := (h.ge (Set.mem_singleton a) : a ∈ observations worlds read)
    refine ⟨⟨w, hw⟩, fun v hv => ?_⟩
    exact Set.mem_singleton_iff.mp (h.le ⟨v, hv, rfl⟩)

/-- A candidate fixes the entire higher-order binding environment. A value of
distribution type retains its chart and partial observers within each world. -/
def denotations (worlds : Set ω) (ξ : ω → QSym.Env) (ρ : ω → Binding.Env Γ)
    (e : Binding.Expr Γ t) : Set (Option t.denote) :=
  observations worlds (fun w => e.eval (ξ w) (ρ w))

theorem reduction_preserves {x y : Binding.Expr Γ t} (h : Binding.Reduction x y)
    (worlds : Set ω) (ξ : ω → QSym.Env) (ρ : ω → Binding.Env Γ) :
    denotations worlds ξ ρ x = denotations worlds ξ ρ y :=
  congrArg (observations worlds) (funext fun w => h.sound (ξ w) (ρ w))

theorem application (f : Binding.Expr Γ (.arrow a b)) (x : Binding.Expr Γ a)
    (worlds : Set ω) (ξ : ω → QSym.Env) (ρ : ω → Binding.Env Γ) :
    denotations worlds ξ ρ (.app f x) = observations worlds (fun w =>
      (f.eval (ξ w) (ρ w)).bind fun g => (x.eval (ξ w) (ρ w)).bind g) := rfl

/-- The exact kernel at w supplies the sampling law. Sampling again uses its
ordinary bind in that same world, so choosing a candidate adds no random draw. -/
theorem sampling (d : Binding.Expr Γ (.distribution a))
    (k : Binding.Expr Γ (.arrow a (.distribution b)))
    (worlds : Set ω) (ξ : ω → QSym.Env) (ρ : ω → Binding.Env Γ) :
    denotations worlds ξ ρ (.binary (c := .distribution b) bindValue d k) =
      observations worlds (fun w => bindValue (d.eval (ξ w) (ρ w)) (k.eval (ξ w) (ρ w))) := rfl

theorem shared_pair (worlds : Set ω) (read : ω → α) :
    observations worlds (fun w => (read w, read w)) =
      (fun a => (a,a)) '' observations worlds read :=
  (possible_comp read (fun a => (a,a)) worlds).symm

/-- Two reads of this recursive error mass agree even though neither
projection individually determines a real number. -/
theorem shared_step_errors :
    observations (candidates step) (fun d => (d.error,d.error)) = {(0,0), (1,1)} := by
  simp [observations, possible, candidates_step, Set.image_insert_eq, returned, failed]

/-- Unfolding just one occurrence changes its correlation with the other
occurrence, even though the marginal set of candidates is invariant. -/
theorem mixed_step_errors :
    observations (candidates step) (fun d => (d.error,(step d).error)) = {(0,1), (1,0)} := by
  simp only [observations, possible, candidates_step, Set.image_insert_eq, Set.image_singleton,
    step_returned, step_failed]
  rfl

/-- A model that chooses a single ordinary result in each world cannot
validate unguarded unfolding pointwise for this program on any inhabited
set of worlds. -/
theorem no_pointwise_solution {worlds : Set ω} (hne : worlds.Nonempty) (read : ω → Outcome) :
    ¬ ∀ w ∈ worlds, read w = step (read w) := by
  obtain ⟨w, hw⟩ := hne
  exact fun h => no_fixed_point (read w) (h w hw).symm

/-- With one unfolding per stage, every finite computation is exact.
An observer can extract a value on which all sufficiently deep stages agree. -/
def stages (f : α → α) (seed : α) : ℕ → α
  | 0 => seed
  | n+1 => f (stages f seed n)

def Settles (read : α → β) (u : ℕ → α) (b : β) := ∃ k, ∀ n, k ≤ n → read (u n) = b

theorem settles_unique {u : ℕ → α} {read : α → β} {x y : β}
    (hx : Settles read u x) (hy : Settles read u y) : x = y := by
  obtain ⟨k,h⟩ := hx
  obtain ⟨l,g⟩ := hy
  exact (h (max k l) (le_max_left _ _)).symm.trans (g _ (le_max_right _ _))

theorem stages_total (seed : Outcome) :
    Settles (fun d => d.success + d.error) (stages step seed) 1 := by
  refine ⟨1, ?_⟩
  intro n hn
  cases n with
  | zero => contradiction
  | succ n =>
    simp only [stages, step]
    split <;> norm_num [returned, failed]

theorem stages_error_unsettled (seed : Outcome) (r : ℝ) :
    ¬ Settles Outcome.error (stages step seed) r := by
  rintro ⟨k, h⟩
  have a := h (k+1) (Nat.le_succ _)
  have b := h (k+2) (by omega)
  change (step (stages step seed k)).error = r at a
  change (step (step (stages step seed k))).error = r at b
  have either : step (stages step seed k) = failed ∨ step (stages step seed k) = returned := by
    unfold step
    split <;> simp
  rcases either with v | v
  · rw [v] at a b
    rw [step_failed] at b
    change 1 = r at a
    change 0 = r at b
    linarith
  · rw [v] at a b
    rw [step_returned] at b
    change 0 = r at a
    change 1 = r at b
    linarith

end QSym.Distribution.RecursiveInspection
end
