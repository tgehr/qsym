import QSym.DistributionRecursiveInspection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact fixed-point classification when all recursive reads feed one
two-valued observation. The two arms may be arbitrary kernels and can have
different total masses. -/
namespace QSym.Distribution.RecursiveInspection.Cases

def step (p : α → Bool) (no yes : α) (x : α) : α := if p x then yes else no

theorem fixed_iff (p : α → Bool) (no yes x : α) :
    step p no yes x = x ↔ x = no ∧ p no = false ∨ x = yes ∧ p yes = true := by
  cases h : p x <;> simp only [step, h, Bool.false_eq_true, if_false, if_true]
  · constructor
    · rintro rfl
      exact Or.inl ⟨rfl,h⟩
    · rintro (⟨rfl,_⟩ | ⟨rfl,h'⟩)
      · rfl
      · simp_all
  · constructor
    · rintro rfl
      exact Or.inr ⟨rfl,h⟩
    · rintro (⟨rfl,h'⟩ | ⟨rfl,_⟩)
      · simp_all
      · rfl

theorem impossible {p : α → Bool} {no yes : α} (hn : p no = true) (hy : p yes = false) :
    ¬ ∃ x, step p no yes x = x := by
  rintro ⟨x,h⟩
  simp [fixed_iff,hn,hy] at h

/-- When the arms agree on the observed bit, the answer is unique and two
unfoldings from any seed compute it, without a monotonicity assumption. -/
theorem unique_after_two {p : α → Bool} {no yes : α} (agree : p no = p yes) (seed x : α) :
    step p no yes x = x ↔ x = step p no yes (step p no yes seed) := by
  rw [fixed_iff]
  cases h : p no <;> have hy := agree.symm.trans h <;>
    cases hs : p seed <;> simp [fixed_iff,step,hs,h,hy]

theorem both {p : α → Bool} {no yes : α} (hn : p no = false) (hy : p yes = true) (x : α) :
    step p no yes x = x ↔ x = no ∨ x = yes := by simp [fixed_iff,hn,hy]

/-- When both arms solve the equation, comparison of the two whole outcomes
determines whether a least solution exists. -/
theorem least_iff [PartialOrder α] {p : α → Bool} {no yes : α}
    (hn : p no = false) (hy : p yes = true) (x : α) :
    IsLeast {y | step p no yes y = y} x ↔ x = no ∧ no ≤ yes ∨ x = yes ∧ yes ≤ no := by
  have yn := (both hn hy no).2 (Or.inl rfl)
  have yy := (both hn hy yes).2 (Or.inr rfl)
  constructor
  · rintro ⟨hx,le⟩
    rcases (both hn hy x).1 hx with rfl | rfl
    · exact Or.inl ⟨rfl,le yy⟩
    · exact Or.inr ⟨rfl,le yn⟩
  · rintro (⟨rfl,h⟩ | ⟨rfl,h⟩)
    · exact ⟨yn, fun y he => ((both hn hy y).1 he).elim (fun eq => eq.ge) (fun eq => eq ▸ h)⟩
    · exact ⟨yy, fun y he => ((both hn hy y).1 he).elim (fun eq => eq ▸ h) (fun eq => eq.ge)⟩

/-- If all recursive reads feed an observation, the fixed point search
can take place on the observation results, including exact boundaries. -/
theorem observed_fixed_iff (observe : α → β) (run : β → α) (x : α) :
    run (observe x) = x ↔ ∃ b, observe (run b) = b ∧ run b = x := by
  constructor
  · intro h
    exact ⟨observe x, congrArg observe h, h⟩
  · rintro ⟨b,h,rfl⟩
    rw [h]

/-- Once a source analysis selects a fixed observation, one unfolding at
any witness of that observation reproduces the chosen whole kernel. -/
theorem observed_least [Preorder α] (observe : α → β) (run : β → α)
    (b : β) (fixed : observe (run b) = b)
    (least : ∀ c, observe (run c) = c → run b ≤ run c)
    (seed : α) (witness : observe seed = b) :
    IsLeast {x | run (observe x) = x} (run (observe seed)) := by
  rw [witness]
  refine ⟨(observed_fixed_iff observe run _).2 ⟨b, fixed, rfl⟩, ?_⟩
  intro x hx
  obtain ⟨c,h,rfl⟩ := (observed_fixed_iff observe run _).1 hx
  exact least c h

/-- Representatives of the regions on which the body is constant suffice
for complete fixed-point enumeration. Each candidate is checked again at
its own observation, which can lie on a boundary. -/
theorem observed_fixed_on_regions (observe : α → β) (run : β → α) (probes : Set β)
    (cover : ∀ x, ∃ r ∈ probes, run r = run (observe x)) (x : α) :
    run (observe x) = x ↔ ∃ r ∈ probes,
      let b := observe (run r)
      observe (run b) = b ∧ run b = x := by
  constructor
  · intro h
    obtain ⟨r,hr,he⟩ := cover x
    refine ⟨r,hr,?_⟩
    dsimp only
    rw [he.trans h, h]
    exact ⟨rfl,rfl⟩
  · rintro ⟨r,_,h⟩
    exact (observed_fixed_iff observe run x).2 ⟨_,h⟩

/-- To realize an anchored error probability it suffices to put mass on
failure alone. The new raw error mass is itself a subprobability. -/
theorem normalized_witness {a w s e : ℝ} (ha : 0 < a) (hw : 0 ≤ w)
    (hs : 0 ≤ s) (he : 0 ≤ e) (total : s + e ≤ 1) :
    let d := a * e / (a + w * s)
    0 ≤ d ∧ d ≤ 1 ∧ w * d / (a + w * d) = w * e / (a + w * (s + e)) := by
  dsimp only
  have h1 : 0 < a + w * s := add_pos_of_pos_of_nonneg ha (mul_nonneg hw hs)
  have h2 : 0 ≤ a * e / (a + w * s) := div_nonneg (mul_nonneg ha.le he) h1.le
  have h3 : 0 < a + w * (a * e / (a + w * s)) :=
    add_pos_of_pos_of_nonneg ha (mul_nonneg hw h2)
  have h4 : 0 < a + w * (s + e) := add_pos_of_pos_of_nonneg ha (mul_nonneg hw (add_nonneg hs he))
  refine ⟨h2, (div_le_one h1).2 ?_, (div_eq_div_iff h3.ne' h4.ne').2 ?_⟩
  · exact (mul_le_of_le_one_right ha.le (by linarith)).trans (le_add_of_nonneg_right (mul_nonneg hw hs))
  · field_simp [h1.ne']
    ring

/-- Recursive inspection of the unchanged argument gives a separate
equation at each input. An input may itself be a higher-order value. -/
def rows {α : ι → Type*} (p : ∀ i, α i → Bool) (no yes : ∀ i, α i)
    (f : ∀ i, α i) (i : ι) : α i := step (p i) (no i) (yes i) (f i)

theorem rows_fixed_iff {α : ι → Type*} (p : ∀ i, α i → Bool) (no yes f : ∀ i, α i) :
    rows p no yes f = f ↔ ∀ i, step (p i) (no i) (yes i) (f i) = f i :=
  ⟨fun h i => congrFun h i, fun h => funext h⟩

/-- A function is a least solution exactly when it selects a least
solution at every input, even if different rows select different arms. -/
theorem rows_least_iff {α : ι → Type*} [∀ i, PartialOrder (α i)]
    (p : ∀ i, α i → Bool) (no yes f : ∀ i, α i) :
    IsLeast {g | rows p no yes g = g} f ↔
      ∀ i, IsLeast {x | step (p i) (no i) (yes i) x = x} (f i) := by
  classical
  constructor
  · rintro ⟨fixed, least⟩ i
    refine ⟨congrFun fixed i, ?_⟩
    intro y hy
    let g := Function.update f i y
    have hg : rows p no yes g = g := by
      funext j
      by_cases same : j = i
      · subst j
        simpa [g, rows] using hy
      · simpa [g, rows, Function.update_of_ne same] using congrFun fixed j
    simpa [g] using least hg i
  · intro h
    exact ⟨funext (fun i => (h i).1), fun g hg i => (h i).2 (congrFun hg i)⟩

end QSym.Distribution.RecursiveInspection.Cases
