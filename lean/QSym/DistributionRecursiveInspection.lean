import Mathlib.Data.Real.Basic
import Mathlib.Order.FixedPoints
import Mathlib.Tactic.Linarith

/-! Inspecting a distribution inside its own definition. The source example is
PSI's `examples/qsym/step-recursive.psi`. It ignores the returned value, so
the successful and erroneous masses suffice to describe each call. -/
namespace QSym.Distribution.RecursiveInspection
noncomputable section
open Set

structure Outcome where
  success : ℝ
  error : ℝ
  success_nonneg : 0 ≤ success
  error_nonneg : 0 ≤ error
  total_le_one : success + error ≤ 1

def returned : Outcome := ⟨1, 0, by norm_num, by norm_num, by norm_num⟩
def failed : Outcome := ⟨0, 1, by norm_num, by norm_num, by norm_num⟩

/-- Flip a fair coin between a successful return and the recursive call.
Normalize counting both success and assertion error, as PSI's infer does. -/
def errorPr (d : Outcome) : ℝ := (d.error / 2) / ((1 + d.success + d.error) / 2)

theorem inference_mass_pos (d : Outcome) : 0 < (1 + d.success + d.error) / 2 := by
  linarith [d.success_nonneg, d.error_nonneg]

theorem errorPr_zero_iff (d : Outcome) : errorPr d = 0 ↔ d.error = 0 := by
  simp [errorPr, div_eq_zero_iff, ne_of_gt (inference_mass_pos d)]

def step (d : Outcome) : Outcome := if errorPr d = 0 then failed else returned

theorem no_fixed_point (d : Outcome) : step d ≠ d := by
  intro h
  have same := congrArg Outcome.error h
  by_cases e : d.error = 0
  · simp [step, (errorPr_zero_iff d).2 e, failed, e] at same
  · have hne : errorPr d ≠ 0 := fun z => e ((errorPr_zero_iff d).1 z)
    simp [step, hne, returned] at same
    exact e same.symm

/-- All possible exact results of a single application. Information increases
as the candidate set shrinks. An occurrence shared in the exact function
receives the same argument throughout. -/
def possible (f : α → β) (s : Set α) : Set β := f '' s

theorem possible_exact (f : α → β) (x : α) : possible f {x} = {f x} :=
  image_singleton

theorem possible_comp (f : α → β) (g : β → γ) (s : Set α) :
    possible g (possible f s) = possible (g ∘ f) s := image_image _ _ _

/-- Greatest fixed point by inclusion, equivalently least in the precision
order. This construction is an outer approximation to ordinary solutions. -/
def candidates (f : α → α) : Set α := (⟨possible f, fun _ _ => image_mono⟩ : Set α →o Set α).gfp

theorem candidates_unfold (f : α → α) : possible f (candidates f) = candidates f :=
  (⟨possible f, fun _ _ => image_mono⟩ : Set α →o Set α).map_gfp

theorem contains_postfixed (f : α → α) {s : Set α} (h : s ⊆ possible f s) :
    s ⊆ candidates f :=
  (⟨possible f, fun _ _ => image_mono⟩ : Set α →o Set α).le_gfp h

theorem contains_fixed (f : α → α) {x : α} (h : f x = x) : x ∈ candidates f :=
  contains_postfixed f (s := {x}) (by rw [possible_exact, h]) (mem_singleton x)

theorem step_returned : step returned = failed := if_pos ((errorPr_zero_iff _).2 rfl)

theorem step_failed : step failed = returned :=
  if_neg (fun h => one_ne_zero ((errorPr_zero_iff _).1 h))

theorem candidates_step : candidates step = {returned, failed} := by
  apply Subset.antisymm
  · rw [← candidates_unfold]
    rintro x ⟨d, _, rfl⟩
    by_cases h : errorPr d = 0 <;> simp [step, h]
  · apply contains_postfixed
    intro x hx
    rcases hx with h | h
    · exact ⟨failed, by simp, step_failed.trans h.symm⟩
    · exact ⟨returned, by simp, step_returned.trans (mem_singleton_iff.mp h).symm⟩

/-- Total mass is exact despite the uncertainty about the outcome. -/
theorem candidates_total_mass :
    possible (fun d => d.success + d.error) (candidates step) = {1} := by
  simp [candidates_step, possible, image_insert_eq, returned, failed]

/-- At every positive precision a zero-test admits both answers. Intersecting
all the input intervals first certifies zero. Thus direct image does not in
general preserve directed limits in the order of increasing precision. -/
def zeroTest (x : ℝ) : Bool := decide (x = 0)

theorem zeroTest_interval {r : ℝ} (h : 0 < r) :
    possible zeroTest (Icc 0 r) = univ := by
  apply eq_univ_of_forall
  intro b
  cases b with
  | false => exact ⟨r, ⟨h.le, le_rfl⟩, by simp [zeroTest, h.ne']⟩
  | true => exact ⟨0, ⟨le_rfl, h.le⟩, by simp [zeroTest]⟩

theorem zeroTest_limit :
    possible zeroTest (⋂ r : {r : ℝ // 0 < r}, Icc 0 (r : ℝ)) = {true} := by
  have h : (⋂ r : {r : ℝ // 0 < r}, Icc 0 (r : ℝ)) = {0} := by
    ext x
    simp only [mem_iInter, mem_Icc, mem_singleton_iff]
    constructor
    · intro hx
      have h0 := (hx ⟨1, one_pos⟩).1
      by_contra ne
      have pos : 0 < x := lt_of_le_of_ne h0 (Ne.symm ne)
      have half := (hx ⟨x / 2, half_pos pos⟩).2
      change x ≤ x / 2 at half
      linarith
    · rintro rfl r
      exact ⟨le_rfl, r.property.le⟩
  simp [h, possible_exact, zeroTest]

end
end QSym.Distribution.RecursiveInspection
