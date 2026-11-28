import QSym.DistributionPolynomialGrid
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

noncomputable section
namespace QSym.Distribution
open Set

/-- Count the inputs on which the partial map actually attains a value. -/
def CountableFibres (f : ℝ → Option ℝ) : Prop := ∀ y, {x | f x = some y}.Countable

theorem CountableFibres.variable : CountableFibres (fun x : ℝ => some x) := by
  intro y
  simp

theorem CountableFibres.polynomial {f : ℝ → Option ℝ} {p : List ℚ}
    (poly : StepSource.PolynomialOn (fun _ => True) f p) (a : ℚ)
    (different : StepSource.polyEvalQ p 0 ≠ StepSource.polyEvalQ p a) : CountableFibres f :=
  fun y => (poly.finite_fibre a different y).countable

structure CountableOperator (op : Option ℝ → Option ℝ) : Prop where
  missing : op none = none
  fibres : CountableFibres (fun t => op (some t))

namespace CountableOperator

theorem comp {op : Option ℝ → Option ℝ} {f : ℝ → Option ℝ} (outer : CountableOperator op)
    (inner : CountableFibres f) : CountableFibres (fun x => op (f x)) := by
  intro y
  let s := {t | op (some t) = some y}
  have cover : (⋃ t ∈ s, {x | f x = some t}).Countable :=
    (outer.fibres y).biUnion (fun t _ => inner t)
  apply cover.mono
  intro x hx
  change op (f x) = some y at hx
  cases e : f x with
  | none => simp [e, outer.missing] at hx
  | some t => exact mem_iUnion₂.mpr ⟨t, by simpa [e] using hx, e⟩

private theorem admitted (g : Function1 ℝ ℝ) {x y : ℝ} (h : g.apply (some x) = some y) :
    g.domain x ∧ g.value x = y := by
  by_cases d : g.domain x <;> simp_all [Function1.apply]

private theorem injective (g : Function1 ℝ ℝ) (h : InjOn g.value {x | g.domain x}) : CountableOperator g.apply :=
  ⟨rfl, fun _ => Subsingleton.countable (fun _ hx _ hz =>
    h (admitted g hx).1 (admitted g hz).1 ((admitted g hx).2.trans (admitted g hz).2.symm))⟩

theorem exp : CountableOperator Functions.expR.apply :=
  injective _ Real.exp_injective.injOn

theorem sinh : CountableOperator Functions.sinhR.apply :=
  injective _ Real.sinh_injective.injOn

theorem log : CountableOperator Functions.logR.apply :=
  injective _ Real.strictMonoOn_log.injOn

theorem sqrt : CountableOperator Functions.sqrtR.apply :=
  injective _ (fun _ hx _ hz h => (Real.sqrt_inj hx hz).mp h)

theorem reciprocal : CountableOperator (Value.inv (α := ℝ)) := by
  refine ⟨rfl, fun y => ?_⟩
  apply (countable_singleton y⁻¹).mono
  intro x hx
  change Value.inv (some x) = some y at hx
  by_cases nz : x = 0
  · simp [Value.inv, nz] at hx
  · simpa [Value.inv, nz] using congrArg (Option.map (fun t : ℝ => t⁻¹)) hx

theorem abs : CountableOperator Value.abs := by
  refine ⟨rfl, fun y => ?_⟩
  apply ((Set.finite_singleton (-y)).insert y).countable.mono
  intro x hx
  have eq : |x| = y := Option.some.inj hx
  by_cases pos : 0 ≤ x
  · exact Or.inl ((abs_of_nonneg pos).symm.trans eq)
  · exact Or.inr (by rw [← eq, abs_of_neg (lt_of_not_ge pos), neg_neg]; rfl)

private theorem twoFamilies (g : Function1 ℝ ℝ) (left right : ℝ → ℤ → ℝ)
    (cover : ∀ a x, g.value a = g.value x → ∃ k, x = left a k ∨ x = right a k) :
    CountableOperator g.apply := by
  refine ⟨rfl, fun y => ?_⟩
  by_cases hit : ∃ a, g.value a = y
  · obtain ⟨a, ha⟩ := hit
    apply ((countable_range (left a)).union (countable_range (right a))).mono
    intro x hx
    obtain ⟨k, hk | hk⟩ := cover a x (ha.trans (admitted g hx).2.symm)
    · exact Or.inl ⟨k, hk.symm⟩
    · exact Or.inr ⟨k, hk.symm⟩
  · apply (countable_empty : (∅ : Set ℝ).Countable).mono
    intro x hx
    exact (hit ⟨x, (admitted g hx).2⟩).elim

theorem sine : CountableOperator Functions.sinR.apply :=
  twoFamilies _ (fun a k => 2*k*Real.pi+a) (fun a k => (2*k+1)*Real.pi-a)
    (fun _ _ h => Real.sin_eq_sin_iff.mp h)

theorem cosine : CountableOperator Functions.cosR.apply :=
  twoFamilies _ (fun a k => 2*k*Real.pi+a) (fun a k => 2*k*Real.pi-a)
    (fun _ _ h => Real.cos_eq_cos_iff.mp h)

end CountableOperator
end QSym.Distribution
