import QSym.SummationElementary

/-! Two finite sums whose terms agree at any index with any bound above it. -/
noncomputable section
namespace QSym.SummationElementary
open Summation

theorem range_within {A : Type} [AddCommMonoid A] [TopologicalSpace A] [T2Space A] {f g : Option ℕ → ℕ → Option A} {I : Option ℕ} (hI : I = some 1)
    (h : ∀ i d, f (Functions.addN.apply (Functions.addN.apply (some i) I) (some d)) i = g (Functions.addN.apply (Functions.addN.apply (some i) I) (some d)) i) (n : Option ℕ) :
    rangeValue (some (f n)) n = rangeValue (some (g n)) n := by
  subst hI
  cases n with
  | none => rfl
  | some n =>
    refine finite_congr _ fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    have e : Functions.addN.apply (Functions.addN.apply (some i) (some 1)) (some (n-(i+1))) = some n := by
      simp only [Function2.apply, Functions.addN, if_true]
      exact congrArg some (by omega)
    have := h i (n-(i+1))
    rwa [e] at this

end QSym.SummationElementary
