import QSym.CellProduct

/-! Erase the success markers at the leaves of a coordinate kernel for a
terminal observation. The graph presentation of a real bind can replace
an ordinary bind at the observation boundary, even under earlier draws.
The input of each bind stays unchanged and its test remains partial. -/
noncomputable section
namespace QSym.Distribution.IndependentProduct

namespace Marginal
variable {α β : Type} {m n : Option (D (D α))} {u v : Option (D α)}

theorem point (x : Option (D α)) :
    TotalEq (bindValue (diracValue x) (some some)) x := by
  cases x <;> intro <;> rfl

theorem empty :
    TotalEq (bindValue (zeroValue (α := D α)) (some some)) zeroValue :=
  fun _ => rfl

theorem add (left : TotalEq (bindValue m (some some)) u)
    (right : TotalEq (bindValue n (some some)) v) :
    TotalEq (bindValue (addValue m n) (some some)) (addValue u v) := by
  intro t
  rw [bind_addValue, integrate_addValue, integrate_addValue, left t, right t]

theorem scale (w : Option ℝ) (h : TotalEq (bindValue m (some some)) u) :
    TotalEq (bindValue (scaleValue w m) (some some)) (scaleValue w u) := by
  intro t
  rw [bind_scaleValue, integrate_scaleValue, integrate_scaleValue, h t]

theorem guard (p : Option Bool) (h : TotalEq (bindValue m (some some)) u) :
    TotalEq (bindValue (Binding.guardValue p m) (some some)) (Binding.guardValue p u) := by
  rcases p with _|(_|_)
  · intro; rfl
  · intro; rfl
  · exact h

theorem choice (p : Option Bool) (left : TotalEq (bindValue m (some some)) u)
    (right : TotalEq (bindValue n (some some)) v) :
    TotalEq (bindValue (Binding.conditionalValue p m n) (some some))
      (Binding.conditionalValue p u v) := by
  rcases p with _|(_|_)
  · intro; rfl
  · exact right
  · exact left

theorem step (source : Option (D β)) {k : β → Option (D (D α))} {f : β → Option (D α)}
    (inner : ∀ x, TotalEq (bindValue (k x) (some some)) (f x)) :
    TotalEq (bindValue (bindValue source (some k)) (some some)) (bindValue source (some f)) := by
  rw [bindValue_assoc]
  intro t
  cases source with
  | none => rfl
  | some d =>
    refine (integrate_bind d _ _).trans (Eq.trans ?_ (integrate_bind d _ _).symm)
    exact congrArg (integrate d) (funext fun x => inner x t)

theorem realStep (source : Option (D β)) {k : β → Option (D (D ℝ))} {f : β → Option (D ℝ)}
    (inner : ∀ x, TotalEq (bindValue (k x) (some some)) (f x)) :
    TotalEq (bindValue (bindValue source (some k)) (some some))
      (GraphFibre.realBindValue source (some f)) :=
  fun t => (step source inner t).trans (GraphFibre.realBind_total source (some f) t).symm

#qsym_check_axioms point
#qsym_check_axioms empty
#qsym_check_axioms add
#qsym_check_axioms scale
#qsym_check_axioms guard
#qsym_check_axioms choice
#qsym_check_axioms step
#qsym_check_axioms realStep
end Marginal

macro "qsym_cell_marginal" : tactic => `(tactic| (
  try qsym_indexed_expression
  repeat' first
    | exact Marginal.point _
    | exact Marginal.empty
    | refine Marginal.add ?_ ?_
    | refine Marginal.scale _ ?_
    | refine Marginal.guard _ ?_
    | refine Marginal.choice _ ?_ ?_
    | (refine Marginal.realStep _ ?_; intro)
    | (refine Marginal.step _ ?_; intro)
))

end QSym.Distribution.IndependentProduct
