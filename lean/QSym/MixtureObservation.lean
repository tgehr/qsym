import QSym.Collected
import QSym.DistributionBindObservation
import QSym.DistributionFactorModel
import QSym.DistributionInterval

/-! Evaluate a finite mixture against an arbitrary score. Integrals of
continuous components are partial, so multiply their weights strictly. In
particular a scaled density cannot be erased just because its scale is 0. -/
namespace QSym.Distribution.MixtureObservation

theorem bind_test {α β : Type} (d : Option (D α)) (k : α → Option (D β))
    (f : β → Option ℝ) :
    (bindValue d (some k)).bind (fun b => integrate b f) =
      d.bind (fun a => integrate a (fun x => (k x).bind (fun b => integrate b f))) := by
  cases d with
  | none => rfl
  | some a => exact integrate_bind a k f

theorem point_test {α : Type} (x : Option α) (f : α → Option ℝ) :
    (diracValue x).bind (fun d => integrate d f) = x.bind f := by
  cases x <;> rfl

theorem zero_test {α : Type} (f : α → Option ℝ) :
    zeroValue.bind (fun d => integrate d f) = some 0 := rfl

theorem mul_value (a b : ℝ) : Value.mul (some a) (some b) = some (a*b) := rfl

macro "qsym_mixture" : tactic => `(tactic| (
  intro t
  qsym_collect_casts
  simp only [integrate_scaleValue, integrate_addValue, GraphFibre.realBind_total,
    bind_test, point_test, zero_test, Option.some_bind, Option.bind_some, integrate_dirac,
    Value.mul_add, ← Value.mul_assoc, mul_value, mul_zero, Value.add_zero_left,
    Value.add_zero_right, Value.mul_one_left]
  all_goals norm_num [Binding.Env.cons, ← mul_assoc, Value.mul_one_left, Value.add_zero_left, Value.add_zero_right]
))

#qsym_check_axioms bind_test
end QSym.Distribution.MixtureObservation
