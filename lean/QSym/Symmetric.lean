import QSym.Statistics
import QSym.Convolution
import QSym.AxiomCheck

/-! Normalization on partial domains. Keep the critical value separate from
the empty measure, and test the resulting law only against total scores. -/
namespace QSym.Distribution
variable {α : Type} {d shown : Option (D α)} {err : Option ℝ}

structure PartialLaw (source displayed : Option (D α)) (failure : Option ℝ) : Prop where
  normalized : TotalEq (normalizeAgainst source source) displayed
  error : (massValue source).map (fun z => if z = 0 then 1 else 0) = failure

def PartialScore (source : Option (D α)) (f : α → ℝ) (v : Option ℝ) : Prop :=
  ((normalizeAgainst source source).bind fun q => integrate q (fun x => some (f x))) = v

theorem PartialLaw.score (h : PartialLaw d shown err) {f : α → ℝ} {v : Option ℝ}
    (e : (shown.bind fun q => integrate q (fun x => some (f x))) = v) :
    PartialScore d f v := (h.normalized f).trans e

theorem PartialScore.conditional {f : α → ℝ} {x z : ℝ}
    (h : PartialScore d f (some x)) (hz : massValue d = some z) (hp : 0 < z) :
    ConditionalMean d f x := by
  have n : Normalized d (normalizeAgainst d d) := by
    refine ⟨z, hp, hz, ?_⟩
    simp [normalizeAgainst, hz, hp.ne']
    exact fun _ => rfl
  exact n.mean _ _ h

namespace PartialLaw

theorem active {z : ℝ} (mass : massValue d = some z) (hp : 0 < z)
    (values : ∀ f : α → ℝ, (d.bind fun q => integrate q (fun x => some (f x))) =
      Value.mul (some z) (shown.bind fun q => integrate q (fun x => some (f x)))) :
    PartialLaw d shown (some 0) := by
  constructor
  · intro f
    simp only [normalizeAgainst, mass, Option.some_bind, hp.ne', if_false]
    have scale : ((scaleValue (some z⁻¹) d).bind fun q => integrate q (fun x => some (f x))) =
        Value.mul (some z⁻¹) (d.bind fun q => integrate q (fun x => some (f x))) := by
      cases d <;> rfl
    rw [scale, values]
    cases shown.bind fun q => integrate q (fun x => some (f x)) <;>
      simp [Value.mul, ← mul_assoc, hp.ne']
  · simp [mass, hp.ne']

theorem empty (h : massValue d = some 0) : PartialLaw d zeroValue (some 1) := by
  constructor
  · rw [normalizeAgainst_zero _ h]
    exact fun _ => rfl
  · simp [h]

theorem invalid : PartialLaw (α := α) none none none :=
  ⟨fun _ => rfl, rfl⟩

macro "qsym_partial_score" : tactic => `(tactic| (
  split <;> (try split) <;> simp [*, integrate, zeroValue, Value.mul, Value.add] <;> ring
))

macro "qsym_partial_law " c:term:arg support:term:arg : tactic => `(tactic| (
  simp only [Readable.δ, Readable.bool, Readable.scalar, Readable.fracR, Readable.binary,
    Readable.maskR, Readable.scaleD, Readable.zeroD, Readable.addD, Readable.choose,
    Readable.bindRealD, Readable.lam, Readable.useVar, Readable.real, Readable.ratR, Readable.powR,
    Binding.Env.cons, Convolution.eval_add, Convolution.eval_mul,
    Binding.Expr.evalDirect_eq, Binding.Expr.eval, Expr.sumR, Expr.productR, Region.fold,
    Positive.repeat, Expr.eval, Value.lt, Value.le, Binding.conditionalValue, Option.some_bind,
    Option.pure_def, Option.bind_eq_bind, Int.cast_zero, Int.cast_one, decide_eq_true_eq]
  try simp only [Expr.eval]
  rcases lt_trichotomy 0 $c with hp | he | hn
  · have hle := hp.le
    have hpi := Real.pi_pos
    have hne := hp.ne'
    by_cases hs : $support
    · simp (disch := positivity) [hp, hne, hle, hs, Expr.eval, Real.pi_pos.le, Real.pi_pos.ne', Binding.guardValue, Value.mask,
        GraphFibre.realBindValue, GraphFibre.realBind,
        Functions.pi, Functions.expR, Functions.sqrtR, Functions.castQR, Function1.apply,
        Value.mul, Value.add, Value.inv, diracValue, scaleValue, addValue]
      refine active rfl ?_ ?_
      · positivity
      intro f
      norm_num [integrate, Value.mul, Value.add] <;> ring
    · simp (disch := positivity) [hp, hne, hle, hs, Expr.eval, Real.pi_pos.le, Real.pi_pos.ne', Binding.guardValue, Value.mask,
        GraphFibre.realBindValue, GraphFibre.realBind,
        Functions.pi, Functions.expR, Functions.sqrtR, Functions.castQR, Function1.apply,
        Value.mul, Value.add, Value.inv, diracValue, scaleValue, addValue]
      try contradiction
      all_goals apply empty
      all_goals simp [massValue, integrate, Value.mul, Value.add]
  · simp [← he, Binding.guardValue, GraphFibre.realBindValue, invalid]
  · have hnp := not_lt.mpr hn.le
    have hne := hn.ne
    simp [hn, hnp, hne, Binding.guardValue, GraphFibre.realBindValue, GraphFibre.realBind, zeroValue]
    exact empty rfl
))
#qsym_check_axioms active
#qsym_check_axioms empty
#qsym_check_axioms invalid
#qsym_check_axioms score
#qsym_check_axioms PartialScore.conditional

end PartialLaw
end QSym.Distribution
