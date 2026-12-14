import QSym.Region
import QSym.DistributionNullSupportModel
import QSym.LinearObservation
import QSym.IntegrationLaws

/-!
Pointwise or almost-everywhere zero continuous terms are invisible to terminal total tests only
when all the pointwise operations are defined. Reduce the strict Option
operations *inside* each integral before using any null support argument.
For a real-valued bind, expose its rows only under a total score.
-/
namespace QSym.Distribution

-- An identity score can eta-reduce to Option.some before simp matches
-- the application of an arbitrary total test in realIntegralRows_total.
theorem GraphFibre.realIntegralRows_id (rows : ℝ → D ℝ) :
    integrate (GraphFibre.realIntegralRows rows) some = integrate (.integral rows) some :=
  GraphFibre.realIntegralRows_total rows id

open MeasureTheory

/-- Totality of the score on the exceptional point matters. In particular,
`f` cannot denote a partial value, even at the point itself. -/
theorem partialIntegral_singleton (a : ℝ) (f : ℝ → ℝ) :
    partialIntegral volume (fun x => if x = a then some (f x) else some 0) = some 0 := by
  apply NullSupportCertificate.integrate (probes := []) (points := [a])
  constructor
  · intro _ x
    split <;> exact ⟨_,rfl⟩
  · intro _ x away
    exact if_neg (away a (by simp))

-- Expose the exceptional branch without evaluating any unchosen terms.
theorem not_nonzero_eq_zero (x : ℝ) :
    Value.not (Value.nonzero (some x)) = some (decide (x = 0)) := by
  by_cases h : x = 0 <;> simp [h, Value.not, Value.nonzero]

theorem bind_ite_arg {α β : Type} (p : Prop) [Decidable p] (a b : Option α) (f : α → Option β) :
    (if p then a else b).bind f = if p then a.bind f else b.bind f := by split <;> rfl

theorem getD_ite_arg {α : Type} (p : Prop) [Decidable p] (a b : Option α) (d : α) :
    (if p then a else b).getD d = if p then a.getD d else b.getD d := by split <;> rfl

theorem integrate_ite_arg {α : Type} (p : Prop) [Decidable p] (a b : D α) (f : α → Option ℝ) :
    integrate (if p then a else b) f = if p then integrate a f else integrate b f := by split <;> rfl

macro "qsym_zero_pairing" : tactic => `(tactic| (
  simp (disch := positivity) only [Expr.eval_productR, Expr.eval_sumR, Region.fold, Positive.repeat,
    Functions.pi, Functions.sqrtR, Functions.expR, Value.inv, if_pos, if_neg,
    Binding.Expr.evalDirect_eq, Readable.bindD, Readable.bindRealD,
    Readable.integralD, Readable.integralRealD, Readable.weightD, Readable.lebesgueD,
    Readable.addD, Readable.scaleD, Readable.scaleRatD, Readable.δ, Readable.zeroD,
    Readable.choose, Readable.negated, Readable.unary, Readable.expR,
    Readable.lam, Readable.useVar, Readable.vector, Readable.consV, Readable.nilV,
    Readable.unit, Readable.pair, Readable.scalar, Readable.nat, Readable.int,
    Readable.bool, Readable.rat, Readable.real, Readable.natR, Readable.intR,
    Readable.fracR, Readable.ratR, Readable.powR, evalProbeMul, evalProbeAdd,
    Binding.conditionalValue, not_nonzero_eq_zero, decide_eq_true_eq,
    add_eq_zero_iff_eq_neg, bind_ite_arg, getD_ite_arg, integrate_ite_arg,
    Binding.Expr.eval, Binding.Env.cons, Expr.eval,
    Functions.castQR, Functions.castNZ, Functions.castZQ, Function1.apply, if_true,
    Tensor.nilValue, Tensor.consValue, Tensor.pairValue, withFailure, massValue,
    bindValue, Distribution.bind, integralValue, GraphFibre.realBindValue,
    GraphFibre.realBind, GraphFibre.realIntegralValue, GraphFibre.realIntegralRows_total,
    GraphFibre.realIntegralRows_id,
    weightValue, weight, lebesgueValue, densityValue, scaleValue, addValue, diracValue,
    Bind.bind, Pure.pure, zeroValue, integrate, Value.mul, Value.add, Option.some_bind, Option.bind_some,
    Option.map, Option.getD_some, Nat.cast_zero, Int.cast_zero, Rat.cast_zero,
    zero_mul, mul_zero, add_zero, zero_add, partialIntegral_zero, partialIntegral_singleton]
  all_goals qsym_collect_pairing
))

macro "qsym_zero_normalize " z:term : tactic => `(tactic| (
  refine ⟨$z, by norm_num, ?_, ?_⟩
  · qsym_zero_pairing
  · intro f
    qsym_zero_pairing
))

macro "qsym_zero_mean " z:term : tactic => `(tactic| (
  refine ⟨$z, by norm_num, ?_, ?_⟩
  · qsym_zero_pairing
  · qsym_zero_pairing
))

end QSym.Distribution
