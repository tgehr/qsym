import QSym.LinearObservation
import QSym.IntegrationLaws

/-!
Zero-weight continuous terms are invisible to terminal total tests only
when all the pointwise operations are defined. Reduce the strict Option
operations *inside* each integral before applying partialIntegral_zero.
For a real-valued bind, expose its rows only under a total score.
-/
namespace QSym.Distribution

-- An identity score can eta-reduce to Option.some before simp matches
-- the application of an arbitrary total test in realIntegralRows_total.
theorem GraphFibre.realIntegralRows_id (rows : ℝ → D ℝ) :
    integrate (GraphFibre.realIntegralRows rows) some = integrate (.integral rows) some :=
  GraphFibre.realIntegralRows_total rows id

macro "qsym_zero_pairing" : tactic => `(tactic| (
  simp only [Binding.Expr.evalDirect_eq, Readable.bindD, Readable.bindRealD,
    Readable.integralD, Readable.integralRealD, Readable.weightD, Readable.lebesgueD,
    Readable.addD, Readable.scaleD, Readable.scaleRatD, Readable.δ, Readable.zeroD,
    Readable.lam, Readable.useVar, Readable.vector, Readable.consV, Readable.nilV,
    Readable.unit, Readable.pair, Readable.scalar, Readable.nat, Readable.int,
    Readable.bool, Readable.rat, Readable.real, Readable.natR, Readable.intR,
    Readable.fracR, Readable.ratR, Readable.powR, evalProbeMul, evalProbeAdd,
    Binding.Expr.eval, Binding.Env.cons, Expr.eval,
    Functions.castQR, Functions.castNZ, Functions.castZQ, Function1.apply, if_true,
    Tensor.nilValue, Tensor.consValue, Tensor.pairValue, withFailure, massValue,
    bindValue, Distribution.bind, integralValue, GraphFibre.realBindValue,
    GraphFibre.realBind, GraphFibre.realIntegralValue, GraphFibre.realIntegralRows_total,
    GraphFibre.realIntegralRows_id,
    weightValue, weight, lebesgueValue, densityValue, scaleValue, addValue, diracValue,
    Bind.bind, Pure.pure, zeroValue, integrate, Value.mul, Value.add, Option.some_bind, Option.bind_some,
    Option.map, Option.getD, Nat.cast_zero, Int.cast_zero, Rat.cast_zero,
    zero_mul, mul_zero, add_zero, zero_add, partialIntegral_zero]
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
