import QSym.PowerWeight
import QSym.NatFill

/-! Exact integration of a sum of weighted score values on the unit interval.
Every coefficient may depend on the arbitrary real-valued test. -/
noncomputable section
namespace QSym.Distribution.Bernstein
open MeasureTheory Set Convolution

abbrev Row := ℝ × ℕ × ℕ

def body : List Row → ℝ → ℝ
  | [], _ => 0
  | (c,r,s)::xs, x => c * (x^r * (1-x)^s) + body xs x

def value : List Row → ℝ
  | [] => 0
  | (c,r,s)::xs => c * PowerWeight.area r s + value xs

theorem solve (l : List Row) {w : ℝ → Option ℝ}
    (h : ∀ x, w x = some ((Icc 0 1).indicator (body l) x)) :
    massValue (weightValue (some w) lebesgueValue) = some (value l) := by
  have hv : ∀ xs, Continuous (body xs) ∧ (∫ x in (0:ℝ)..1, body xs x) = value xs := by
    intro xs
    induction xs with
    | nil => simp [body, value, show body [] = (fun _ => 0) from rfl, continuous_const]
    | cons row xs ih =>
      obtain ⟨c,r,s⟩ := row
      have hc : Continuous (fun x : ℝ => c * (x^r * (1-x)^s)) := by fun_prop
      refine ⟨hc.add ih.1, ?_⟩
      simp only [body, value]
      rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) (ih.1.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, PowerWeight.area_eq, ih.2]
  have hi : Integrable ((Icc 0 1).indicator (body l)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (hv l).1.integrableOn_Icc
  rw [mass_weight_test]
  change partialIntegral volume (fun x => Value.mul (some 1) (w x)) = _
  simp_rw [Value.mul_one_left, h]
  rw [partial_of_integrable hi, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, (hv l).2]

theorem nil {α : Type} : @Tensor.nilValue α = some Matrix.vecEmpty := by
  rw [IndependentProduct.point_empty]
  rfl

theorem cons {α : Type} {m : ℕ} (x : α) (xs : Fin m → α) :
    Tensor.consValue (some x) (some xs) = some (Matrix.vecCons x xs) := by
  rw [IndependentProduct.point_cons]
  rfl

macro "qsym_bernstein " probe:ident : tactic => `(tactic| (
  simp only [$probe:ident, evalProbeAdd, evalProbeMul,
    Readable.massD, Readable.weightD, Readable.lebesgueD, Readable.maskR, Readable.maskN,
    Readable.lam, Readable.app, Readable.useVar, Readable.δ, Readable.zeroD, Readable.scalar,
    Readable.nat, Readable.int, Readable.rat, Readable.natR, Readable.intR, Readable.fracR,
    Readable.real, Readable.ratR, Readable.bool, Readable.unit, Readable.vector,
    Readable.pair, Readable.consV, Readable.nilV, Readable.both, Readable.either,
    Readable.leR, Readable.ltR, Readable.powR, Readable.castNR, Readable.castZR,
    Readable.castNZ, Readable.castZQ, Readable.castQR, Readable.unary, Readable.binary,
    Binding.Expr.evalDirect_eq, Binding.Expr.eval, Expr.eval, Functions.castQR,
    Functions.castNZ, Functions.castZQ, Function1.apply, if_true, Option.bind_some,
    Option.some_bind, Option.map_some, diracValue, zeroValue, Binding.Env.cons,
    Expr.sumR, Expr.productR, Region.fold, Positive.repeat, id_eq,
    Tensor.pairValue, nil, cons]
  have mult (a b : ℝ) : Value.mul (some a) (some b) = some (a*b) := rfl
  have plus (a b : ℝ) : Value.add (some a) (some b) = some (a+b) := rfl
  norm_num [mult, plus, Value.add_zero_right, Value.add_zero_left]
  refine solve _ ?_
  intro x
  by_cases hl : 0 ≤ x <;> by_cases hu : x ≤ 1 <;>
    norm_num [body, Set.indicator, hl, hu, Value.mask, Value.le, Value.lt,
      Value.and, Value.or, Value.mul, Value.add, ← not_le] <;> ring
))

#qsym_check_axioms solve
end QSym.Distribution.Bernstein
