import QSym.GeometricGrid
import QSym.DistributionRange
import QSym.DistributionSum
import QSym.DistributionSequentialModel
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

open scoped Classical

theorem partialIntegral_finite (points : Finset ℝ) (f : ℝ → ℝ) :
    partialIntegral volume (fun x => some (if x ∈ points then f x else 0)) = some 0 := by
  apply NullSupportCertificate.integrate (probes := []) (points := points.toList)
  constructor
  · exact fun _ _ => ⟨_, rfl⟩
  · intro _ x away
    have h : x ∉ points := fun hx => away x (by simpa using hx) rfl
    simp [h]

/-- A finite family of singleton tests vanishes off the image of the index
set. Images need not be injective, and the score can depend on the index. -/
theorem finite_singletons {ι : Type} (s : Finset ι) (g : ι → ℝ) (x : ℝ) (f : ι → ℝ) :
    Summation.finite s (fun i => if x = g i then some (f i) else some 0) =
      some (if x ∈ s.image g then ∑ i ∈ s, if x = g i then f i else 0 else 0) := by
  simp only [Summation.finite]
  rw [if_pos (by intro i _; split <;> rfl)]
  congr 1
  split
  · apply Finset.sum_congr rfl
    intro i _
    split <;> rfl
  · rename_i h
    apply Finset.sum_eq_zero
    intro i hi
    have hx : x ≠ g i := fun e => h (Finset.mem_image.mpr ⟨i, hi, e.symm⟩)
    simp [hx]

/-- No expansion of the integer range is needed. Its image is a finite
set, even for repeated grid points. The score is total on that set. -/
theorem partialSum_singletons (l u : ℤ) (g : ℤ → ℝ) (x : ℝ) (f : ℤ → ℝ) :
    partialSum (fun i => if l ≤ i ∧ i ≤ u then
      (if x = g i then some (f i) else some 0) else some 0) =
    some (if x ∈ (Finset.Icc l u).image g then
      ∑ i ∈ Finset.Icc l u, if x = g i then f i else 0 else 0) := by
  let s := Finset.Icc l u
  let k := fun i => if l ≤ i ∧ i ≤ u then
    (if x = g i then some (f i) else some 0) else some 0
  have off (i : ℤ) (hi : i ∉ s) : k i = some 0 := by
    exact if_neg (show ¬ (l ≤ i ∧ i ≤ u) by simpa [s] using hi)
  rw [partialSum_eq_value, Summation.finite_support norm (by simp) s k off]
  refine Eq.trans ?_ (finite_singletons s g x f)
  simp only [Summation.finite, k]
  congr 1
  · apply forall_congr
    intro i
    apply forall_congr
    intro hi
    rw [if_pos (Finset.mem_Icc.mp hi)]
  · apply congrArg some
    apply Finset.sum_congr rfl
    intro i hi
    rw [if_pos (Finset.mem_Icc.mp hi)]

theorem and_decisions (p q : Prop) [Decidable p] [Decidable q] :
    Value.and (some (decide p)) (some (decide q)) = some (decide (p ∧ q)) := by
  by_cases h : p <;> simp [h, Value.and]

open QSym.Readable in
theorem evalRatProduct {Γ : List Binding.Ty} (ξ : Env) (ρ : Binding.Env Γ)
    (x y : Binding.Expr Γ (.scalar .rational)) :
    (x * y).eval ξ ρ = Functions.mulQ.apply (x.eval ξ ρ) (y.eval ξ ρ) := rfl

theorem scale_present {α : Type} (r : ℝ) (d : D α) :
    scaleValue (some r) (some d) = some (.scale r d) := rfl

theorem mul_ite_arg (p : Prop) [Decidable p] (x a b : Option ℝ) :
    Value.mul x (if p then a else b) =
      if p then Value.mul x a else Value.mul x b := by split <;> rfl

macro "qsym_zero_pairing" : tactic => `(tactic| (
  simp (disch := positivity) only [Expr.eval_productR, Expr.eval_sumR, Region.fold, Positive.repeat,
    Functions.pi, Functions.sqrtR, Functions.expR, Value.inv, if_pos, if_neg,
    Binding.Expr.evalDirect_eq, Readable.bindD, Readable.bindRealD,
    Readable.rangeD, rangeValue, pair_range, finite_singletons,
    integrate_getD, integrate_scaleValue, GeometricGrid.evalIntAdd, GeometricGrid.evalIntMul,
    Functions.addZ, Functions.mulZ, Readable.castNZ,
    Readable.sumIntD, Readable.both, Readable.binary, Readable.castQR, Readable.castZQ,
    partialIntegral_finite, partialSum_singletons, and_decisions, evalRatProduct, mul_ite, mul_ite_arg,
    Functions.leZ, Function2.apply, Functions.mulQ, sumValue,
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
    weightValue, weight, lebesgueValue, densityValue, scale_present, addValue, diracValue,
    Bind.bind, Pure.pure, zeroValue, integrate, Value.mul.eq_1, Value.add, Option.some_bind, Option.bind_some,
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
