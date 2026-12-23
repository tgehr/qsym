import QSym.DistributionIntegral
import QSym.IntegrationLaws
import QSym.Region
import QSym.Collected
import QSym.DistributionBindObservation

/-! A binding reduction of a function of an *arbitrary* test can determine
a whole finite distribution. Keep that reduction separate from any use of
the law in the interior of a larger expression. -/
noncomputable section
namespace QSym.Distribution

-- Expose the two arithmetic operations in a linear probe without unfolding
-- the implementation of addition or multiplication on the carrier.
open QSym.Readable in
theorem evalProbeAdd {Γ : List Binding.Ty} (ξ : Env) (ρ : Binding.Env Γ)
    (x y : Binding.Expr Γ (.scalar .real)) :
    (x + y).eval ξ ρ = Value.add (x.eval ξ ρ) (y.eval ξ ρ) := rfl

open QSym.Readable in
theorem evalProbeMul {Γ : List Binding.Ty} (ξ : Env) (ρ : Binding.Env Γ)
    (x y : Binding.Expr Γ (.scalar .real)) :
    (x * y).eval ξ ρ = Value.mul (x.eval ξ ρ) (y.eval ξ ρ) := rfl

-- A closed atom can contain a partial numeric conversion, even when the
-- converted value is just a literal. Prove its domain on the reduced side
-- only. The original distribution may have infinitely many summands.
macro "qsym_probe_casts " h:ident value:ident : tactic => `(tactic| (
  unfold $value at $h:ident
  conv_rhs at $h =>
    simp only [evalProbeAdd, evalProbeMul, Readable.lam, Readable.app, Readable.useVar,
      Readable.scalar, Readable.δ, Readable.pair, Readable.vector, Readable.consV, Readable.nilV,
      Readable.nat, Readable.int, Readable.rat, Readable.natR, Readable.intR, Readable.fracR,
      Binding.Expr.evalDirect_eq, Binding.Expr.eval, Expr.eval,
      Functions.castQR, Functions.castNZ, Functions.castZQ, Function1.apply,
      if_true, Option.bind_some, Option.some_bind]
))

-- A total score at any defined point yields a present value. After those
-- local domains have been proved, an identically zero row can be removed
-- pointwise, including inside other integrals.
theorem probeMassZero : massValue (weightValue (some (fun _ => some 0)) lebesgueValue) = some 0 := by
  simp [weightValue, weight, lebesgueValue, densityValue, massValue, integrate,
    Value.mul_one_left, Value.mul_one_right, partialIntegral_zero]

-- Instantiate the real parameters of an integral at the values of a
-- total score. Only unfold the two residual expressions, leaving all
-- proofs about the original source and all integration steps opaque.
macro "qsym_score_values " probe:ident body:ident : tactic => `(tactic| (
  -- If substitution only replaces scores at literal points, the two
  -- evaluations can coincide definitionally, even under an integral.
  -- Avoid normalizing the common integrand and its domain predicates.
  first
  | rfl
  | (simp only [$probe:ident, $body:ident, evalProbeAdd, evalProbeMul,
      Readable.massD, Readable.weightD, Readable.lebesgueD, Readable.maskR, Readable.maskN,
      Readable.lam, Readable.app, Readable.useVar, Readable.δ, Readable.zeroD, Readable.scalar,
      Readable.nat, Readable.int, Readable.rat, Readable.natR, Readable.intR, Readable.fracR,
      Readable.real, Readable.ratR, Readable.bool, Readable.unit, Readable.vector,
      Readable.pair, Readable.consV, Readable.nilV, Readable.both, Readable.either,
      Readable.leR, Readable.ltR, Readable.powR, Readable.castNR, Readable.castZR,
      Readable.castNZ, Readable.castZQ, Readable.castQR, Readable.unary, Readable.binary,
      Binding.Expr.evalDirect_eq, Binding.Expr.eval, Expr.eval, Functions.castQR,
      Functions.castNZ, Functions.castZQ, Function1.apply, if_true, Option.bind_some, Option.some_bind,
      Option.map_some, Distribution.diracValue, Distribution.zeroValue, Binding.Env.cons,
      Distribution.integrate, Expr.sumR, Expr.productR, Region.fold, Positive.repeat, id_eq] <;>
    -- Exposing the atoms and casts can already make the scores identical.
    -- Test this before normalizing shared weights and their domain checks.
    first
    | rfl
    | norm_num [Binding.guardValue, Binding.memberValue, Binding.inputDomain,
      Functions.logR, Functions.sqrtR, Functions.expR, Value.add, Value.mul,
      Function2.apply, Functions.addN, Functions.mulN, Functions.addZ, Functions.mulZ,
      Functions.addQ, Functions.mulQ, Tensor.nilValue, Tensor.consValue, Tensor.pairValue,
      probeMassZero, and_some, or_some, Value.lt, Value.le, mask_some] <;> rfl)
 ))

def observeWith (d : Option (D α)) : Option ((α → Option ℝ) → Option ℝ) :=
  some fun g => massValue (weightValue (some g) d)

theorem normalized_of_linear {a b : Option (D α)} (z : ℝ)
    {rhs : Option ((α → Option ℝ) → Option ℝ)}
    (red : observeWith a = rhs) (hz : 0 < z)
    (mass : rhs.bind (· (fun _ => some 1)) = some z)
    (points : ∀ f : α → ℝ,
      Value.mul (some z⁻¹) (rhs.bind (· (fun x => some (f x)))) =
      b.bind (fun d => integrate d (fun x => some (f x)))) :
    Normalized a b := by
  subst rhs
  simp only [observeWith, Option.some_bind, mass_weight_test] at mass points
  refine ⟨z, hz, ?_, ?_⟩
  · cases a <;> exact mass
  · intro f
    cases a <;> exact points f

theorem raw_of_linear {a b : Option (D α)}
    {rhs : Option ((α → Option ℝ) → Option ℝ)}
    (red : observeWith a = rhs)
    (points : ∀ f : α → ℝ, rhs.bind (· (fun x => some (f x))) =
      b.bind (fun d => integrate d (fun x => some (f x)))) :
    TotalEq a b := by
  subst rhs
  simpa only [observeWith, Option.some_bind, mass_weight_test] using points

/-- When a marker carries a distribution, test its contents directly. This
requires a reduction for partial tests as well, since the inner mass or
moment may be undefined at arbitrary markers. -/
theorem mean_of_linear_bind {a : Option (D α)} (z : ℝ)
    {rhs : Option ((α → Option ℝ) → Option ℝ)}
    {k : α → Option (D β)} {score : β → ℝ} {value : ℝ}
    (red : observeWith a = rhs) (hz : 0 < z)
    (mass : rhs.bind (· (fun x => massValue (k x))) = some z)
    (moment : rhs.bind (· (fun x => (k x).bind (fun d => integrate d
        (fun y => some (score y))))) = some (z * value)) :
    ConditionalMean (bindValue a (some k)) score value := by
  subst rhs
  simp only [observeWith, Option.some_bind] at mass moment
  refine ⟨z, hz, (mass_bind_test a k).trans mass, ?_⟩
  rw [mass_weight_test] at moment
  cases a with
  | none => exact moment
  | some d => exact (integrate_bind d k (fun x => some (score x))).trans moment

macro "qsym_linear_bind_mean " z:term:arg h:term:arg : tactic => `(tactic| (
  refine mean_of_linear_bind $z $h (by norm_num) ?_ ?_
  · qsym_collect_pairing
  · qsym_collect_pairing
))

macro "qsym_linear_raw " h:term:arg : tactic => `(tactic| (
  refine raw_of_linear $h ?_
  intro f
  qsym_collect_pairing
))

macro "qsym_linear " z:term:arg h:term:arg : tactic => `(tactic| (
  refine normalized_of_linear $z $h (by norm_num) ?_ ?_
  · qsym_collect_pairing
  · intro f
    qsym_collect_pairing
))

end QSym.Distribution
