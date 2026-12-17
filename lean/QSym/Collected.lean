import Mathlib.Tactic.Ring.Basic
import QSym.BindingEval
import QSym.Readable
import QSym.Region

/-!
Collecting equal atoms and discarding atoms of weight zero are operations on
terminal observations. A partial test inside a program can distinguish a
missing point from a point with zero weight. These laws therefore quantify
over total real-valued tests, and do not authorize rewriting inside a bind.
-/
namespace QSym.Distribution

-- Measured values in an observation, distinct from typed syntax in Readable.
scoped prefix:80 "δᵐ " => Presentation.dirac
scoped infixl:65 " +ᵐ " => Presentation.add
scoped infixr:70 " •ᵐ " => Presentation.scale

/-- The two presentations agree on every total real-valued test, including
whether its integral exists. In particular one may test any event indicator. -/
def TotalEq {α : Type} (a b : Option (D α)) : Prop :=
  ∀ f : α → ℝ, (a.bind fun d => integrate d (fun x => some (f x))) =
    (b.bind fun d => integrate d (fun x => some (f x)))

theorem TotalEq.mass {α : Type} {a b : Option (D α)} (h : TotalEq a b) :
    massValue a = massValue b := h (fun _ => 1)

/-- Package successful returns as point markers and failures as empty
markers. The omitted paths, if any, have zero outer mass. A normalized
observation of this law checks both reported quantities simultaneously. -/
def withFailure {α : Type} (success : Option (D α)) (failure : ℝ) : Option (D (D α)) :=
  addValue (bindValue success (some fun x => some (.dirac (.dirac x))))
    (some (.scale failure (.dirac .zero)))

/-- The reported distribution is the source conditioned on survival.
The certificate must establish both the mass and its strict positivity. -/
def Normalized {α : Type} (a b : Option (D α)) : Prop :=
  ∃ z : ℝ, 0 < z ∧ massValue a = some z ∧ TotalEq (scaleValue (some z⁻¹) a) b

theorem Normalized.mass_one {α : Type} {a b : Option (D α)} (h : Normalized a b) :
    massValue b = some 1 := by
  obtain ⟨z, hz, ha, hab⟩ := h
  rw [← hab.mass, mass_scaleValue, ha]
  simp [Value.mul, hz.ne']

/-- The value is the source integral of the score divided by the surviving
mass. The relation requires the mass to be defined and strictly positive. -/
def ConditionalMean {α : Type} (a : Option (D α)) (score : α → ℝ) (value : ℝ) : Prop :=
  ∃ z : ℝ, 0 < z ∧ massValue a = some z ∧
    (a.bind fun d => integrate d (fun x => some (score x))) = some (z * value)

/-- A checked normalized distribution may also be used to compute the
expectation of any total real-valued score. -/
theorem Normalized.mean {α : Type} {a b : Option (D α)} (h : Normalized a b)
    (score : α → ℝ) (value : ℝ)
    (computed : (b.bind fun d => integrate d (fun x => some (score x))) = some value) :
    ConditionalMean a score value := by
  obtain ⟨z, hz, ha, hab⟩ := h
  refine ⟨z, hz, ha, ?_⟩
  have scaled := (hab score).trans computed
  have step : ((scaleValue (some z⁻¹) a).bind fun d => integrate d (fun x => some (score x))) =
      Value.mul (some z⁻¹) (a.bind fun d => integrate d (fun x => some (score x))) := by
    cases a <;> rfl
  rw [step] at scaled
  generalize (a.bind fun d => integrate d (fun x => some (score x))) = moment at scaled ⊢
  cases moment with
  | none => contradiction
  | some m =>
    change some (z⁻¹ * m) = some value at scaled
    rw [← Option.some.inj scaled, ← mul_assoc, mul_inv_cancel₀ hz.ne', one_mul]

namespace Pairing
open Qq Lean Meta Mathlib.Tactic Ring

private abbrev Steps {α : Q(Type)} (s : Q(CommSemiring $α)) :=
  Lean.ExprMap (Σ x, Result (ExSum s) x)

/-- Memoize addition and multiplication during ring normalization. A shared
sublaw has the same integral at every occurrence, so we reuse its proof
for the current test. The cache never crosses a test or changes the law. -/
private partial def reduce {α : Q(Type)} (s : Q(CommSemiring $α)) (c : Ring.Cache s) (e : Q($α)) :
    StateT (Steps s) AtomM (Result (ExSum s) e) := do
  if let some ⟨_, r, v, h⟩ := (← get).get? e then
    return ⟨r, v, h⟩
  let ans : Result (ExSum s) e ← match e with
    | ~q($x + $y) => do
      let ⟨_, a, ha⟩ ← reduce s c x
      let ⟨_, b, hb⟩ ← reduce s c y
      let ⟨z, v, h⟩ ← evalAdd s a b
      let proof : Q($x + $y = $z) := q(Ring.add_congr $ha $hb $h)
      pure ⟨z, v, proof⟩
    | ~q($x * $y) => do
      let ⟨_, a, ha⟩ ← reduce s c x
      let ⟨_, b, hb⟩ ← reduce s c y
      let ⟨z, v, h⟩ ← evalMul s a b
      let proof : Q($x * $y = $z) := q(Ring.mul_congr $ha $hb $h)
      pure ⟨z, v, proof⟩
    | _ => do Ring.eval s c e
  modify (·.insert e ⟨e, ans⟩)
  return ans

private def prove (x y : Q(ℝ)) : AtomM Q($x = $y) := do
  let s ← synthInstanceQ q(CommSemiring ℝ)
  let c ← Ring.mkCache s
  let left ← (reduce s c x).run' {}
  let right ← (reduce s c y).run' {}
  unless left.val.eq right.val do failure
  mkEqTrans left.proof (← mkEqSymm right.proof)

open Lean.Elab.Tactic in
elab "qsym_pairing_ring" : tactic => liftMetaMAtMain fun g => do
  let some (α, x, y) := (← instantiateMVars (← g.getType)).eq? | failure
  unless ← isDefEq α q(ℝ) do failure
  g.assign (← AtomM.run .default (prove x y))

end Pairing

-- Literal casts use the partial-function interface. Establish their domains
-- before reduction, so a closed natural viewed as a real is also accepted.
macro "qsym_collect_casts" : tactic => `(tactic| (
  try simp only [Readable.vector, Readable.consV, Readable.nilV, Readable.pair,
    Binding.Expr.evalDirect_eq, Binding.Expr.eval, Expr.eval,
    Functions.castQR, Functions.castNZ, Functions.castZQ, Function1.apply,
    if_true, Option.bind_some, Option.some_bind]
))

-- For a finite tree of Diracs and zero measures, weak-head reduction exposes
-- the two integrals as 'some' of explicit polynomials in the test values.
-- ring! recognizes definitionally equal test arguments, e.g. the Fin.cases
-- of a vector literal and the corresponding ![...] in a terminal report.
macro "qsym_collect_pairing" : tactic => `(tactic| (
  first
  | rfl
  | (simp only [Readable.δ, Readable.nat, Readable.int, Readable.rat,
      Readable.real, Readable.ratR, Readable.bool, Readable.unit, Readable.zeroD,
      Readable.scaleRatD, Readable.addD, Readable.scaleD,
      Binding.Expr.evalDirect_eq, Binding.Expr.eval, Expr.eval,
      massValue, integrate, scaleValue, addValue, diracValue, zeroValue,
      Option.map_some', Option.pure_def, Option.bind_eq_bind, Option.some_bind,
      Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one,
      Value.add, Value.mul, Option.some.injEq]
     qsym_pairing_ring)
  -- A nonrational atom may contain partial elementary functions.
  -- Discharge their domains and expose both pairings, including the
  -- extra bind that injects success points into a checked answer.
  | (norm_num [Readable.δ, Readable.scalar, Expr.sumR, Expr.productR,
       Region.fold, Positive.repeat, Expr.eval, Function1.apply,
       Functions.logR, Functions.sqrtR, Functions.expR, Value.mul, Value.add,
       withFailure, bindValue, Distribution.bind, massValue, integrate,
       scaleValue, diracValue, addValue, zeroValue] <;> ring! <;> done)
  | (conv_lhs => whnf)
    (conv_rhs => whnf)
    apply congrArg Option.some <;> norm_num <;> ring!
))

/-- Prove a terminal collection, with the original unnormalized weights. -/
macro "qsym_collect" : tactic => `(tactic| (
  qsym_collect_casts
  intro f
  qsym_collect_pairing
))

/-- Prove a terminal collection normalized by the proposed total mass. -/
macro "qsym_normalize " z:term : tactic => `(tactic| (
  qsym_collect_casts
  refine ⟨$z, ?_, ?_, ?_⟩
  · norm_num
  · qsym_collect_pairing
  · intro f
    qsym_collect_pairing
))

/-- Check the unnormalized moment directly against the proposed mean and
strictly positive total mass. -/
macro "qsym_mean " z:term : tactic => `(tactic| (
  qsym_collect_casts
  refine ⟨$z, ?_, ?_, ?_⟩
  · norm_num
  · qsym_collect_pairing
  · qsym_collect_pairing
))

end QSym.Distribution
