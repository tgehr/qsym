import QSym.Convolution

/-! A common positive factor can be canceled at a terminal normalization
by checking every total test against the original weighted tree. -/
namespace QSym.Distribution

theorem normalize_common {α : Type} {a b : Option (D α)} (z : ℝ) (positive : 0 < z)
    (mass : massValue a = some z)
    (pairing : ∀ f : α → ℝ, a.bind (fun d => integrate d (fun x => some (f x))) =
      Value.mul (some z) (b.bind fun d => integrate d (fun x => some (f x)))) :
    Normalized a b := by
  refine ⟨z, positive, mass, ?_⟩
  intro f
  have scale : ((scaleValue (some z⁻¹) a).bind fun d => integrate d (fun x => some (f x))) =
      Value.mul (some z⁻¹) (a.bind fun d => integrate d (fun x => some (f x))) := by
    cases a <;> rfl
  rw [scale, pairing]
  cases b.bind (fun d => integrate d (fun x => some (f x))) <;>
    simp [Value.mul, ← mul_assoc, positive.ne']

macro "qsym_eval_factor" : tactic => `(tactic| (
  simp only [Binding.Expr.evalDirect_eq, Convolution.eval_mul, Convolution.eval_add,
    Readable.addD, Readable.scaleD, Readable.scaleRatD, Readable.δ, Readable.zeroD,
    Readable.scalar, Readable.nat, Readable.int, Readable.real, Readable.rat, Readable.ratR,
    Readable.intR, Readable.natR, Readable.fracR, Readable.pair, Readable.vector,
    Readable.consV, Readable.nilV, Binding.Expr.eval, Expr.eval_productR, Expr.eval_sumR,
    Region.fold, Positive.repeat, Expr.eval]
  simp (disch := positivity) only [Functions.pi, Functions.sqrtR, Functions.expR,
    Functions.castQR, Functions.castNZ, Functions.castZQ, Function1.apply, Value.inv,
    Value.mul, Value.add, Option.bind_some, Option.some_bind, if_true, if_pos, if_neg]
))

macro "qsym_common " z:term:arg : tactic => `(tactic| (
  qsym_eval_factor
  refine normalize_common $z (by positivity) ?_ ?_
  · qsym_collect_pairing
  · intro f
    qsym_collect_pairing
))

macro "qsym_common_mean " z:term:arg : tactic => `(tactic| (
  qsym_eval_factor
  refine ⟨$z, by positivity, ?_, ?_⟩
  · qsym_collect_pairing
  · qsym_collect_pairing
))

end QSym.Distribution
