import QSym.RefinementBase

namespace QSym
open Lean Meta Elab Tactic in
elab "qsym_discrete_goal" : tactic => withMainContext do
  for decl in ← getLCtx do
    if ← isProp decl.type then continue
    let t ← whnf decl.type
    let t ← if t.isAppOfArity ``Option 1 then whnf t.getAppArgs[0]! else pure t
    unless t.isConstOf ``Nat || t.isConstOf ``Int || t.isConstOf ``Bool do
      throwError "not a discrete scalar goal"

theorem log_power_le_iff (b n : ℕ) : b ^ Nat.log b n ≤ n ↔ n ≠ 0 := by
  by_cases hn : n = 0
  · simp [hn]
  · exact iff_of_true (Nat.pow_log_le_self b hn) hn

theorem log_power_gt_iff (b n : ℕ) : n < b ^ Nat.log b n ↔ n = 0 := by
  rw [← not_le,log_power_le_iff,not_not]

theorem div_upper (x y : ℕ) (h : y ≠ 0) : x < y * (x / y) + y := by
  rw [Nat.mul_comm]
  have hr := Nat.mod_lt x (Nat.pos_of_ne_zero h)
  rw [Nat.mod_eq_sub_div_mul] at hr
  omega

macro "qsym_discrete" : tactic => `(tactic| (
  qsym_discrete_goal
  classical
  simp_all [Value.Refines, Value.Defined, Function1.apply, Function2.apply,
    Functions.addN, Functions.mulN, Functions.subN, Functions.ltN, Functions.leN, Functions.nonzeroN,
    Functions.powNN, Functions.logN, Functions.divN, show Nat.div = (· / ·) by rfl,
    Functions.castNZ, Functions.addZ, Functions.mulZ, Functions.ltZ, Functions.leZ, Functions.nonzeroZ,
    Value.not, Value.or, Value.and]
  all_goals repeat' split at *
  all_goals try simp_all [Nat.pos_iff_ne_zero, Nat.div_div_eq_div_mul, Nat.div_self,
    Nat.mul_div_cancel_left, Nat.mul_div_cancel, log_power_le_iff, log_power_gt_iff,
    Nat.lt_pow_succ_log_self, Option.bind_none, Option.none_bind, Option.some_bind,
    Nat.mul_div_le, div_upper, fun x y h => (div_upper x y h).le]
  all_goals first | omega | ac_rfl
))
end QSym
