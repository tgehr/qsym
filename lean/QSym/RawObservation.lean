import QSym.LinearObservation
import QSym.Statistics

/-! Terminal queries before conditioning. These statements allow zero
evidence. The score integral is the unnormalized first moment. -/
namespace QSym.Distribution

theorem normalized_self_of_unit {a : Option (D α)}
    (h : massValue a = some 1) : Normalized a a := by
  refine ⟨1, by norm_num, h, ?_⟩
  intro f
  cases a with
  | none => rfl
  | some d =>
    change Value.mul (some (1:ℝ)⁻¹) (integrate d _) = integrate d _
    cases integrate d (fun x => some (f x)) <;> simp [Value.mul]

/-- Test the compact presentation for unit mass. Agreement of all total tests
transfers this mass back to the original measure, including any failure markers. -/
theorem TotalEq.normalized_of_mass_one {a b : Option (D α)} (pairing : TotalEq a b)
    (unit : massValue b = some 1) : Normalized a b := by
  obtain ⟨z, hz, mass, scaled⟩ := normalized_self_of_unit (pairing.mass.trans unit)
  exact ⟨z, hz, mass, fun f => (scaled f).trans (pairing f)⟩

-- The arbitrary-test probe is evaluated once. Only the displayed atoms are
-- inspected a second time, to check the mass of the entire presentation.
macro "qsym_test_probability " h:term:arg : tactic => `(tactic| (
  refine TotalEq.normalized_of_mass_one ?_ ?_
  · refine raw_of_linear $h ?_
    intro f
    conv_lhs => whnf
    conv_rhs => whnf
    apply congrArg Option.some <;> norm_num <;> ring!
  · conv_lhs => whnf
    apply congrArg Option.some <;> norm_num
))

-- Keep the general collector when some score is not exposed by
-- weak-head reduction, for example when values carry guards.
macro "qsym_linear_probability " h:term:arg : tactic => `(tactic| (
  first
  | solve | qsym_test_probability $h
  | -- A total test applied to a parameter expression may be hidden under
    -- environment lookup and strict arithmetic. Reduce just the probe.
    -- Leave the original equality intact for the guarded collector.
    solve
    | have expanded := $h
      conv_rhs at expanded =>
        simp only [Binding.Env.cons, Function2.apply, Functions.addN, Functions.mulN,
          Functions.subN, Functions.addZ, Functions.mulZ, Functions.addQ, Functions.mulQ,
          Functions.powNN, Functions.powZN, Functions.powQN, Functions.powRN,
          Option.some_bind, if_true]
      qsym_test_probability expanded
  | qsym_linear (1) $h
))

def RawIntegral (a : Option (D α)) (score : α → ℝ) (value : ℝ) : Prop :=
  (a.bind fun d => integrate d (fun x => some (score x))) = some value

def FailureMass (a : Option (D α)) (success : Option (D β)) (p : ℝ) : Prop :=
  ∃ z s : ℝ, massValue a = some z ∧ massValue success = some s ∧
    0 ≤ s ∧ s ≤ z ∧ p = z - s

theorem rawIntegral_of_mass {a : Option (D α)} {score : α → ℝ} {value : ℝ}
    (mass : massValue (weightValue (some fun x => some (score x)) a) = some value) :
    RawIntegral a score value := by
  rwa [mass_weight_test] at mass

theorem rawIntegral_of_linear {a : Option (D α)} {score : α → ℝ} {value : ℝ}
    {rhs : Option ((α → Option ℝ) → Option ℝ)} (red : observeWith a = rhs)
    (moment : rhs.bind (· (fun x => some (score x))) = some value) :
    RawIntegral a score value := by
  subst rhs
  exact rawIntegral_of_mass moment

theorem rawIntegral_of_linear_bind {a : Option (D α)}
    {rhs : Option ((α → Option ℝ) → Option ℝ)}
    {k : α → Option (D β)} {score : β → ℝ} {value : ℝ}
    (red : observeWith a = rhs)
    (moment : rhs.bind (· (fun x => (k x).bind (fun d => integrate d
        (fun y => some (score y))))) = some value) :
    RawIntegral (bindValue a (some k)) score value := by
  subst rhs
  simp only [observeWith, Option.some_bind, mass_weight_test] at moment
  cases a with
  | none => exact moment
  | some d => exact (integrate_bind d k (fun x => some (score x))).trans moment

macro "qsym_raw_integral " h:term:arg : tactic => `(tactic| (
  refine rawIntegral_of_linear $h ?_
  qsym_collect_pairing
))
macro "qsym_raw_bind_integral " h:term:arg : tactic => `(tactic| (
  refine rawIntegral_of_linear_bind $h ?_
  qsym_collect_pairing
))

end QSym.Distribution
