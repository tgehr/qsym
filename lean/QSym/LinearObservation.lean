import QSym.Collected
import QSym.DistributionBindObservation

/-! A binding reduction of a function of an *arbitrary* test can determine
a whole finite distribution. Keep that reduction separate from any use of
the law in the interior of a larger expression. -/
noncomputable section
namespace QSym.Distribution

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
