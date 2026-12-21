import QSym.CommonFactor
import QSym.RawObservation

/-! An outer score reduction applies to partial scores. An inner real
measure can therefore be tested directly, even when some measures outside
the support do not integrate the requested test. The change of real chart
is justified only for total tests on the final result. -/
namespace QSym.Distribution

theorem flat_linear {a : Option (D (D ℝ))}
    {rhs : Option ((D ℝ → Option ℝ) → Option ℝ)}
    (red : observeWith a = rhs) (f : ℝ → ℝ) :
    (GraphFibre.realBindValue a (some some)).bind
      (fun d => integrate d (fun y => some (f y))) =
    rhs.bind (· (fun d => integrate d (fun y => some (f y)))) := by
  subst rhs
  rw [GraphFibre.realBind_total]
  simp only [observeWith, Option.some_bind, mass_weight_test]
  cases a with
  | none => rfl
  | some d => exact integrate_bind d some (fun y => some (f y))

/-- For an ordinary bind the result carrier is unrestricted. The
    probe of the outer law may be partial away from its support. -/
theorem raw_flat_bind {α : Type} {a : Option (D (D α))} {b : Option (D α)}
    {rhs : Option ((D α → Option ℝ) → Option ℝ)}
    (red : observeWith a = rhs)
    (points : ∀ f : α → ℝ,
      rhs.bind (· (fun d => integrate d (fun y => some (f y)))) =
      b.bind (fun d => integrate d (fun x => some (f x)))) :
    TotalEq (bindValue a (some some)) b := by
  intro f
  rw [← points f, ← red]
  simp only [observeWith, Option.some_bind, mass_weight_test]
  cases a with
  | none => rfl
  | some d => exact integrate_bind d some (fun y => some (f y))

theorem raw_flat_linear {a : Option (D (D ℝ))} {b : Option (D ℝ)}
    {rhs : Option ((D ℝ → Option ℝ) → Option ℝ)}
    (red : observeWith a = rhs)
    (points : ∀ f : ℝ → ℝ,
      rhs.bind (· (fun d => integrate d (fun y => some (f y)))) =
      b.bind (fun d => integrate d (fun x => some (f x)))) :
    TotalEq (GraphFibre.realBindValue a (some some)) b :=
  fun f => (flat_linear red f).trans (points f)

theorem integral_flat_linear {a : Option (D (D ℝ))} {score : ℝ → ℝ} {v : ℝ}
    {rhs : Option ((D ℝ → Option ℝ) → Option ℝ)}
    (red : observeWith a = rhs)
    (moment : rhs.bind (· (fun d => integrate d (fun y => some (score y)))) = some v) :
    RawIntegral (GraphFibre.realBindValue a (some some)) score v :=
  (flat_linear red score).trans moment

theorem normalize_flat_linear {a : Option (D (D ℝ))} {b : Option (D ℝ)}
    {rhs : Option ((D ℝ → Option ℝ) → Option ℝ)}
    (red : observeWith a = rhs) (z : ℝ) (hz : 0 < z)
    (mass : rhs.bind (· (fun d => integrate d (fun _ => some 1))) = some z)
    (points : ∀ f : ℝ → ℝ,
      rhs.bind (· (fun d => integrate d (fun y => some (f y)))) =
      Value.mul (some z) (b.bind fun d => integrate d (fun x => some (f x)))) :
    Normalized (GraphFibre.realBindValue a (some some)) b :=
  normalize_common z hz ((flat_linear red (fun _ => 1)).trans mass)
    (fun f => (flat_linear red f).trans (points f))

macro "qsym_flat " z:term:arg h:term:arg : tactic => `(tactic| (
  refine normalize_flat_linear $h $z (by norm_num) ?_ ?_
  · qsym_collect_pairing
  · intro f
    qsym_collect_pairing
))

macro "qsym_flat_raw " h:term:arg : tactic => `(tactic| (
  refine raw_flat_linear $h ?_
  intro f
  qsym_collect_pairing
))

macro "qsym_flat_integral " h:term:arg : tactic => `(tactic| (
  refine integral_flat_linear $h ?_
  qsym_collect_pairing
))

end QSym.Distribution
