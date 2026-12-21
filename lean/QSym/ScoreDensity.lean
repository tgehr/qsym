import QSym.LinearObservation
import QSym.Nested
import QSym.DistributionMixture

/-! A density determined by a linear test at the current coordinate.
The scalar reductions must cancel all dependence on the second test value.
This statement is about a terminal observation. It does not license erasing
paths inside a bind, where a test may be partial. -/

noncomputable section
namespace QSym.Distribution

/-- Instantiate the residual integral with two arbitrary real scores, then
factor the first one out pointwise. Both the specialization and the
factorization are equalities of partial values, including at the boundary. -/
theorem scored_density {α : Type} {d : Option (D α)}
    {probe : Option ((α → Option ℝ) → Option ℝ)}
    (red : observeWith d = probe)
    (send : ℝ → α) (other : α) (weight : ℝ → Option ℝ)
    (row : Option (ℝ → Option (ℝ → Option (ℝ → Option ℝ))))
    (instantiate : ∀ f : α → ℝ,
      probe.bind (· (fun y => some (f y))) =
        massValue (weightValue (some fun x => do
          let g ← row
          let h ← g x
          let k ← h (f (send x))
          k (f other)) lebesgueValue))
    (linear : row = some fun x => some fun s => some fun _ =>
        Value.mul (weight x) (some s)) :
    ∀ f : α → ℝ, (d.bind fun a => integrate a (fun y => some (f y))) =
      ((weightValue (some weight) lebesgueValue).bind fun a =>
        integrate a (fun x => some (f (send x)))) := by
  intro f
  rw [← mass_weight_test]
  subst probe
  simp only [observeWith, Option.some_bind] at instantiate
  rw [instantiate f, linear]
  rw [← mass_weight_test, mass_two_weights]
  rfl

theorem scored_markers {d : Option (D (D ℝ))} {b : Option (D ℝ)}
    (linear : ∀ f : D ℝ → ℝ,
      (d.bind fun a => integrate a (fun y => some (f y))) =
      (b.bind fun a => integrate a (fun x => some (f (.dirac x))))) :
    TotalEq d (tagSuccess b) := by
  intro f
  rw [linear]
  cases b with
  | none => rfl
  | some b => exact (integrate_bind b (fun x => some (.dirac (.dirac x)))
        (fun y => some (f y))).symm

theorem normalize_scored {α : Type} {d b : Option (D α)} {z : ℝ}
    (hz : 0 < z) (hm : massValue b = some z) (eq : TotalEq d b) :
    Normalized d (scaleValue (some z⁻¹) b) := by
  refine ⟨z, hz, eq.mass.trans hm, fun f => ?_⟩
  rw [integrate_scaleValue, integrate_scaleValue, eq f]

theorem normalize_markers {d : Option (D (D ℝ))} {b : Option (D ℝ)} {z : ℝ}
    (hz : 0 < z) (hm : massValue b = some z) (eq : TotalEq d (tagSuccess b)) :
    Normalized d (tagSuccess (scaleValue (some z⁻¹) b)) := by
  unfold tagSuccess
  rw [bind_scaleValue]
  apply normalize_scored hz _ eq
  unfold tagSuccess
  rw [mass_bind_test, mass_weight_test]
  exact hm

/-- Move a proven nonzero divisor under a recovered density. The domain
of partial integrals must be preserved even for unbounded test scores. -/
private theorem under_weight {w : ℝ → Option ℝ} {z : ℝ} {q : Option ℝ}
    (hz : 0 < z) (hq : q = some z⁻¹) :
    TotalEq (scaleValue (some z⁻¹) (weightValue (some w) lebesgueValue))
      (weightValue (some fun x => Value.mul (w x) q) lebesgueValue) := by
  subst q
  intro f
  have weight_eq (g : ℝ → Option ℝ) : weightValue (some g) lebesgueValue = some (.density g some) := by
    simp [weightValue, weight, lebesgueValue, densityValue, Value.mul_one_left]
  rw [integrate_scaleValue, weight_eq, weight_eq]
  simp only [Option.some_bind, integrate]
  rw [← partialIntegral_scale_nonzero _ _ (inv_ne_zero hz.ne')]
  apply congrArg (partialIntegral MeasureTheory.volume)
  funext t
  cases w t <;> simp [Value.mul, mul_comm, mul_left_comm, mul_assoc]

theorem normalize_scored_weight {d : Option (D ℝ)} {w : ℝ → Option ℝ} {q : Option ℝ}
    (z : ℝ) (hz : 0 < z) (hq : q = some z⁻¹)
    (hm : massValue (weightValue (some w) lebesgueValue) = some z)
    (eq : TotalEq d (weightValue (some w) lebesgueValue)) :
    Normalized d (weightValue (some fun x => Value.mul (w x) q) lebesgueValue) := by
  obtain ⟨m, hp, ha, h⟩ := normalize_scored hz hm eq
  exact ⟨m, hp, ha, fun f => (h f).trans (under_weight hz hq f)⟩

theorem normalize_marked_weight {d : Option (D (D ℝ))} {w : ℝ → Option ℝ} {q : Option ℝ}
    (z : ℝ) (hz : 0 < z) (hq : q = some z⁻¹)
    (hm : massValue (weightValue (some w) lebesgueValue) = some z)
    (eq : TotalEq d (tagSuccess (weightValue (some w) lebesgueValue))) :
    Normalized d (tagSuccess (weightValue (some fun x => Value.mul (w x) q) lebesgueValue)) := by
  obtain ⟨m, hp, ha, h⟩ := normalize_markers hz hm eq
  refine ⟨m, hp, ha, fun f => (h f).trans ?_⟩
  have hit (b : Option (D ℝ)) :
      ((tagSuccess b).bind fun a => integrate a (fun x => some (f x))) =
      (b.bind fun a => integrate a (fun x => some (f (.dirac x)))) := by
    cases b with
    | none => rfl
    | some b => exact integrate_bind b (fun x => some (.dirac (.dirac x))) (fun y => some (f y))
  rw [hit, hit]
  exact under_weight hz hq (fun x => f (.dirac x))

end QSym.Distribution
