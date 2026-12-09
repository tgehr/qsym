import QSym.DistributionGraphRange
import QSym.DistributionBindObservation
import QSym.IntegrationLaws

/-! Charts for restrictions of an identity source. Rejected parameters
return an already visited point with zero weight. Thus no test is required
at any rejected output, even when some accepted weights are also zero. -/
noncomputable section
namespace QSym.Distribution.OpenRestriction
open MeasureTheory Set Filter
open scoped Classical Topology

def coordinate (s : Set ℝ) (a x : ℝ) : ℝ := if x ∈ s then x else a

def anchored (s : Set ℝ) (a : ℝ) (w : ℝ → Option ℝ) : D ℝ :=
  .density (fun x => if x ∈ s then w x else some 0) (fun x => some (coordinate s a x))

private theorem missing {f : ℝ → Option ℝ} {x : ℝ} (hx : f x = none) :
    partialIntegral volume f = none := by
  apply Option.eq_none_iff_forall_not_mem.mpr
  intro v hv
  have hd := ((partialIntegral_defined_iff ..).mp ⟨v,hv⟩).1 x
  simp [hx,Value.Defined] at hd

theorem test {s : Set ℝ} {a : ℝ} (ha : a ∈ s) (w t : ℝ → Option ℝ) :
    integrate (anchored s a w) t =
      partialIntegral volume (fun x => if x ∈ s then Value.mul (w x) (t x) else some 0) := by
  change partialIntegral volume (fun x => Value.mul (if x ∈ s then w x else some 0) (t (coordinate s a x))) = _
  cases ht : t a with
  | none =>
    rw [missing (x := a) (by simp [ha,coordinate,ht]; cases w a <;> rfl),
        missing (x := a) (by simp [ha,ht]; cases w a <;> rfl)]
  | some v =>
    apply congrArg (partialIntegral volume)
    funext x
    by_cases hx : x ∈ s <;> simp [hx,coordinate,ht,Value.mul]

theorem density_at {s : Set ℝ} (hs : MeasurableSet s) (a : ℝ) (w : ℝ → Option ℝ) (y : ℝ)
    (neighborhood : y ∈ s → s ∈ 𝓝 y) :
    densityAt (anchored s a w) y = if y ∈ s then w y else some 0 := by
  let f := coordinate s a
  let v := fun x => if x ∈ s then w x else some 0
  let active : Set ℝ := {x | v x ≠ some 0}
  have inside {x} (hx : x ∈ active) : x ∈ s := by
    by_contra hn
    exact hx (if_neg hn)
  have fixed {x} (hx : x ∈ active) : f x = x := if_pos (inside hx)
  have inj : Set.InjOn f active := fun x hx z hz he => (fixed hx).symm.trans (he.trans (fixed hz))
  have meas : Measurable f := measurable_id.piecewise hs measurable_const
  have obs := GraphFibre.activeObservation v f meas y
  rw [GraphFibre.coordinates_density] at obs
  refine obs.trans ?_
  change (GraphFibre.fibreOn active f y).bind (fun atoms => GraphFibre.observe atoms v) = v y
  by_cases h : y ∈ active
  · have hd : HasStrictDerivAt f 1 y := (hasStrictDerivAt_id y).congr_of_eventuallyEq
      (Filter.mem_of_superset (neighborhood (inside h)) (fun _ hx => (if_pos hx).symm))
    have fibre := GraphFibre.fibreOn_of_injOn inj h hd one_ne_zero
    rw [fixed h] at fibre
    rw [fibre]
    cases hv : v y <;> simp [GraphFibre.observe,hv,Value.mul,Value.add]
  · have outside : y ∉ f '' active := by
      rintro ⟨x,hx,he⟩
      exact h (((fixed hx).symm.trans he) ▸ hx)
    rw [GraphFibre.fibreOn_of_notMem_image outside]
    exact (Classical.not_not.mp h).symm

/-- The empty accepted set has no visits. A nonempty set supplies the anchor
internally, so callers can present a predicate without choosing a witness. -/
def chart (s : Set ℝ) (w : ℝ → Option ℝ) : D ℝ :=
  if h : s.Nonempty then anchored s h.choose w else .zero

theorem chart_test (s : Set ℝ) (w t : ℝ → Option ℝ) :
    integrate (chart s w) t =
      partialIntegral volume (fun x => if x ∈ s then Value.mul (w x) (t x) else some 0) := by
  unfold chart
  split
  · rename_i h; exact test h.choose_spec w t
  · rename_i h
    obtain rfl := Set.not_nonempty_iff_eq_empty.mp h
    simp only [Set.mem_empty_iff_false, if_false]
    exact (partialIntegral_zero volume).symm

/-- At a point in the set, only a local neighborhood is needed. At a
point outside a Borel set the density is zero even on its boundary. -/
theorem chart_density_at {s : Set ℝ} (hs : MeasurableSet s) (w : ℝ → Option ℝ) (y : ℝ)
    (neighborhood : y ∈ s → s ∈ 𝓝 y) :
    densityAt (chart s w) y = if y ∈ s then w y else some 0 := by
  unfold chart
  split
  · exact density_at hs _ w y neighborhood
  · rename_i h
    obtain rfl := Set.not_nonempty_iff_eq_empty.mp h
    simp [densityAt,realFibre,RealDensityFibre.density]


theorem chart_density {s : Set ℝ} (hs : IsOpen s) (w : ℝ → Option ℝ) (y : ℝ) :
    densityAt (chart s w) y = if y ∈ s then w y else some 0 :=
  chart_density_at hs.measurableSet w y hs.mem_nhds

/-- Conditional retention commutes with an arbitrary partial stochastic
continuation under every strict test of its result. -/
theorem bind_test (s : Set ℝ) (w : ℝ → ℝ) (k : ℝ → Option (D α)) (h : α → Option ℝ) :
    (bind (chart s (fun x => some (w x))) k).bind (fun d => integrate d h) =
      (bind (.density (fun x => some (w x)) some)
        (fun x => if x ∈ s then k x else some .zero)).bind (fun d => integrate d h) := by
  rw [integrate_bind,integrate_bind,chart_test]
  apply congrArg (partialIntegral volume)
  funext x
  by_cases hx : x ∈ s <;> simp [hx,integrate,Value.mul]

end QSym.Distribution.OpenRestriction
