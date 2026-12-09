import QSym.Binding
import QSym.DistributionAcceptedRayBase
import QSym.DistributionGraphRange
import QSym.DistributionBindObservation

/-! Real charts whose accepted parameters form an open half-line. Rejection
skips the continuation at every other point, even where its test is missing.
The map `s ↦ b − exp s` covers just the accepted half-line. -/
noncomputable section
namespace QSym.Distribution
open MeasureTheory Set

namespace AcceptedRay

/-- The original checked bind may also return a different type or a
stochastic value. The accepted-ray chart is an interchangeable source for
all observations of that continuation, including partial ones. -/
theorem bind_test (b : ℝ) (w : ℝ → ℝ) (k : ℝ → Option (D α)) (h : α → Option ℝ) :
    (bind (chart b w) k).bind (fun d => integrate d h) =
      (bind (.density (fun y => some (w y)) some)
        (fun y => if y < b then k y else some .zero)).bind (fun d => integrate d h) := by
  rw [integrate_bind, integrate_bind, test]
  apply congrArg (partialIntegral volume)
  funext y
  by_cases hy : y < b
  · simp [hy]
  · simp [hy, integrate, Value.mul]

/-- The existing real-valued bind on the conditional source also reconstructs
these strict scalar tests. The rejected row precludes unrestricted
atom coordinates. Both remaining paths preserve strict tests. -/
theorem real_bind_test (b : ℝ) (w : ℝ → ℝ) (k : ℝ → Option (D ℝ)) (h : ℝ → Option ℝ) :
    (GraphFibre.realBind (.density (fun y => some (w y)) some)
      (fun y => if y < b then k y else some .zero)).bind (fun d => integrate d h) =
    (bind (chart b w) k).bind (fun d => integrate d h) := by
  rw [bind_test]
  apply GraphFibre.realIntegralRows_missing_test (r := b)
  simp [scaleValue,GraphFibre.atomRow]

/-- The pointwise density is the source coefficient on the open ray and
zero everywhere else. We can test the chart at the boundary while the
integrator never evaluates the continuation there. -/
theorem density (b : ℝ) (w : ℝ → ℝ) (y : ℝ) :
    densityAt (chart b w) y = some (if y < b then w y else 0) := by
  let f := coordinate b
  let v := fun s => some (Real.exp s * w (f s))
  let active := {s | v s ≠ some 0}
  have meas : Measurable f := measurable_const.sub Real.measurable_exp
  have inject : Function.Injective f := fun x z h => Real.exp_injective (by simpa [f,coordinate] using h)
  have obs := GraphFibre.activeObservation v f meas y
  rw [GraphFibre.coordinates_density] at obs
  refine obs.trans ?_
  change (GraphFibre.fibreOn active f y).bind (fun atoms => GraphFibre.observe atoms v) = _
  by_cases hy : y < b
  · rw [if_pos hy]
    let s := Real.log (b-y)
    have ex : Real.exp s = b-y := Real.exp_log (sub_pos.mpr hy)
    have root : f s = y := by simp [f,coordinate,ex]
    by_cases hw : w y = 0
    · have outside : y ∉ f '' active := by
        rintro ⟨x,hx,e⟩
        apply hx
        simp [v,e,hw]
      rw [GraphFibre.fibreOn_of_notMem_image outside,hw]
      rfl
    · have inside : s ∈ active := by
        simp [active,v,root,Real.exp_ne_zero,hw]
      have deriv : HasStrictDerivAt f (-Real.exp s) s := by
        simpa [f,coordinate] using (hasStrictDerivAt_const s b).sub (Real.hasStrictDerivAt_exp s)
      have fibre := GraphFibre.fibreOn_of_injOn inject.injOn inside deriv (neg_ne_zero.mpr (Real.exp_ne_zero s))
      rw [root] at fibre
      rw [fibre]
      simp [GraphFibre.observe,v,root,Value.mul,Value.add,abs_of_pos (Real.exp_pos _),Real.exp_ne_zero]
  · have outside : y ∉ f '' active := by
      rintro ⟨x,_,rfl⟩
      exact hy (sub_lt_self b (Real.exp_pos x))
    rw [GraphFibre.fibreOn_of_notMem_image outside, if_neg hy]
    rfl

end AcceptedRay
end QSym.Distribution

namespace QSym.Distribution.AcceptedRay
open GraphFibre

private theorem selected_density (rows : ℝ → D ℝ) (w : ℝ → Option ℝ)
    (b : ℝ) (p : ℝ → Option Bool) (hp : ∀ x, p x = Value.lt (some x) (some b))
    (ha : ∀ x < b, ∃ c, w x = some c ∧ atomRow (rows x) = some (c,x))
    (he : ∀ x, b ≤ x → EmptyRow (rows x)) (y : Option ℝ) :
    densityAtValue (some (realIntegralRows rows)) y = Value.mask (y.bind p) (y.bind w) := by
  have ray : IdentityRay rows b := by
    refine ⟨fun x hx => ?_,he⟩
    obtain ⟨c,_,hc⟩ := ha x hx
    simp [rowWeight,hc]
  rw [realIntegralRows_of_ray ray]
  cases y with
  | none => rfl
  | some y =>
    change densityAt (chart b (rowWeight rows)) y = Value.mask (p y) (w y)
    rw [density,hp]
    by_cases h : y < b
    · obtain ⟨c,hw,hc⟩ := ha y h
      simp [rowWeight,hc,h,Value.lt,Value.mask,hw]
    · simp [h,Value.lt,Value.mask]

/-- A conditional Dirac under a total source density visits just the accepted
ray. The endpoint and query may be supplied by the surrounding program. -/
theorem density_bind (w : ℝ → Option ℝ) (hw : ∀ x, Value.Defined (w x))
    {bound : Option ℝ} (hb : Value.Defined bound) (p : ℝ → Option Bool)
    (hp : ∀ x, p x = Value.lt (some x) bound) (y : Option ℝ) :
    densityAtValue (realBindValue (some (.density w some))
      (some fun x => Binding.conditionalValue (p x) (diracValue (some x)) zeroValue)) y =
      Value.mask (y.bind p) (y.bind w) := by
  obtain ⟨b,rfl⟩ := hb
  apply selected_density _ w b p hp _ _ y
  · intro x hx
    obtain ⟨c,hc⟩ := hw x
    exact ⟨c,hc,by simp [hp,Value.lt,hx,Binding.conditionalValue,diracValue,scaleValue,hc,atomRow]⟩
  · intro x hx
    obtain ⟨c,hc⟩ := hw x
    simpa [hp,Value.lt,not_lt.mpr hx,Binding.conditionalValue,zeroValue,scaleValue,hc] using
      EmptyRow.scale c EmptyRow.zero

theorem density_weighted_bind (w : ℝ → Option ℝ) (hw : ∀ x, Value.Defined (w x))
    {bound : Option ℝ} (hb : Value.Defined bound) (p : ℝ → Option Bool)
    (hp : ∀ x, p x = Value.lt (some x) bound) (y : Option ℝ) :
    densityAtValue (realBindValue (weightValue (some w) lebesgueValue)
      (some fun x => Binding.conditionalValue (p x) (diracValue (some x)) zeroValue)) y =
      Value.mask (y.bind p) (y.bind w) := by
  change densityAtValue (realBindValue (some (.density (fun x => Value.mul (some 1) (w x)) some)) _) _ = _
  simp only [Value.mul_one_left]
  exact density_bind w hw hb p hp y

theorem density_lebesgue_bind {bound : Option ℝ} (hb : Value.Defined bound) (p : ℝ → Option Bool)
    (hp : ∀ x, p x = Value.lt (some x) bound) (y : Option ℝ) :
    densityAtValue (realBindValue lebesgueValue
      (some fun x => Binding.conditionalValue (p x) (diracValue (some x)) zeroValue)) y =
      Value.mask (y.bind p) (some 1) := by
  cases y with
  | none => rfl
  | some y => exact density_bind (fun _ => some 1) (fun _ => ⟨1,rfl⟩) hb p hp (some y)

theorem density_integral {bound : Option ℝ} (hb : Value.Defined bound) (p : ℝ → Option Bool)
    (hp : ∀ x, p x = Value.lt (some x) bound) (y : Option ℝ) :
    densityAtValue (realIntegralValue
      (some fun x => Binding.conditionalValue (p x) (diracValue (some x)) zeroValue)) y =
      Value.mask (y.bind p) (some 1) := by
  obtain ⟨b,rfl⟩ := hb
  cases y with
  | none => rfl
  | some y =>
    refine selected_density _ (fun _ => some 1) b p hp ?_ ?_ (some y)
    · intro x hx
      exact ⟨1,rfl,by simp [hp, Value.lt, hx, Binding.conditionalValue, diracValue, atomRow]⟩
    · intro x hx
      simpa [hp, Value.lt, not_lt.mpr hx, Binding.conditionalValue, zeroValue] using EmptyRow.zero

/-- A missing cut makes its comparison missing at every incoming point,
including points with zero source coefficient. -/
private theorem invalid_rows (rows : ℝ → D ℝ) (h : ∀ x, rows x = .invalid) (y : ℝ) :
    densityAt (realIntegralRows rows) y = none := by
  rw [realIntegralRows_of_invalid (h 0)]
  change ite ((0:ℝ) = 0) (partialIntegral MeasureTheory.volume _) none = _
  rw [if_pos rfl]
  apply Option.eq_none_iff_forall_not_mem.mpr
  intro c hc
  have hd := ((partialIntegral_defined_iff ..).mp ⟨c,hc⟩).1 0
  simp [h,realFibre,RealDensityFibre.density,Value.Defined] at hd

theorem density_bind_at (w : ℝ → Option ℝ) (hw : ∀ x, Value.Defined (w x))
    (bound : Option ℝ) (p : ℝ → Option Bool) (hp : ∀ x, p x = Value.lt (some x) bound)
    (y : Option ℝ) :
    densityAtValue (realBindValue (some (.density w some))
      (some fun x => Binding.conditionalValue (p x) (diracValue (some x)) zeroValue)) y =
      Value.mask (y.bind p) (y.bind w) := by
  cases bound with
  | some b => exact density_bind w hw ⟨b,rfl⟩ p hp y
  | none =>
    cases y with
    | none => rfl
    | some y =>
      simp only [Option.some_bind, hp, Value.lt, Option.bind_none, Value.mask]
      apply invalid_rows
      intro x
      obtain ⟨c,hc⟩ := hw x
      simp [hp, Value.lt, hc, Binding.conditionalValue, scaleValue]

theorem density_weighted_bind_at (w : ℝ → Option ℝ) (hw : ∀ x, Value.Defined (w x))
    (bound : Option ℝ) (p : ℝ → Option Bool) (hp : ∀ x, p x = Value.lt (some x) bound)
    (y : Option ℝ) :
    densityAtValue (realBindValue (weightValue (some w) lebesgueValue)
      (some fun x => Binding.conditionalValue (p x) (diracValue (some x)) zeroValue)) y =
      Value.mask (y.bind p) (y.bind w) := by
  change densityAtValue (realBindValue (some (.density (fun x => Value.mul (some 1) (w x)) some)) _) _ = _
  simp only [Value.mul_one_left]
  exact density_bind_at w hw bound p hp y

theorem density_lebesgue_bind_at (bound : Option ℝ) (p : ℝ → Option Bool)
    (hp : ∀ x, p x = Value.lt (some x) bound) (y : Option ℝ) :
    densityAtValue (realBindValue lebesgueValue
      (some fun x => Binding.conditionalValue (p x) (diracValue (some x)) zeroValue)) y =
      Value.mask (y.bind p) (some 1) := by
  cases y with
  | none => rfl
  | some y => exact density_bind_at (fun _ => some 1) (fun _ => ⟨1,rfl⟩) bound p hp (some y)

theorem density_integral_at (bound : Option ℝ) (p : ℝ → Option Bool)
    (hp : ∀ x, p x = Value.lt (some x) bound) (y : Option ℝ) :
    densityAtValue (realIntegralValue
      (some fun x => Binding.conditionalValue (p x) (diracValue (some x)) zeroValue)) y =
      Value.mask (y.bind p) (some 1) := by
  cases bound with
  | some b => exact density_integral ⟨b,rfl⟩ p hp y
  | none =>
    cases y with
    | none => rfl
    | some y =>
      simp only [Option.some_bind, hp, Value.lt, Option.bind_none, Value.mask]
      apply invalid_rows
      intro x
      simp [hp, Value.lt, Binding.conditionalValue]
end QSym.Distribution.AcceptedRay
