import QSym.DistributionAcceptedRay
import QSym.AxiomCheck

/-! Point observations of a real draw retained under a measurable filter.
No continuity of the weight is assumed. Where a retained point has nonzero
coefficient, the domain must contain a neighborhood of the query. -/
noncomputable section
namespace QSym.Distribution.GraphFibre
open MeasureTheory Set Filter Topology

namespace IdentityFilter
variable {rows : ℝ → D ℝ}

theorem density (h : IdentityFilter rows) (y : ℝ)
    (locality : rowWeight rows y ≠ 0 → ∀ᶠ x in 𝓝 y, x ∈ visits rows) :
    densityAt h.chart y = some (rowWeight rows y) := by
  classical
  let v := fun x => some (rowWeight rows x)
  let active := {x | v x ≠ some 0}
  have keep (x) (hx : x ∈ active) : h.project x = x := by
    apply h.inside
    by_contra hn
    exact hx (congrArg some (h.outside hn))
  have hi : InjOn h.project active := fun x hx z hz e => (keep x hx).symm.trans (e.trans (keep z hz))
  have hm : Measurable h.project := measurable_id.piecewise h.measurable measurable_const
  have obs := activeObservation v h.project hm y
  rw [coordinates_density] at obs
  refine obs.trans ?_
  change (fibreOn active h.project y).bind (fun atoms => observe atoms v) = _
  by_cases hw : rowWeight rows y = 0
  · have outside : y ∉ h.project '' active := by
      rintro ⟨x,hx,e⟩
      rw [keep x hx] at e
      subst x
      exact hx (congrArg some hw)
    rw [fibreOn_of_notMem_image outside,hw]
    rfl
  · have inside : y ∈ active := by simp [active,v,hw]
    have he : h.project =ᶠ[𝓝 y] id := (locality hw).mono fun _ hx => h.inside hx
    have hd : HasStrictDerivAt h.project 1 y := (hasStrictDerivAt_id y).congr_of_eventuallyEq he.symm
    have root := fibreOn_of_injOn hi inside hd one_ne_zero
    rw [keep y inside] at root
    rw [root]
    simp [observe, v, Value.mul, Value.add]

private theorem atom {d : D ℝ} {a : ℝ × ℝ} (ha : atomRow d = some a) (y : ℝ) :
    realFibre d y = ⟨if y = a.2 then a.1 else 0, some 0⟩ := by
  induction d generalizing a with
  | dirac x =>
    obtain rfl : (1,x) = a := Option.some.inj ha
    rfl
  | scale c d ih =>
    cases hd : atomRow d with
    | none => simp [atomRow,hd] at ha
    | some b =>
      obtain rfl : (c*b.1,b.2) = a := by simpa [atomRow,hd] using ha
      simp [realFibre,ih hd,RealDensityFibre.scale,Value.mul,mul_ite]
  | invalid | zero | add | density | integral | sum => simp [atomRow] at ha

private theorem empty {d : D ℝ} (hd : EmptyRow d) (y : ℝ) : realFibre d y = ⟨0,some 0⟩ := by
  induction hd with
  | zero => rfl
  | scale c h ih => simp [realFibre,ih,RealDensityFibre.scale,Value.mul]

/-- The ordered integral previously used for mixed rows can only have a
defined density where the retained signed charge vanishes. In particular,
all previously defined answers are preserved, including boundary zeros. -/
theorem refines (h : IdentityFilter rows) (y : ℝ) :
    Value.Refines (densityAt (.integral rows) y) (densityAt h.chart y) := by
  intro r hr
  change (if (0:ℝ) = 0 then partialIntegral volume (fun x => (realFibre (rows x) y).density)
    else none) = some r at hr
  rw [if_pos rfl] at hr
  have hd := ((partialIntegral_defined_iff _ _).mp ⟨_,hr⟩).1
  have zero (x : ℝ) : (realFibre (rows x) y).density = some 0 := by
    obtain ⟨z,hz⟩ := hd x
    by_cases hx : x ∈ visits rows
    · rw [atom (h.accepted x hx), RealDensityFibre.density] at hz ⊢
      split_ifs at hz ⊢ <;> simp_all
    · rw [empty (h.rejected x hx)]
      simp [RealDensityFibre.density]
  have hw : rowWeight rows y = 0 := by
    by_cases hy : y ∈ visits rows
    · have q := zero y
      simpa [atom (h.accepted y hy),RealDensityFibre.density] using q
    exact h.outside hy
  rw [h.density y (by simp [hw]), hw]
  rw [funext zero] at hr
  simpa [partialIntegral,Value.Defined] using hr

private theorem readRows (rows : ℝ → D ℝ) (y : ℝ) (hm : MeasurableSet (visits rows))
    (ha : ∀ x ∈ visits rows, atomRow (rows x) = some (rowWeight rows x,x))
    (he : ∀ x ∉ visits rows, EmptyRow (rows x))
    (hl : rowWeight rows y ≠ 0 → ∀ᶠ x in 𝓝 y, x ∈ visits rows) :
    densityAt (realIntegralRows rows) y = some (rowWeight rows y) := by
  classical
  by_cases total : ∀ x, x ∈ visits rows
  · rw [realIntegralRows_of_atoms rows _ id (fun x => ha x (total x)), coordinates_density]
    exact densityAt_density _ _
  unfold realIntegralRows
  change ¬ ∀ x, (atomRow (rows x)).isSome = true at total
  rw [if_neg total]
  split
  · rename_i ex
    rw [AcceptedRay.density]
    split
    · rfl
    · rename_i hn
      simp [rowWeight,(ex.choose_spec.rejected y (not_lt.mp hn)).atom]
  split
  · rename_i h
    exact h.density y hl
  · rename_i hn
    have zero (x) : EmptyRow (rows x) := he x (fun hx => hn ⟨⟨x,hx⟩,hm,ha,he⟩)
    change (if (0:ℝ) = 0 then partialIntegral volume (fun x => (realFibre (rows x) y).density)
      else none) = _
    simp [empty (zero _),RealDensityFibre.density,partialIntegral,Value.Defined,rowWeight,(zero y).atom]

open scoped Classical

/-- Evidence for a test, independent of both the source weight and the
continuation. Only a retained point needs a neighborhood. -/
def Gate (y : ℝ) (p : ℝ → Option Bool) : Prop :=
  ∃ s : Set ℝ, MeasurableSet s ∧ (y ∈ s → ∀ᶠ x in 𝓝 y, x ∈ s) ∧
    ∀ x, p x = some (if x ∈ s then true else false)

private theorem neq (q b : ℚ) (hn : decide (q = b) = false) : (q : ℝ) ≠ (b : ℝ) := by
  exact_mod_cast of_decide_eq_false hn

theorem lower (q b : ℚ) (hn : decide (q = b) = false)
    {c : Option ℝ} (hc : c = some (b : ℝ)) :
    Gate q (fun x => Value.le c (some x)) := by
  subst c
  exact ⟨Ici b, measurableSet_Ici, fun h => Filter.mem_of_superset
    (Ioi_mem_nhds (lt_of_le_of_ne h (neq q b hn).symm)) Ioi_subset_Ici_self,
    fun x => by simp [Value.le]⟩

theorem upper (q b : ℚ) (hn : decide (q = b) = false)
    {c : Option ℝ} (hc : c = some (b : ℝ)) :
    Gate q (fun x => Value.le (some x) c) := by
  subst c
  exact ⟨Iic b, measurableSet_Iic, fun h => Filter.mem_of_superset
    (Iio_mem_nhds (lt_of_le_of_ne h (neq q b hn))) Iio_subset_Iic_self,
    fun x => by simp [Value.le]⟩

theorem above (y : ℝ) {c : Option ℝ} (hc : Value.Defined c) :
    Gate y (fun x => Value.lt c (some x)) := by
  obtain ⟨b,rfl⟩ := hc
  exact ⟨Ioi b, measurableSet_Ioi, fun h => Ioi_mem_nhds h, fun x => by simp [Value.lt]⟩

theorem below (y : ℝ) {c : Option ℝ} (hc : Value.Defined c) :
    Gate y (fun x => Value.lt (some x) c) := by
  obtain ⟨b,rfl⟩ := hc
  exact ⟨Iio b, measurableSet_Iio, fun h => Iio_mem_nhds h, fun x => by simp [Value.lt]⟩

/-- Fold a sequence of tests without depending on the shape of the weight. -/
def Reads (y : ℝ) (k : ℝ → Option (D ℝ)) (w : ℝ → Option ℝ) (z : Option ℝ) : Prop :=
  ∃ s : Set ℝ, MeasurableSet s ∧ (y ∈ s → ∀ᶠ x in 𝓝 y, x ∈ s) ∧
    (∀ x, k x = some (if x ∈ s then .dirac x else .zero)) ∧
    z = if y ∈ s then w y else some 0

theorem take (w : ℝ → Option ℝ) {q : Option ℝ} {y : ℝ} (hq : q = some y) :
    Reads y (fun x => diracValue (some x)) w (q.bind w) :=
  ⟨univ,MeasurableSet.univ,fun _ => Eventually.of_forall (fun _ => mem_univ _),
    fun x => by simp [diracValue],by simp [hq]⟩

theorem keep {q : Option ℝ} {y : ℝ} (hq : q = some y) {p : ℝ → Option Bool}
    (hp : Gate y p) {k w z} (hk : Reads y k w z) :
    Reads y (fun x => Binding.conditionalValue (p x) (k x) zeroValue) w (Value.mask (q.bind p) z) := by
  obtain ⟨s,hs,ls,ps⟩ := hp
  obtain ⟨t,ht,lt,kt,rfl⟩ := hk
  refine ⟨s ∩ t, hs.inter ht, fun h => (ls h.1).and (lt h.2), ?_, ?_⟩
  · intro x
    by_cases h : x ∈ s <;> simp [ps,kt,h,Binding.conditionalValue,zeroValue]
  · by_cases h : y ∈ s <;> simp [hq,ps,h,Value.mask]

theorem weighted (w : ℝ → Option ℝ) (hw : ∀ x, Value.Defined (w x))
    {q : Option ℝ} {y : ℝ} (hq : q = some y) {k z} (h : Reads y k w z) :
    densityAtValue (realBindValue (weightValue (some w) lebesgueValue) (some k)) q = z := by
  subst q
  obtain ⟨s,hm,hl,hk,rfl⟩ := h
  change densityAtValue (realBindValue (some (.density (fun x => Value.mul (some 1) (w x)) some)) _) _ = _
  simp only [Value.mul_one_left]
  let rows := fun x => (scaleValue (w x) (k x)).getD .invalid
  have hv : visits rows = s := by
    ext x
    obtain ⟨c,hc⟩ := hw x
    by_cases h : x ∈ s <;> simp [visits,rows,hk,h,hc,scaleValue,atomRow]
  have ha (x) (hx : x ∈ visits rows) : atomRow (rows x) = some (rowWeight rows x,x) := by
    rw [hv] at hx
    obtain ⟨c,hc⟩ := hw x
    simp [rowWeight,rows,hc,hk,hx,scaleValue,atomRow]
  have he (x) (hx : x ∉ visits rows) : EmptyRow (rows x) := by
    rw [hv] at hx
    obtain ⟨c,hc⟩ := hw x
    simpa [rows,hc,hk,hx,scaleValue] using EmptyRow.scale c EmptyRow.zero
  change densityAt (realIntegralRows rows) y = _
  rw [readRows rows y (hv.symm ▸ hm) ha he]
  · obtain ⟨c,hc⟩ := hw y
    by_cases hy : y ∈ s <;> simp [rowWeight,rows,hc,hk,hy,scaleValue,atomRow]
  · intro hn
    rw [hv]
    exact hl (by
      by_contra hy
      exact hn (by simp [rowWeight,(he y (hv.symm ▸ hy)).atom]))

theorem unrestricted (w : ℝ → Option ℝ) (hw : ∀ x, Value.Defined (w x)) (q : Option ℝ) :
    densityAtValue (realBindValue (weightValue (some w) lebesgueValue)
      (some fun x => diracValue (some x))) q = q.bind w := by
  cases q with
  | none => rfl
  | some y => exact weighted w hw rfl (take w rfl)

end IdentityFilter
#qsym_check_axioms IdentityFilter.weighted
#qsym_check_axioms IdentityFilter.refines
#qsym_check_axioms IdentityFilter.density
end QSym.Distribution.GraphFibre
