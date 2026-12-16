import QSym.FilteredKernel

/-! A scalar probe for a conditioned point law. We measure how much each
row returns away from the proposed point. A null set of exceptional rows
does not change a total observation, but the integrand must be defined
even there. The signed source density need not itself be normalized. -/
noncomputable section
namespace QSym.Distribution
open MeasureTheory

def awayFrom (c y : ℝ) : Option ℝ :=
  Value.mask (Value.nonzero (Value.add (some y) (Value.mul (some (((-1) : ℤ) : ℝ)) (some c)))) (some (((1) : ℤ) : ℝ))

def outside (c : ℝ) (d : Option (D ℝ)) : Option ℝ :=
  massValue (weightValue (some (awayFrom c)) d)

def testValue (d : Option (D ℝ)) (f : ℝ → ℝ) : Option ℝ :=
  d.bind fun a => integrate a (fun y => some (f y))

structure PointRow (c : ℝ) (d : Option (D ℝ)) : Prop where
  total : ∀ f, Value.Defined (massValue d) → Value.Defined (testValue d f)
  nonneg : ∀ r, outside c d = some r → 0 ≤ r
  support : outside c d = some 0 → SupportedAt c d

namespace PointRow
variable {c : ℝ} {a b : Option (D ℝ)}

theorem missing : PointRow c none := by
  constructor
  · intro f h; exact h
  · intro r h; cases h
  · intro h; cases h

theorem reject : PointRow c zeroValue := by
  constructor
  · intro f _; exact ⟨0, rfl⟩
  · intro r h; change some (0 : ℝ) = some r at h; exact (Option.some.inj h).le
  · exact fun _ => SupportedAt.reject

theorem point (y : Option ℝ) : PointRow c (diracValue y) := by
  cases y with
  | none => exact missing
  | some y =>
    have e : outside c (diracValue (some y)) = some (if y = c then 0 else 1) := by
      rw [outside, mass_weight_test]
      change awayFrom c y = _
      by_cases h : y = c <;> simp [awayFrom, Value.mask, Value.add, Value.mul, Value.nonzero,
        ← sub_eq_add_neg, sub_eq_zero, h]
    constructor
    · exact fun f _ => ⟨f y, rfl⟩
    · intro r h; rw [e] at h; rw [← Option.some.inj h]; split <;> norm_num
    · intro h
      by_cases h' : y = c
      · subst y; exact SupportedAt.self c
      · simp [e, h'] at h

theorem branch (p : Option Bool) (ha : PointRow c a) (hb : PointRow c b) :
    PointRow c (Binding.conditionalValue p a b) := by
  cases p with
  | none => exact missing
  | some p => cases p; exact hb; exact ha

theorem add (ha : PointRow c a) (hb : PointRow c b) : PointRow c (addValue a b) := by
  have e : outside c (addValue a b) = Value.add (outside c a) (outside c b) := by
    simp only [outside, mass_weight_test, integrate_addValue]
  constructor
  · intro f h
    rw [massValue, integrate_addValue, Value.defined_add] at h
    rw [testValue, integrate_addValue, Value.defined_add]
    exact ⟨ha.total f h.1, hb.total f h.2⟩
  · intro r h
    rw [e] at h
    obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := (Value.defined_add ..).mp ⟨r,h⟩
    rw [hx,hy] at h
    exact (Option.some.inj h) ▸ add_nonneg (ha.nonneg x hx) (hb.nonneg y hy)
  · intro h
    rw [e] at h
    obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := (Value.defined_add ..).mp ⟨0,h⟩
    rw [hx,hy] at h
    have sum : x + y = 0 := Option.some.inj h
    obtain ⟨rfl,rfl⟩ := (add_eq_zero_iff_of_nonneg (ha.nonneg x hx) (hb.nonneg y hy)).mp sum
    exact SupportedAt.add (ha.support hx) (hb.support hy)

private theorem mass_ae (k : ℝ → Option (D ℝ)) (rows : ∀ x, PointRow c (k x))
    (h : massValue (weightValue (some fun x => outside c (k x)) lebesgueValue) = some 0) :
    ∀ᵐ x ∂volume, SupportedAt c (k x) := by
  rw [mass_weight_test] at h
  change partialIntegral volume (fun x => Value.mul (some 1) (outside c (k x))) = some 0 at h
  simp only [Value.mul_one_left] at h
  let g := fun x => outside c (k x)
  change partialIntegral volume g = some 0 at h
  obtain ⟨hd,hi⟩ := (partialIntegral_defined_iff volume g).mp ⟨0,h⟩
  have nn : 0 ≤ fun x => (g x).getD 0 := by
    intro x
    obtain ⟨v,hv⟩ := hd x
    simp only [hv, Option.getD_some, Pi.zero_apply]
    exact (rows x).nonneg _ hv
  rw [partialIntegral_valid volume g hd hi] at h
  filter_upwards [(integral_eq_zero_iff_of_nonneg nn hi).mp (Option.some.inj h)] with x hx
  obtain ⟨v,hv⟩ := hd x
  change (g x).getD 0 = 0 at hx
  simp only [hv, Option.getD_some] at hx
  exact (rows x).support (hv.trans (congrArg some hx))

theorem normalized (w : ℝ → Option ℝ) (k : ℝ → Option (D ℝ)) (c x : ℝ) (hc : x = c)
    (rows : ∀ x, PointRow c (k x))
    (null : massValue (weightValue (some fun t => outside x (k t)) lebesgueValue) = some 0)
    (pos : Value.lt (some (((0) : ℤ) : ℝ)) (massValue (GraphFibre.realBindValue
      (weightValue (some w) lebesgueValue) (some k))) = some true) :
    Normalized (GraphFibre.realBindValue (weightValue (some w) lebesgueValue) (some k))
      (some (.dirac c)) := by
  subst x
  rw [Int.cast_zero] at pos
  let d := GraphFibre.realBindValue (weightValue (some w) lebesgueValue) (some k)
  have observe (f : ℝ → ℝ) : testValue d f =
      partialIntegral volume (fun x => Value.mul (w x) (testValue (k x) f)) := by
    refine (GraphFibre.realBind_total _ _ f).trans ?_
    have hw : weightValue (some w) lebesgueValue = some (.density w some) := by
      simp [weightValue, weight, lebesgueValue, densityValue, Value.mul_one_left]
    rw [hw]
    exact integrate_bind (.density w some) k (fun x => some (f x))
  change Value.lt (some 0) (massValue d) = some true at pos
  cases hm : massValue d with
  | none => rw [hm] at pos; cases pos
  | some z =>
    rw [hm] at pos
    have hz : 0 < z := by simpa [Value.lt] using pos
    refine ⟨z,hz,hm,fun f => ?_⟩
    let m := fun x => Value.mul (w x) (massValue (k x))
    let g := fun x => Value.mul (w x) (testValue (k x) f)
    let r := fun x => Value.mul (some (f c)) (m x)
    have h : partialIntegral volume m = some z := (observe (fun _ => 1)).symm.trans hm
    have hr : partialIntegral volume r = some (f c * z) :=
      (partialIntegral_scale_defined volume (f c) m ⟨z,h⟩).trans (by rw [h]; rfl)
    have hd : ∀ x, Value.Defined (g x) := by
      intro x
      have hw := (Value.defined_mul ..).mp (((partialIntegral_defined_iff volume m).mp ⟨z,h⟩).1 x)
      exact (Value.defined_mul ..).mpr ⟨hw.1,(rows x).total f hw.2⟩
    have he : (fun x => (g x).getD 0) =ᵐ[volume] (fun x => (r x).getD 0) := by
      filter_upwards [mass_ae k rows null] with x hx
      have hf : testValue (k x) f = _ := hx f
      simp only [g,r,m,hf]
      cases w x <;> cases massValue (k x) <;> simp [Value.mul,mul_left_comm,mul_comm,mul_assoc]
    obtain ⟨rd,ri⟩ := (partialIntegral_defined_iff volume r).mp ⟨_,hr⟩
    have hg : partialIntegral volume g = some (f c * z) := by
      rw [partialIntegral_valid volume g hd ((integrable_congr he).mpr ri),integral_congr_ae he,
        ← partialIntegral_valid volume r rd ri,hr]
    rw [integrate_scaleValue]
    change Value.mul _ (testValue d f) = some (f c)
    rw [observe f,hg]
    simp [Value.mul, mul_left_comm, hz.ne']

end PointRow

/-- Recover the raw observation when the evidence has a symbolic
    expression. Evidence and the normalized law are proved separately. -/
theorem Normalized.recover {a b : Option (D α)} {m : Option ℝ}
    (hn : Normalized a b) (hm : massValue a = m) : TotalEq a (scaleValue m b) := by
  obtain ⟨z, hz, he, law⟩ := hn
  rw [← hm, he]
  intro f
  rw [integrate_scaleValue, ← law f, integrate_scaleValue]
  generalize a.bind (fun d => integrate d (fun x => some (f x))) = v
  cases v with
  | none => rfl
  | some v =>
    change some v = some (z * (z⁻¹ * v))
    rw [← mul_assoc, mul_inv_cancel₀ hz.ne', one_mul]

#qsym_check_axioms Normalized.recover

end QSym.Distribution
