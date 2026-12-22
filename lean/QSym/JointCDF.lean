import QSym.RampIntegral
import QSym.RawObservation

/-! Evaluate lower orthants of a constant planar density by vertical sections.
The section certificate checks its bounds against the actual reported support.
No independence assumption on the two output coordinates is needed. -/
noncomputable section
namespace QSym.Distribution.Orthant
open MeasureTheory Set JointAffine

def test (x y : ℝ) (u : V 2) : ℝ := if u 0 ≤ x ∧ u 1 ≤ y then 1 else 0

theorem measurable_test (x y : ℝ) : Measurable (test x y) :=
  Measurable.ite ((measurableSet_le (measurable_pi_apply 0) measurable_const).inter
    (measurableSet_le (measurable_pi_apply 1) measurable_const)) measurable_const measurable_const

theorem bounded_test (x y : ℝ) : ∃ C, ∀ u, ‖test x y u‖ ≤ C := by
  refine ⟨1, fun u => ?_⟩
  unfold test
  split <;> simp

variable {d : Option (D (V 2))} {p : V 2 → ℝ} {x y v : ℝ}

theorem conditional (h : JointRegionConditional d p)
    (ev : (∫ u, p u * test x y u) = v) : ConditionalMean d (test x y) v := by
  obtain ⟨z,hz,hm,h⟩ := h
  exact ⟨z,hz,hm,ev ▸ h _ (measurable_test x y) (bounded_test x y)⟩

theorem raw (h : JointRegionDensity 1 d p) (ev : (∫ u, p u * test x y u) = v) :
    RawIntegral d (test x y) v := by
  simpa only [ev,one_mul] using h _ (measurable_test x y) (bounded_test x y)

theorem unit (h : JointDensity d p) :
    JointRegionDensity 1 d p := by
  intro g mg bg
  simpa only [one_mul] using h.2 g mg bg

theorem normalized (h : JointDensity d p) (ev : (∫ u, p u * test x y u) = v) :
    ConditionalMean d (test x y) v :=
  conditional ⟨1,one_pos,h.1,unit h⟩ ev

def slice (s : Set (V 2)) (x y t : ℝ) : ℝ :=
  ∫ z : ℝ, s.indicator (test x y) ![t,z]

def Columns (s : Set (V 2)) (l r x y v : ℝ) : Prop :=
  IntervalIntegrable (slice s x y) volume l r ∧ (∫ t in l..r, slice s x y t) = v

variable {s : Set (V 2)} {l r : ℝ}

theorem join (m : ℝ) {a b : ℝ} (left : Columns s l m x y a) (right : Columns s m r x y b) :
    Columns s l r x y (a+b) :=
  ⟨left.1.trans right.1, by
    rw [← intervalIntegral.integral_add_adjacent_intervals left.1 right.1,left.2,right.2]⟩

private theorem height (a b : ℝ) (ab : a ≤ b) (y : ℝ) :
    max (min b y - a) 0 = max 0 (y-a) - max 0 (y-b) := by
  rcases le_total b y with h|h
  · rw [min_eq_left h, max_eq_left (by linarith : 0 ≤ b-a),
      max_eq_right (by linarith : 0 ≤ y-a), max_eq_right (by linarith : 0 ≤ y-b)]
    ring
  · rw [min_eq_right h, max_eq_left (by linarith : y-b ≤ 0), sub_zero, max_comm]

theorem band (a b c e : ℝ) (lr : l ≤ r)
    (section_eq : ∀ t ∈ Icc l r, ∀ z, ![t,z] ∈ s ↔ a+b*t ≤ z ∧ z ≤ c+e*t)
    (order : ∀ t ∈ Icc l r, a+b*t ≤ c+e*t) :
    Columns s l r x y (area l r a b x y - area l r c e x y) := by
  classical
  let f (u k t : ℝ) := max 0 (y - (u + k*t))
  let j := min r (max l x)
  have lj : l ≤ j := le_min lr (le_max_left _ _)
  have jr : j ≤ r := min_le_left _ _
  have agree : EqOn (slice s x y) ((Iic x).indicator (fun t => f a b t - f c e t)) (Icc l r) := by
    intro t ht
    by_cases tx : t ≤ x
    · rw [indicator_of_mem (show t ∈ Iic x from tx),slice]
      have he : (fun z : ℝ => s.indicator (test x y) ![t,z]) =
          (Icc (a+b*t) (min (c+e*t) y)).indicator (fun _ => (1:ℝ)) := by
        funext z
        simp only [indicator, section_eq t ht, mem_Icc, le_min_iff, test, Matrix.cons_val_zero,
          Matrix.cons_val_one, tx, true_and]
        split_ifs <;> first | rfl | tauto
      rw [he, integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc, smul_eq_mul,
          mul_one, height _ _ (order t ht)]
    · rw [indicator_of_not_mem (show t ∉ Iic x from tx)]
      simp [slice,indicator,test,tx]
  have ci : Continuous (fun t => f a b t - f c e t) := by unfold f; fun_prop
  have hi : IntegrableOn ((Iic x).indicator (fun t => f a b t - f c e t)) (Icc l r) :=
    ci.continuousOn.integrableOn_Icc.indicator measurableSet_Iic
  have hi' : IntegrableOn (slice s x y) (Icc l r) :=
    hi.congr_fun agree.symm measurableSet_Icc
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le lr).mpr hi', ?_⟩
  rw [intervalIntegral.integral_of_le lr, ← integral_Icc_eq_integral_Ioc,
    setIntegral_congr_fun measurableSet_Icc agree, integral_indicator measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic]
  by_cases h : l ≤ x
  · have seteq : Iic x ∩ Icc l r = Icc l j := by
      ext t
      simp [j,max_eq_right h,le_min_iff,and_assoc,and_comm,and_left_comm]
    rw [seteq,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le lj,
      intervalIntegral.integral_sub (show IntervalIntegrable (f a b) volume l j from
        (by unfold f; fun_prop : Continuous (f a b)).intervalIntegrable _ _)
        ((by unfold f; fun_prop : Continuous (f c e)).intervalIntegrable _ _)]
    exact congrArg₂ (· - ·) (ramp l r a b x y lr) (ramp l r c e x y lr)
  · have seteq : Iic x ∩ Icc l r = ∅ := by
      ext t; simp; intro hx hl; linarith
    rw [seteq,setIntegral_empty,← ramp l r a b x y lr,← ramp l r c e x y lr,
      max_eq_left (le_of_not_ge h),min_eq_right lr]
    simp

theorem sweep (l r m M : ℝ) {q w : ℝ} (lr : l ≤ r) (ms : MeasurableSet s)
    (bounds : ∀ t z, ![t,z] ∈ s → t ∈ Icc l r ∧ z ∈ Icc m M)
    (columns : Columns s l r x y w) :
    (∫ u, s.indicator (fun _ => q) u * test x y u) = q*w := by
  classical
  let g (p : ℝ × ℝ) := s.indicator (test x y) ![p.1,p.2]
  let rect := Icc (l,m) (r,M)
  have mg : Measurable g := ((measurable_test x y).indicator ms).comp
    (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.measurable
  have ig : Integrable g volume := by
    have ii : Integrable (rect.indicator (fun _ => (1:ℝ))) volume :=
      (integrable_indicator_iff measurableSet_Icc).mpr
        (integrableOn_const.mpr (Or.inr isCompact_Icc.measure_lt_top))
    apply ii.mono' mg.aestronglyMeasurable
    apply Filter.Eventually.of_forall
    rintro ⟨t,z⟩
    by_cases h : ![t,z] ∈ s
    · obtain ⟨⟨tl,tr⟩,⟨zm,zM⟩⟩ := bounds t z h
      have h' : (t,z) ∈ rect := ⟨⟨tl,zm⟩,⟨tr,zM⟩⟩
      simp only [g,indicator_of_mem h,indicator_of_mem h',test]
      split <;> simp
    · simp [g,h,indicator]; split <;> norm_num
  have eq : (fun u => s.indicator (fun _ => q) u * test x y u) =
      fun u => q * s.indicator (test x y) u := by
    funext u; by_cases h : u ∈ s <;> simp [h]
  rw [eq,integral_const_mul,← ((volume_preserving_finTwoArrow ℝ).symm _).integral_comp']
  change q * (∫ p, g p ∂(volume.prod volume)) = _
  rw [integral_prod _ ig]
  change q * (∫ t, slice s x y t) = _
  have outside (t : ℝ) (ht : t ∉ Icc l r) : slice s x y t = 0 := by
    have h (z : ℝ) : ![t,z] ∉ s := fun e => ht (bounds t z e).1
    simp [slice,indicator,h]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero outside, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le lr, columns.2]

end QSym.Distribution.Orthant

namespace QSym.Distribution.Orthant
macro "qsym_cdf_measurable" : tactic => `(tactic| (
  first
  | apply MeasurableSet.preimage measurableSet_Icc
    apply measurable_pi_lambda
    intro i
    fin_cases i <;> norm_num <;> fun_prop
  | qsym_region_set
))
macro "qsym_cdf_box" : tactic => `(tactic| (
  intro t z hz
  norm_num [Set.mem_Icc, Pi.le_def, Fin.forall_fin_succ] at hz ⊢
  repeat' apply And.intro
  all_goals linarith
))
macro "qsym_cdf_slice" : tactic => `(tactic| (
  intro t ht z
  norm_num [Set.mem_Icc, Pi.le_def, Fin.forall_fin_succ] at ht ⊢
  constructor <;> intro <;> repeat' apply And.intro
  all_goals linarith
))
macro "qsym_cdf_order" : tactic => `(tactic| (
  intro t ht
  norm_num [Set.mem_Icc] at ht ⊢ <;> linarith
))
end QSym.Distribution.Orthant
