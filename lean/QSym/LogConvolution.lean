import QSym.ImageDensity
import QSym.UniformPartition

/-! The sum of two independent log-uniform draws. The transport for each
coordinate and the convolution over their overlapping supports are separate.
Only the terminal observation requires a bounded measurable probe. -/
noncomputable section
namespace QSym.Distribution.LogConvolution
open MeasureTheory Set GraphFibre Convolution ImageDensity

def ray (a b w : ℝ) := (Icc a b).indicator (fun x => w⁻¹ / x)

theorem finite {a : ℝ} (ha : 0 < a) (b w : ℝ) : Integrable (ray a b w) := by
  apply (integrable_indicator_iff measurableSet_Icc).mpr
  exact (continuousOn_const.div continuousOn_id (fun _ h => (ha.trans_le h.1).ne')).integrableOn_Icc

theorem measurable (a b w : ℝ) : Measurable (ray a b w) := by
  apply Measurable.indicator _ measurableSet_Icc
  fun_prop

def density (a b c d w z : ℝ) :=
  if a+c < z ∧ z < b+d then
    (Real.log (min b (z-c) / max a (z-d)) + Real.log (min d (z-a) / max c (z-b))) / w / z
  else 0

private theorem primitive {l h z : ℝ} (hl : 0 < l) (lh : l ≤ h) (hz : h < z) (u v : ℝ) :
    (∫ x in l..h, u⁻¹ / x * (v⁻¹ / (z-x))) =
      (Real.log (h/l) + Real.log ((z-l)/(z-h))) / (u*v) / z := by
  have pos (x : ℝ) (hx : x ∈ uIcc l h) : 0 < x ∧ x < z := by
    rw [uIcc_of_le lh] at hx
    exact ⟨hl.trans_le hx.1, hx.2.trans_lt hz⟩
  have deriv (x : ℝ) (hx : x ∈ uIcc l h) :
      HasDerivAt (fun t => (Real.log t - Real.log (z-t)) / (u*v) / z)
        (u⁻¹ / x * (v⁻¹ / (z-x))) x := by
    obtain ⟨p,q⟩ := pos x hx
    have h₁ := p.ne'
    have h₂ := (sub_pos.mpr q).ne'
    have h₃ := (p.trans q).ne'
    apply ((((Real.hasDerivAt_log h₁).sub
      (((hasDerivAt_id' x).const_sub z).log h₂)).div_const (u*v)).div_const z).congr_deriv
    by_cases hu : u = 0
    · simp [hu]
    by_cases hv : v = 0
    · simp [hv]
    field_simp
    ring
  have cont : ContinuousOn (fun x => u⁻¹ / x * (v⁻¹ / (z-x))) (uIcc l h) :=
    (continuousOn_const.div continuousOn_id (fun x hx => (pos x hx).1.ne')).mul
      (continuousOn_const.div (continuousOn_const.sub continuousOn_id)
        (fun x hx => (sub_pos.mpr (pos x hx).2).ne'))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt deriv cont.intervalIntegrable,
    Real.log_div (hl.trans_le lh).ne' hl.ne',
    Real.log_div (sub_pos.mpr (lh.trans_lt hz)).ne' (sub_pos.mpr hz).ne']
  ring

theorem convolution {a b c d : ℝ} (ha : 0 < a) (hab : a < b) (hc : 0 < c) (hcd : c < d)
    (u v z : ℝ) :
    (∫ x, ray a b u x * ray c d v (z-x)) = density a b c d (u*v) z := by
  have product (x : ℝ) :
      ray a b u x * ray c d v (z-x) =
      (Icc (max a (z-d)) (min b (z-c))).indicator (fun x => u⁻¹ / x * (v⁻¹ / (z-x))) x := by
    have hx : x ∈ Icc (max a (z-d)) (min b (z-c)) ↔ x ∈ Icc a b ∧ z-x ∈ Icc c d := by
      simp only [mem_Icc, max_le_iff, le_min_iff]
      constructor <;> rintro ⟨⟨_,_⟩,⟨_,_⟩⟩ <;> exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
    by_cases h : x ∈ Icc a b <;> by_cases g : z-x ∈ Icc c d <;> simp [ray, indicator, hx, h, g]
  have overlap : max a (z-d) < min b (z-c) ↔ a+c < z ∧ z < b+d := by
    simp only [max_lt_iff,lt_min_iff,hab,true_and]
    constructor <;> rintro ⟨_,_⟩ <;> repeat' first | constructor | linarith
  simp_rw [product]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc, density]
  by_cases h : a+c < z ∧ z < b+d
  · have live := overlap.mpr h
    have l : z - max a (z-d) = min d (z-a) := by
      rcases le_total a (z-d) with t|t
      · rw [max_eq_right t, min_eq_left (by linarith)]; ring
      · rw [max_eq_left t, min_eq_right (by linarith)]
    have r : z - min b (z-c) = max c (z-b) := by
      rcases le_total b (z-c) with t|t
      · rw [min_eq_left t, max_eq_right (by linarith)]
      · rw [min_eq_right t, max_eq_left (by linarith)]; ring
    rw [if_pos h]
    rw [← intervalIntegral.integral_of_le live.le,
      primitive (lt_max_of_lt_left ha) live.le (lt_of_le_of_lt (min_le_right _ _) (sub_lt_self z hc)),
      l,r]
  · rw [if_neg h, Ioc_eq_empty (mt overlap.mp h), setIntegral_empty]

/-- The same signed change of variables works before a nonlinear map
or for a uniform coordinate used directly in the sum. -/
private theorem affineEdges {l h a b : ℝ} (m k : ℝ) (hlh : l < h) (hm : m ≠ 0)
    (ha : a = min (m*l+k) (m*h+k)) (hb : b = max (m*l+k) (m*h+k)) :
    (∀ x, x ∈ Icc l h ↔ m*x+k ∈ Icc a b) ∧ b-a = |m| * (h-l) := by
  have range (x : ℝ) : x ∈ Icc l h ↔ m*x+k ∈ Icc a b := by
    simp only [mem_Icc, ha, hb]
    rcases lt_or_gt_of_ne hm with neg|pos
    · have rev := add_le_add_left (mul_le_mul_of_nonpos_left hlh.le neg.le) k
      simp only [add_comm k] at rev
      have anti (s t : ℝ) : m*s ≤ m*t ↔ t ≤ s := by
        rw [← neg_le_neg_iff, ← neg_mul, ← neg_mul, mul_le_mul_iff_of_pos_left (neg_pos.mpr neg)]
      rw [min_eq_right rev, max_eq_left rev, add_le_add_iff_right, add_le_add_iff_right,
        anti, anti, and_comm]
    · have dir := add_le_add_left (mul_le_mul_of_nonneg_left hlh.le pos.le) k
      simp only [add_comm k] at dir
      rw [min_eq_left dir, max_eq_right dir, add_le_add_iff_right, add_le_add_iff_right,
        mul_le_mul_iff_of_pos_left pos, mul_le_mul_iff_of_pos_left pos]
  have width : b-a = |m| *(h-l) := by
    subst a b
    rcases lt_or_gt_of_ne hm with neg|pos
    · have rev := add_le_add_right (mul_le_mul_of_nonpos_left hlh.le neg.le) k
      rw [min_eq_right rev,max_eq_left rev,abs_of_neg neg]
      ring
    · have dir := add_le_add_right (mul_le_mul_of_nonneg_left hlh.le pos.le) k
      rw [min_eq_left dir,max_eq_right dir,abs_of_pos pos]
      ring
  exact ⟨range, width⟩

theorem linear {l h a b : ℝ} (m k : ℝ) (hlh : l < h) (hm : m ≠ 0)
    (ha : a = min (m*l+k) (m*h+k)) (hb : b = max (m*l+k) (m*h+k)) :
    Transport (Uniform.pdf l h) (fun x => m*x+k) (Uniform.pdf a b) := by
  obtain ⟨range, width⟩ := affineEdges m k hlh hm ha hb
  refine branch (d := fun _ => m) measurableSet_Icc measurableSet_Icc
    (fun _ _ _ _ eq => mul_left_cancel₀ hm (add_right_cancel eq))
    (fun x _ => (((hasDerivAt_id' x).const_mul m).add_const k).congr_deriv (by simp)) ?_
    (Filter.Eventually.of_forall (fun x hx => indicator_of_not_mem hx _))
    (fun y hy => indicator_of_not_mem hy _) ?_
  · ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (range x).mp hx
    · intro hy
      have eq : m*((y-k)/m)+k = y := by rw [mul_div_cancel₀ _ hm, sub_add_cancel]
      exact ⟨_, (range _).mpr (eq.symm ▸ hy), eq⟩
  · intro x hx
    simp only [Uniform.pdf, indicator_of_mem hx, indicator_of_mem ((range x).mp hx), width]
    have hn := (sub_pos.mpr hlh).ne'
    field_simp

/-- The input interval may run in either direction under the affine map. -/
theorem transport {l h a b : ℝ} (m k : ℝ) (hlh : l < h) (hm : m ≠ 0)
    (ha : a = min (m*l+k) (m*h+k)) (hb : b = max (m*l+k) (m*h+k)) :
    Transport (Uniform.pdf l h) (fun x => Real.exp (m*x+k))
      (ray (Real.exp a) (Real.exp b) (b-a)) := by
  obtain ⟨affine, width⟩ := affineEdges m k hlh hm ha hb
  have range (x : ℝ) : x ∈ Icc l h ↔ Real.exp (m*x+k) ∈ Icc (Real.exp a) (Real.exp b) := by
    simpa only [mem_Icc, Real.exp_le_exp] using affine x
  refine branch (d := fun x => Real.exp (m*x+k)*m) measurableSet_Icc measurableSet_Icc
    (fun x _ y _ eq => mul_left_cancel₀ hm (add_right_cancel (Real.exp_injective eq)))
    (fun x _ => (((hasDerivAt_id' x).const_mul m).add_const k).exp.congr_deriv (by simp)) ?_
    (Filter.Eventually.of_forall (fun x hx => indicator_of_not_mem hx _))
    (fun y hy => indicator_of_not_mem hy _) ?_
  · ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (range x).mp hx
    · intro hy
      let t := (Real.log y - k) / m
      have eq : Real.exp (m*t+k) = y := by
        unfold t
        rw [mul_div_cancel₀ _ hm, sub_add_cancel, Real.exp_log ((Real.exp_pos _).trans_le hy.1)]
      exact ⟨t,(range t).mpr (eq.symm ▸ hy),eq⟩
  · intro x hx
    simp only [ray, Uniform.pdf, indicator_of_mem hx, indicator_of_mem ((range x).mp hx),
      width, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hn := (sub_pos.mpr hlh).ne'
    field_simp
    ring

/-- A sampled coordinate followed by a total deterministic map. The map
may be explicit in the addition or already absorbed into the input law. -/
structure Coordinate (p : Option (D ℝ)) (g u : ℝ → ℝ) : Prop where
  test : ∀ t : ℝ → ℝ, (p.bind fun d => integrate d (fun x => some (t (g x)))) = pair u t
  unit : massValue (law u) = some 1

private theorem observe (p : Option (D ℝ)) (k : ℝ → Option (D ℝ)) (f : ℝ → ℝ) :
    ((realBindValue p (some k)).bind fun d => integrate d (fun x => some (f x))) =
      (p.bind fun d => integrate d (fun y => (k y).bind fun e => integrate e (fun x => some (f x)))) := by
  rw [realBind_total]
  cases p with
  | none => rfl
  | some d => exact integrate_bind d k _

theorem coordinate (l h m k : ℝ) {a b : ℝ} {p : ℝ → Option ℝ}
    (hlh : l < h) (hm : m ≠ 0)
    (ha : a = min (m*l+k) (m*h+k)) (hb : b = max (m*l+k) (m*h+k))
    (hp : ∀ x, p x = some (Uniform.pdf l h x)) :
    Coordinate (weightValue (some p) lebesgueValue) (fun x => Real.exp (m*x+k))
      (ray (Real.exp a) (Real.exp b) (b-a)) := by
  rw [weight_law hp]
  have tr := transport m k hlh hm ha hb
  exact ⟨tr,tr.unit (Uniform.mass_one hlh)⟩

theorem mapped {d : Option (D ℝ)} {u : ℝ → ℝ} {k : ℝ → Option (D ℝ)}
    (g : ℝ → ℝ) (h : Coordinate d g u) (hk : ∀ x, k x = some (.dirac (g x))) :
    Coordinate (realBindValue d (some k)) id u := by
  refine ⟨fun t => ?_, h.unit⟩
  simp_rw [observe, hk]
  exact h.test t

/-- Push each coordinate separately, keeping the evaluation order. The
inner integral always exists for a bounded test against an integrable
density, so it is a total test for the outer transport. -/
theorem independent {p q : Option (D ℝ)} {u v g j : ℝ → ℝ}
    (left : Coordinate p g u) (right : Coordinate q j v) (hv : Integrable v) :
    BoundedEq (realBindValue p (some fun x =>
      realBindValue q (some fun y => some (.dirac (g x + j y))))) (sumLaw u v) := by
  intro f hf hb
  let t := fun x => ∫ y, v y * f (x+y)
  have row (x : ℝ) : pair v (fun y => f (x+y)) = some (t x) := by
    obtain ⟨C,hC⟩ := hb
    exact partial_of_integrable (u := fun y => v y * f (x+y))
      ((hv.bdd_mul (hf.comp (measurable_const.add measurable_id)).aestronglyMeasurable
        ⟨C,fun y => hC (x+y)⟩).congr (Filter.Eventually.of_forall fun y => mul_comm _ _))
  have inner (x : ℝ) :
      ((realBindValue q (some fun y => some (.dirac (g x + j y)))).bind
        fun d => integrate d (fun z => some (f z))) = some (t (g x)) := by
    rw [observe]
    exact (right.test (fun y => f (g x+y))).trans (row (g x))
  rw [observe]
  simp_rw [inner]
  refine (left.test t).trans ?_
  unfold sumLaw
  simp_rw [applyLaw]
  change pair u t = partialIntegral volume (fun x =>
    Value.mul (some (u x)) (pair v (fun y => f (x+y))))
  simp_rw [row]
  rfl
def pdf (a b c d : ℝ) :=
  density (Real.exp a) (Real.exp b) (Real.exp c) (Real.exp d) ((b-a)*(d-c))

def Result (p q : Option (D ℝ)) := BoundedEq p q ∧ massValue p = some 1

theorem raw {p q : Option (D ℝ)} (h : Result p q) : BoundedEq p q := h.1

theorem normalized {p q : Option (D ℝ)} (h : Result p q) : BoundedNormalized p q := by
  refine ⟨1, one_pos, h.2, ?_⟩
  intro f hf hb
  rw [integrate_scaleValue, inv_one, Value.mul_one_left]
  exact h.1 f hf hb

theorem report (g j : ℝ → ℝ) {a b c d : ℝ}
    {p q : Option (D ℝ)} {t : ℝ → ℝ → Option (D ℝ)}
    (ab : a < b) (cd : c < d)
    (first : Coordinate p g (ray (Real.exp a) (Real.exp b) (b-a)))
    (second : Coordinate q j (ray (Real.exp c) (Real.exp d) (d-c)))
    (ht : ∀ x y, t x y = some (.dirac (g x + j y))) :
    Result (realBindValue p (some fun x =>
      realBindValue q (some (t x)))) (law (pdf a b c d)) := by
  rw [show t = _ from funext (fun x => funext (ht x))]
  have independence := independent first second (finite (Real.exp_pos _) _ _)
  have conv := sum_eq_of_convolution (finite (Real.exp_pos a) (Real.exp b) (b-a))
    (finite (Real.exp_pos c) (Real.exp d) (d-c)) (measurable ..) (measurable ..)
    (convolution (Real.exp_pos _) (Real.exp_lt_exp.mpr ab)
      (Real.exp_pos _) (Real.exp_lt_exp.mpr cd) (b-a) (d-c))
  exact ⟨fun f h₁ h₂ => (independence f h₁ h₂).trans (conv f h₁ h₂),
    independence.mass.trans (sum_mass_one first.unit second.unit)⟩

#qsym_check_axioms independent
#qsym_check_axioms convolution
#qsym_check_axioms report

end QSym.Distribution.LogConvolution
