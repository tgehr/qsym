import QSym.Plane
import QSym.GaussianAffine
import QSym.MixedConvolution
import QSym.UniformPartition

/-! Affine images of cells of a uniform and a Gaussian. Condition on the
output coordinate z, clip the uniform interval by the section of the
cell, then evaluate a one-dimensional primitive. The source map must be
total even at boundaries, which are ignored only inside real integrals. -/
noncomputable section
namespace QSym.Distribution.Mixed.Section
open Plane Set MeasureTheory Gaussian Convolution

variable {a b l u m v : ℝ} {s t : Set XY} {r : ℝ → XY}

structure Window (a b : ℝ) (r : ℝ → XY) (s : Set XY) (l u : ℝ) : Prop where
  ordered : l ≤ u
  inside : ∀ x, l < x → x < u → x ∈ Icc a b ∧ r x ∈ s
  outside : ∀ x, x ∈ Icc a b → r x ∈ s → l ≤ x ∧ x ≤ u

theorem whole (hab : a ≤ b) : Window a b r univ a b :=
  ⟨hab, fun _ h k => ⟨⟨h.le,k.le⟩,trivial⟩, fun _ h _ => h⟩

theorem upper (c : ℝ) (w : Window a b r s l u)
    (cut : ∀ x, (x < c → r x ∈ t) ∧ (r x ∈ t → x ≤ c)) :
    Window a b r (s ∩ t) l (min u (max l c)) := by
  refine ⟨le_min w.ordered (le_max_left ..), ?_, ?_⟩
  · intro x hx hy
    obtain ⟨hu,hc⟩ := lt_min_iff.mp hy
    obtain ⟨h,k⟩ := w.inside x hx hu
    exact ⟨h,k,(cut x).1 ((lt_max_iff.mp hc).resolve_left (not_lt.mpr hx.le))⟩
  · intro x hx hy
    obtain ⟨h,k⟩ := w.outside x hx hy.1
    exact ⟨h, le_min k (le_max_of_le_right ((cut x).2 hy.2))⟩

theorem lower (c : ℝ) (w : Window a b r s l u)
    (cut : ∀ x, (c < x → r x ∈ t) ∧ (r x ∈ t → c ≤ x)) :
    Window a b r (s ∩ t) (min u (max l c)) u := by
  refine ⟨min_le_left .., ?_, ?_⟩
  · intro x hx hy
    obtain ⟨hl,hc⟩ := max_lt_iff.mp ((min_lt_iff.mp hx).resolve_left (not_lt.mpr hy.le))
    obtain ⟨h,k⟩ := w.inside x hl hy
    exact ⟨h,k,(cut x).1 hc⟩
  · intro x hx hy
    obtain ⟨h,k⟩ := w.outside x hx hy.1
    exact ⟨min_le_of_right_le (max_le h ((cut x).2 hy.2)),k⟩

theorem unchanged (w : Window a b r s l u) (p : Prop) [Decidable p]
    (cut : ∀ x, r x ∈ t ↔ p) :
    Window a b r (s ∩ t) l (if p then u else l) := by
  split_ifs with h
  · exact ⟨w.ordered, fun x hx hy =>
      ⟨(w.inside x hx hy).1, (w.inside x hx hy).2, (cut x).mpr h⟩,
      fun x hx hy => w.outside x hx hy.1⟩
  · exact ⟨le_rfl, fun _ hx hy => (lt_asymm hx hy).elim,
      fun x _ hy => (h ((cut x).mp hy.2)).elim⟩

/-- Integrate on the actual section. The inequalities establishing a cut
can be strict or weak independently on each face. -/
theorem sectionIntegral (w : Window a b r s l u) (hs : MeasurableSet s)
    (hr : Measurable r) (g : ℝ → ℝ) :
    (∫ x, (r ⁻¹' s).indicator (fun y => Uniform.pdf a b y * g y) x) =
    (b-a)⁻¹ * ∫ x in l..u, g x := by
  have eq : (r ⁻¹' s).indicator (fun y => Uniform.pdf a b y * g y) =
      (Icc a b ∩ r ⁻¹' s).indicator (fun y => (b-a)⁻¹ * g y) := by
    funext y
    by_cases i : y ∈ Icc a b <;> by_cases j : r y ∈ s <;>
      simp only [Uniform.pdf, indicator, mem_inter_iff, mem_preimage, i, j] <;> simp
  rw [eq, integral_indicator (measurableSet_Icc.inter (hs.preimage hr)), integral_const_mul,
    intervalIntegral.integral_of_le w.ordered, ← integral_Icc_eq_integral_Ioc]
  congr 1
  apply setIntegral_congr_set
  filter_upwards [Ioo_ae_eq_Icc (a:=l) (b:=u) (μ:=volume)] with x hx
  apply propext
  exact ⟨fun h => w.outside x h.1 h.2, fun h => w.inside x (hx.symm ▸ h).1 (hx.symm ▸ h).2⟩

def slice (a b c d w : ℝ) (lo hi : ℝ → ℝ) (z : ℝ) :=
  (b-a)⁻¹ * if c = 0 then (hi z - lo z) * pdf d w z else
    c⁻¹ * (primitive 0 w (c * hi z + (d-z)) - primitive 0 w (c * lo z + (d-z)))

theorem primitive_slice (a b c d z : ℝ) {w : ℝ} (hw : 0 < w) (lo hi : ℝ → ℝ) :
    (b-a)⁻¹ * (∫ x in lo z..hi z, pdf (c*x+d) w z) = slice a b c d w lo hi z := by
  unfold slice
  split_ifs with h
  · simp [h, intervalIntegral.integral_const, smul_eq_mul]
  have eq (x : ℝ) : pdf (c*x+d) w z = pdf 0 w (c*x+(d-z)) := by
    unfold pdf
    rw [show z-(c*x+d) = -(c*x+(d-z)-0) by ring, neg_sq]
  simp_rw [eq]
  rw [intervalIntegral.integral_comp_mul_add (pdf 0 w) h, smul_eq_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hasDerivAt_primitive 0 hw x) (integrable 0 hw).intervalIntegrable]

/-- An affine coordinate change inside an arbitrary measurable cell. -/
theorem change (m h : ℝ) {v e : ℝ} (hv : 0 < v) (he : e ≠ 0) (f : ℝ → ℝ) :
    (∫ y, pdf m v y * f (e*y+h)) = ∫ z, pdf (e*m+h) (e^2*v) z * f z := by
  simp_rw [Affine.scaled_pdf m h hv he, mul_assoc]
  rw [integral_const_mul, Measure.integral_comp_mul_left
    (fun z => pdf (e*m+h) (e^2*v) (z+h) * f (z+h)), smul_eq_mul, abs_inv,
    ← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr he), one_mul]
  exact integral_add_right_eq_self (fun z => pdf (e*m+h) (e^2*v) z * f z) _

private def density (a b c d w : ℝ) (p : XY) :=
  Uniform.pdf a b p.1 * pdf (c*p.1+d) w p.2

private theorem finite (a b c d : ℝ) {w : ℝ} (hw : 0 < w) :
    Integrable (density a b c d w) (volume.prod volume) := by
  have meas : Measurable (density a b c d w) := by
    unfold density pdf
    exact ((Uniform.measurable a b).comp measurable_fst).mul (by fun_prop)
  refine (integrable_prod_iff meas.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · exact Filter.Eventually.of_forall fun x =>
      (integrable (c*x+d) hw).const_mul (Uniform.pdf a b x)
  refine (Uniform.integrable a b).norm.congr (Filter.Eventually.of_forall fun x => ?_)
  have nn (z : ℝ) : 0 ≤ pdf (c*x+d) w z := by unfold pdf; positivity
  simp only [density, norm_mul, Real.norm_eq_abs, abs_of_nonneg (nn _),
    integral_const_mul, integral _ hw, mul_one]

def inverse (c e h : ℝ) (p : XY) : XY := (p.1, (p.2-(c*p.1+h))/e)

variable {k : ℝ → ℝ → Option (D ℝ)}

theorem image (c e h : ℝ) (hv : 0 < v) (he : e ≠ 0) (hs : MeasurableSet s)
    {lo hi : ℝ → ℝ}
    (cuts : ∀ z, Window a b (fun x => inverse c e h (x,z)) s (lo z) (hi z))
    (hk : ∀ x y, (x,y) ∈ s → k x y = some (.dirac (e*y+(c*x+h)))) :
    Cell (Uniform.pdf a b) (pdf m v) k s
      (.density (fun z => some (slice a b c (e*m+h) (e^2*v) lo hi z)) some) := by
  let g : XY → ℝ := fun p => e*p.2+(c*p.1+h)
  have mg : Measurable g := by unfold g; fun_prop
  refine ⟨g, mg, hk, ?_⟩
  intro f hf hb
  have i : Integrable (s.indicator fun t => joint (Uniform.pdf a b) (pdf m v) t *
      f (g t)) (volume.prod volume) :=
    (test ((Uniform.integrable a b).mul_prod (integrable m hv)) mg hf hb).indicator hs
  refine ⟨by rw [Measure.volume_eq_prod]; exact i, ?_⟩
  let t := inverse c e h ⁻¹' s
  have mt : MeasurableSet t := hs.preimage (by unfold inverse; fun_prop)
  have hw : 0 < e^2*v := by positivity
  let j := t.indicator fun p => density a b c (e*m+h) (e^2*v) p * f p.2
  have ij : Integrable j (volume.prod volume) :=
    (test (finite a b c (e*m+h) hw) measurable_snd hf hb).indicator mt
  have row (x : ℝ) :
      (∫ y, s.indicator (fun p => joint (Uniform.pdf a b) (pdf m v) p * f (g p)) (x,y)) =
      ∫ z, j (x,z) := by
    let F := fun z => t.indicator (fun p => Uniform.pdf a b p.1 * f p.2) (x,z)
    refine Eq.trans ?_ ((change m (c*x+h) hv he F).trans ?_)
    · apply integral_congr_ae
      refine Filter.Eventually.of_forall fun y => ?_
      have inv : (x, e*y+(c*x+h)) ∈ t ↔ (x,y) ∈ s := by
        simp [t,inverse,he]
      by_cases hy : (x,y) ∈ s
      · simp only [F, indicator_of_mem hy,indicator_of_mem (inv.mpr hy),joint,g]
        ring
      · simp only [F, indicator_of_not_mem hy, indicator_of_not_mem (inv.not.mpr hy), mul_zero]
    · apply integral_congr_ae
      refine Filter.Eventually.of_forall fun z => ?_
      by_cases hz : (x,z) ∈ t <;> simp [j,F,hz,density] <;> ring
  have column (z : ℝ) :
      (∫ x, j (x,z)) = slice a b c (e*m+h) (e^2*v) lo hi z * f z := by
    rw [← primitive_slice _ _ _ _ _ hw, ← sectionIntegral (cuts z) hs
      (by unfold inverse; fun_prop), ← integral_mul_const]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      by_cases hx : inverse c e h (x,z) ∈ s <;> simp [j,t,density,hx]
  have ir := partial_of_integrable ij.integral_prod_right
  simp only [column] at ir
  rw [Measure.volume_eq_prod, integral_prod _ i]
  simp_rw [row]
  rw [← integral_prod _ ij, integral_prod_symm _ ij]
  simp_rw [column]
  exact ir


def Result (x y : Option (D ℝ)) := BoundedEq x y ∧ massValue x = some 1

theorem raw {x y : Option (D ℝ)} (h : Result x y) : BoundedEq x y := h.1

theorem normalized {x y : Option (D ℝ)} (h : Result x y) : BoundedNormalized x y := by
  refine ⟨1, one_pos, h.2, ?_⟩
  intro f hf hb
  rw [integrate_scaleValue, inv_one, Value.mul_one_left]
  exact h.1 f hf hb

open GraphFibre
variable {p q : ℝ → Option ℝ} {out : D ℝ}

theorem left (a b m v : ℝ) (hab : a < b) (hv : 0 < v)
    (hp : ∀ x, p x = some (Uniform.pdf a b x)) (hq : ∀ y, q y = some (pdf m v y))
    (h : Cell (Uniform.pdf a b) (pdf m v) k univ out) :
    Result (realBindValue (weightValue (some p) lebesgueValue) (some fun x =>
      realBindValue (weightValue (some q) lebesgueValue) (some (k x)))) (some out) := by
  rw [weight_law hp,weight_law hq]
  refine ⟨forward (Uniform.integrable ..) (integrable _ hv) h,
    Plane.mass (Uniform.mass_one hab) (mass_one _ hv) ?_⟩
  obtain ⟨g,_,hg,_⟩ := h
  exact fun x y => ⟨_, hg x y trivial⟩

theorem right (a b m v : ℝ) (hab : a < b) (hv : 0 < v)
    (hp : ∀ x, p x = some (Uniform.pdf a b x)) (hq : ∀ y, q y = some (pdf m v y))
    (h : Cell (Uniform.pdf a b) (pdf m v) (fun x y => k y x) univ out) :
    Result (realBindValue (weightValue (some q) lebesgueValue) (some fun y =>
      realBindValue (weightValue (some p) lebesgueValue) (some (k y)))) (some out) := by
  rw [weight_law hp,weight_law hq]
  refine ⟨backward (Uniform.integrable ..) (integrable _ hv) h,
    Plane.mass (mass_one _ hv) (Uniform.mass_one hab) ?_⟩
  obtain ⟨g,_,hg,_⟩ := h
  exact fun x y => ⟨_, hg y x trivial⟩

macro "qsym_section " a:term:max b:term:max m:term:max v:term:max : tactic => `(tactic| (
  qsym_uniform_eval
  first | apply normalized | apply raw
  first
  | refine left $a $b $m $v (by norm_num) (by norm_num) ?_ ?_ ?_
    · qsym_uniform_weight $a $b
    · intro x; qsym_gauss_weight
  | refine right $a $b $m $v (by norm_num) (by norm_num) ?_ ?_ ?_
    · qsym_uniform_weight $a $b
    · intro x; qsym_gauss_weight
))

macro "qsym_section_measurable" : tactic => `(tactic| (
  repeat' first
    | exact MeasurableSet.univ
    | apply MeasurableSet.inter
    | apply MeasurableSet.compl
    | (apply measurableSet_lt <;> fun_prop)
    | (apply measurableSet_le <;> fun_prop)
))

macro "qsym_section_cut" : tactic => `(tactic| (
  intro x
  norm_num [inverse, Set.mem_compl_iff]
  all_goals constructor <;> intro <;> linarith
))

macro "qsym_section_point" : tactic => `(tactic| (
  intro x y hx
  norm_num [Bool.cond_eq_ite, Binding.conditionalValue, Functions.castQR, Functions.castZQ,
    Functions.castNZ, Function1.apply, Value.lt, Value.le, Value.not, Value.nonzero, Value.mul] at hx ⊢
  all_goals try split_ifs
  all_goals first | ring1 | (simp <;> ring1) | (intros; linarith)
))

#qsym_check_axioms image
#qsym_check_axioms left
#qsym_check_axioms right

end QSym.Distribution.Mixed.Section
