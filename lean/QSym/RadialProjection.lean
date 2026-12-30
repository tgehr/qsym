import QSym.GaussianPolar
import QSym.NullRows
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! An independent projection of a radial law. First change the arcsine
density to a uniform half turn. For a Rayleigh radius the projected
coordinate is Gaussian, with the same variance parameter. -/
noncomputable section
namespace QSym.Distribution.Gaussian.RadialProjection
open MeasureTheory Real Set Convolution

def arc (t : ℝ) := (Ioo (0 : ℝ) 1).indicator
    (fun u => (√u)⁻¹ * ((√(1-u))⁻¹ * π⁻¹)) t

def ray (v r : ℝ) := (Ioi (0 : ℝ)).indicator
    (fun x => 2*(2*v)⁻¹*x * exp (-(2*v)⁻¹ * x^2)) r

/-- Besides all bounded terminal tests, check the unbounded first moment. -/
def Probe (g : ℝ → ℝ) : Prop :=
  (Measurable g ∧ ∃ C, ∀ x, ‖g x‖ ≤ C) ∨ g = id

def turn (g : ℝ → ℝ) (m s : ℝ) :=
  π⁻¹ * ∫ θ in Ioo (0 : ℝ) π, g (s * cos θ + m)

private theorem arc_integral (m s : ℝ) {g : ℝ → ℝ} (hg : Probe g) :
    Integrable (fun t => arc t * g (s * (2*t-1) + m)) ∧
    (∫ t, arc t * g (s * (2*t-1) + m)) = turn g m s := by
  let T (θ : ℝ) := (1 + cos θ)/2
  let S := Ioo (0 : ℝ) π
  have im : T '' S = Ioo (0 : ℝ) 1 := by
    ext t
    constructor
    · rintro ⟨θ, h, rfl⟩
      have c : θ ∈ Icc (0:ℝ) π := Ioo_subset_Icc_self h
      have l := strictAntiOn_cos c (right_mem_Icc.mpr pi_pos.le) h.2
      have u := strictAntiOn_cos (left_mem_Icc.mpr pi_pos.le) c h.1
      simp only [T, mem_Ioo]
      rw [cos_pi] at l
      rw [cos_zero] at u
      constructor <;> linarith
    · rintro ⟨l,u⟩
      have a : -1 < 2*t-1 := by linarith
      have b : 2*t-1 < 1 := by linarith
      refine ⟨arccos (2*t-1), ⟨arccos_pos.mpr b, lt_of_le_of_ne (arccos_le_pi _) ?_⟩, ?_⟩
      · exact mt arccos_eq_pi.mp (not_le.mpr a)
      · unfold T
        rw [cos_arccos a.le b.le]
        ring
  have inj : InjOn T S := fun x hx y hy e =>
    strictAntiOn_cos.injOn (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy)
      (by unfold T at e; linarith)
  have der (θ : ℝ) (_ : θ ∈ S) : HasDerivWithinAt T (-sin θ/2) S θ :=
    (((hasDerivAt_cos θ).const_add 1).div_const 2).hasDerivWithinAt
  let F (t : ℝ) := (√t)⁻¹ * ((√(1-t))⁻¹ * π⁻¹) * g (s * (2*t-1) + m)
  have eq : (fun t => arc t * g (s * (2*t-1) + m)) = (Ioo (0:ℝ) 1).indicator F := by
    ext t
    simp [arc, F, indicator_mul_left]
  have he : EqOn (fun θ => |-sin θ/2| • F (T θ))
      (fun θ => π⁻¹ * g (s * cos θ + m)) S := by
    intro θ h
    have hs := sin_pos_of_pos_of_lt_pi h.1 h.2
    have live : (√(T θ)) * (√(1-T θ)) = sin θ/2 := by
      rw [← sqrt_mul (show 0 ≤ T θ by unfold T; linarith [neg_one_le_cos θ]),
        show T θ * (1-T θ) = (sin θ/2)^2 by unfold T; nlinarith [sin_sq_add_cos_sq θ],
        sqrt_sq (by positivity)]
    dsimp only [F]
    rw [smul_eq_mul, show 2*T θ-1 = cos θ by unfold T; ring, abs_div, abs_neg,
      abs_of_pos hs, abs_of_pos (by norm_num : (0:ℝ) < 2), ← mul_assoc (√(T θ))⁻¹,
      ← mul_inv, live, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have hi : IntegrableOn (fun θ => g (s * cos θ + m)) S := by
    rcases hg with ⟨hm,C,hC⟩ | rfl
    · have h : IntegrableOn (fun _ => (1:ℝ)) S := integrableOn_const.mpr (.inr measure_Ioo_lt_top)
      simpa using h.bdd_mul (hm.comp (show Measurable fun θ => s * cos θ + m from by fun_prop)).aestronglyMeasurable
        ⟨C,fun _ => hC _⟩
    · exact (show Continuous (fun θ => s * cos θ + m) from by fun_prop).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [eq, integrable_indicator_iff measurableSet_Ioo, integral_indicator measurableSet_Ioo, ← im,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo der inj,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo der inj,
    setIntegral_congr_fun measurableSet_Ioo he, integral_const_mul]
  exact ⟨IntegrableOn.congr_fun (hi.const_mul π⁻¹) he.symm measurableSet_Ioo, rfl⟩

private theorem turn_average (m s : ℝ) {g : ℝ → ℝ} (hg : Measurable g)
    (hb : ∃ C, ∀ x, ‖g x‖ ≤ C) :
    turn g m s = ∫ v in Ioo (0:ℝ) 1, g (s * cos ((1:ℤ) * (2*π) * v + 0) + m) := by
  let G (θ : ℝ) := g (s * cos θ + m)
  have mG : Measurable G := hg.comp (by fun_prop)
  have bG : ∃ C, ∀ x, ‖G x‖ ≤ C := hb.imp fun _ h _ => h _
  have hi (a b : ℝ) : IntervalIntegrable G volume a b := by
    rw [intervalIntegrable_iff]
    have k : IntegrableOn (fun _ => (1:ℝ)) (uIoc a b) :=
      integrableOn_const.mpr (.inr measure_Ioc_lt_top)
    simpa using k.bdd_mul mG.aestronglyMeasurable bG
  have cyc : Function.Periodic G (2*π) := fun x => by simp only [G, cos_periodic x]
  have reflect := intervalIntegral.integral_comp_neg (a := 0) (b := π) G
  simp only [G, cos_neg, neg_zero] at reflect
  rw [Polar.turns cyc mG bG (show (1:ℤ) ≠ 0 by decide) 0, turn,
    ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le pi_pos.le,
    ← intervalIntegral.integral_of_le (show -π ≤ π by linarith [pi_pos]),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (-π) 0) (hi 0 π)]
  unfold G
  rw [← reflect]
  ring

private theorem turn_id (m s : ℝ) : turn id m s = m := by
  rw [turn, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le pi_pos.le]
  simp only [id_eq]
  rw [intervalIntegral.integral_add
    ((continuous_const.mul continuous_cos).intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    integral_cos, sin_zero, sin_pi, intervalIntegral.integral_const, smul_eq_mul]
  field_simp

private theorem ray_integrable {v : ℝ} (hv : 0 < v) : Integrable (ray v) := by
  have h := (integrable_mul_exp_neg_mul_sq (show 0 < (2*v)⁻¹ by positivity)).const_mul (2*(2*v)⁻¹)
  simp only [← mul_assoc] at h
  exact (integrable_indicator_iff measurableSet_Ioi).mpr h.integrableOn

private theorem radial {v : ℝ} (hv : 0 < v) (f : ℝ → ℝ) :
    (∫ r, ray v r * f r) = ∫ u in Ioo (0:ℝ) 1, f (Polar.radius (2*v) u) := by
  rw [Polar.radial (by positivity)]
  simp only [ray, ← indicator_mul_left, integral_indicator measurableSet_Ioi]

private theorem projected {v : ℝ} (hv : 0 < v) (m s : ℝ) (hs : s ≠ 0)
    {g : ℝ → ℝ} (hg : Measurable g) (hb : ∃ C, ∀ x, ‖g x‖ ≤ C) :
    partialIntegral volume (fun r => some (ray v r * turn g m (s*r))) =
      Affine.expect m (s^2*v) (some ∘ g) := by
  let F (p : ℝ × ℝ) := s * p.1 + m
  have hm : Measurable (fun p => g (F p)) := hg.comp (show Measurable F by unfold F; fun_prop)
  have hb' : ∃ C, ∀ p, ‖g (F p)‖ ≤ C := hb.imp fun _ h _ => h _
  have c : 0 < 2*v := by positivity
  have hi : Integrable (fun r => ray v r * turn g m (s*r)) := by
    have hπ : IntegrableOn (fun _ => (1:ℝ)) (Ioo 0 π) := integrableOn_const.mpr (.inr measure_Ioo_lt_top)
    let H (p : ℝ × ℝ) := g (s*p.1 * cos p.2 + m)
    have mh : Measurable H := hg.comp (by fun_prop)
    have hi := (((ray_integrable hv).mul_const π⁻¹).mul_prod hπ).bdd_mul mh.aestronglyMeasurable
      (show ∃ C, ∀ p, ‖H p‖ ≤ C from hb.imp fun _ h _ => h _)
    have hh := (hi.congr (Filter.Eventually.of_forall fun p => mul_comm (H p) _)).integral_prod_left
    simpa only [H, turn, mul_one, integral_const_mul, mul_assoc] using hh
  rw [partial_of_integrable hi, radial hv (fun r => turn g m (s*r))]
  simp_rw [turn_average _ _ hg hb, mul_assoc s]
  change some (∫ u in Ioo (0:ℝ) 1, ∫ w in Ioo (0:ℝ) 1, g (F (Polar.sample (2*v) 1 0 u w))) = _
  rw [Polar.change c (show (1:ℤ) ≠ 0 by decide) 0 hm hb',
      ← Polar.gaussian_test c F g hm hb']
  have h := Polar.pair_test (integrable 0 hv) F g hm hb'
  rw [Polar.gaussian, mul_div_cancel_left₀ v (two_ne_zero : (2:ℝ) ≠ 0),h]
  simp only [F, integral_mul_const, Gaussian.integral 0 hv, one_mul]
  have hi' : Integrable (fun x => pdf 0 v x * g (s*x+m)) :=
    ((integrable 0 hv).bdd_mul (hg.comp (show Measurable fun x => s*x+m by fun_prop)).aestronglyMeasurable
      (hb.imp fun _ h _ => h _)).congr (Filter.Eventually.of_forall fun x => mul_comm _ _)
  rw [← partial_of_integrable hi']
  exact (Affine.change_axis 0 m hv hs (some ∘ g)).trans (by rw [mul_zero, zero_add])

/-- Compare observations only at terminal uses. Tests on the markers
themselves may be partial away from successful returns. -/
abbrev Law := Option (D (D ℝ))
def Reads (d : Law) (k : (ℝ → ℝ) → Option ℝ) : Prop :=
  ∀ (g : ℝ → ℝ), Probe g → ∀ f : D ℝ → Option ℝ, (∀ x, f (.dirac x) = some (g x)) →
    (d.bind fun a => integrate a f) = k g

theorem point {x : Option ℝ} {a : ℝ} (hx : x = some a) :
    Reads (diracValue (diracValue x)) (fun g => some (g a)) := by
  subst x
  exact fun _ _ _ h => h _

/-- Retain the test of the other branch even with a zero coefficient.
The summand can be erased only after proving it is defined. -/
theorem drop {a b : Law} {p : Option ℝ} {k : (ℝ → ℝ) → Option ℝ} {l : (ℝ → ℝ) → ℝ}
    (hp : p = some 0) (ha : Reads a k) (hb : Reads b (fun g => some (l g))) :
    Reads (addValue a (scaleValue p b)) k := by
  intro g hg f hf
  rw [integrate_addValue, integrate_scaleValue, hp, hb g hg f hf]
  change Value.add _ (some (0 * l g)) = _
  rw [zero_mul, Value.add_zero_right, ha g hg f hf]

theorem angle (m s : ℝ) {w : ℝ → Option ℝ} {k : ℝ → Law}
    (hw : ∀ t, w t = some (arc t))
    (hk : ∀ t, k t = some (.dirac (.dirac (s * (2*t-1) + m)))) :
    Reads (bindValue (weightValue (some w) lebesgueValue) (some k))
      (fun g => some (turn g m s)) := by
  intro g hg f hf
  rw [weight_law hw, MixtureObservation.bind_test]
  have pointwise (t : ℝ) :
      ((k t).bind fun b => integrate b f) = some (g (s * (2*t-1) + m)) := by
    rw [hk]; exact hf _
  simp_rw [pointwise]
  obtain ⟨hi, he⟩ := arc_integral m s hg
  exact (partial_of_integrable hi).trans (congrArg some he)

abbrev Model (d : Law) (m v : ℝ) := Reads d (fun g => Affine.expect m v (some ∘ g))

private theorem project_probe {v : ℝ} (hv : 0 < v) (m s : ℝ) (hs : s ≠ 0)
    {g : ℝ → ℝ} (hg : Probe g) :
    partialIntegral volume (fun r => some (ray v r * turn g m (s*r))) =
      Affine.expect m (s^2*v) (some ∘ g) := by
  rcases hg with ⟨hm,hb⟩ | rfl
  · exact projected hv m s hs hm hb
  · simp_rw [turn_id]
    have i := (ray_integrable hv).mul_const m
    rw [partial_of_integrable i, radial hv (fun _ => m), ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const,
        sub_zero, one_smul]
    exact (first_moment m (by positivity : 0 < s^2*v)).symm

theorem project (v m s z : ℝ) (hv : 0 < v) (hs : s ≠ 0) (hz : s^2*v = z)
    {w : ℝ → Option ℝ} {k : ℝ → Law}
    (hw : ∀ r, w r = some (ray v r))
    (hk : ∀ r, Reads (k r) (fun g => some (turn g m (s*r)))) :
    Model (bindValue (weightValue (some w) lebesgueValue) (some k)) m z := by
  subst z
  intro g hg f hf
  rw [weight_law hw, MixtureObservation.bind_test]
  simp_rw [fun r => hk r g hg f hf]
  change partialIntegral volume (fun r => some (ray v r * turn g m (s*r))) = _
  exact project_probe hv m s hs hg

/- The opposite order is also valid for the unbounded moment test.
Establish absolute integrability before interchanging integrations. -/
private theorem ray_linear {v : ℝ} (hv : 0 < v) :
    Integrable (fun r => ray v r * r) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 2) (s := 2) (b := (2*v)⁻¹)
    (by norm_num) (by norm_num) (by positivity)
  simp only [rpow_two] at h
  have i := (integrable_indicator_iff measurableSet_Ioi).mpr (h.const_mul (2*(2*v)⁻¹))
  refine i.congr (Filter.Eventually.of_forall fun t => ?_)
  by_cases ht : 0 < t
  · simp only [ray, indicator_of_mem (mem_Ioi.mpr ht)]
    ring
  · simp [ray, indicator_of_not_mem (show t ∉ Ioi (0:ℝ) from ht)]

def score (v m s : ℝ) (g : ℝ → ℝ) := ∫ r, ray v r * g (s*r+m)

theorem radius (v m s : ℝ) (hv : 0 < v) {w : ℝ → Option ℝ} {k : ℝ → Law}
    (hw : ∀ r, w r = some (ray v r))
    (hk : ∀ r, k r = some (.dirac (.dirac (s*r+m)))) :
    Reads (bindValue (weightValue (some w) lebesgueValue) (some k))
      (fun g => some (score v m s g)) := by
  intro g hg f hf
  rw [weight_law hw, MixtureObservation.bind_test]
  have pointwise (r : ℝ) :
      ((k r).bind fun b => integrate b f) = some (g (s*r+m)) := by
    rw [hk]; exact hf _
  simp_rw [pointwise]
  have hi : Integrable (fun r => ray v r * g (s*r+m)) := by
    rcases hg with ⟨hm,hb⟩ | rfl
    · exact ((ray_integrable hv).bdd_mul
        (hm.comp (show Measurable fun r => s*r+m by fun_prop)).aestronglyMeasurable
        (hb.imp fun _ h _ => h _)).congr (Filter.Eventually.of_forall fun _ => mul_comm _ _)
    · refine (((ray_linear hv).const_mul s).add ((ray_integrable hv).mul_const m)).congr
        (Filter.Eventually.of_forall fun r => ?_)
      simp only [id_eq, Pi.add_apply]
      ring
  exact partial_of_integrable hi

theorem project_reverse (v m s z : ℝ) (hv : 0 < v) (hs : s ≠ 0) (hz : s^2*v = z)
    {w : ℝ → Option ℝ} {k : ℝ → Law}
    (hw : ∀ t, w t = some (arc t))
    (hk : ∀ t, Reads (k t) (fun g => some (score v m (s*(2*t-1)) g))) :
    Model (bindValue (weightValue (some w) lebesgueValue) (some k)) m z := by
  subst z
  intro g hg f hf
  rw [weight_law hw, MixtureObservation.bind_test]
  simp_rw [fun t => hk t g hg f hf]
  change partialIntegral volume (fun t => some (arc t * score v m (s*(2*t-1)) g)) = _
  let F (t r : ℝ) := arc t * (ray v r * g (s*(2*t-1)*r+m))
  have ha : Integrable arc := by
    simpa using (arc_integral 1 0 (g := id) (Or.inr rfl)).1
  have hi : Integrable (Function.uncurry F) (volume.prod volume) := by
    rcases hg with ⟨hm,hb⟩ | rfl
    · let H (p : ℝ × ℝ) := g (s*(2*p.1-1)*p.2+m)
      have mh : Measurable H := hm.comp (by fun_prop)
      refine ((ha.mul_prod (ray_integrable hv)).bdd_mul mh.aestronglyMeasurable
        (hb.imp fun _ h _ => h _)).congr (Filter.Eventually.of_forall fun p => ?_)
      simp only [H, F, Function.uncurry]
      ring
    · have ia := (arc_integral 0 s (g := id) (Or.inr rfl)).1
      refine ((ia.mul_prod (ray_linear hv)).add ((ha.mul_prod (ray_integrable hv)).mul_const m)).congr
        (Filter.Eventually.of_forall fun p => ?_)
      simp only [F, Function.uncurry, id_eq, Pi.add_apply]
      ring
  have fw (t : ℝ) : (∫ r, F t r) = arc t * score v m (s*(2*t-1)) g := by
    unfold F
    rw [integral_const_mul]
    rfl
  have rev (r : ℝ) : (∫ t, F t r) = ray v r * turn g m (s*r) := by
    rw [← (arc_integral m (s*r) hg).2, ← integral_const_mul]
    congr 1
    ext t
    dsimp only [F]
    rw [show s*(2*t-1)*r = s*r*(2*t-1) by ring, mul_left_comm]
  have eq := integral_integral_swap (f := F) hi
  have ia := hi.integral_prod_left
  have ir := hi.integral_prod_right
  simp_rw [fw, rev] at eq
  simp only [Function.uncurry, fw] at ia
  simp only [Function.uncurry, rev] at ir
  rw [partial_of_integrable ia, eq, ← partial_of_integrable ir]
  exact project_probe hv m s hs hg

theorem report {d : Law} {m v : ℝ} (h : Model d m v) :
    MarkedBoundedEq d (withFailure (law (pdf m v)) 0) := fun f hf hb =>
  (h _ (Or.inl ⟨hf,hb⟩) (some ∘ f) fun _ => rfl).trans (Marks.with_failure_zero (law (pdf m v)) f).symm

theorem moment {d : Law} {m v : ℝ} (hv : 0 < v) (h : Model d m v) :
    RawIntegral (bindValue d (some some)) (fun x => x) m := by
  unfold RawIntegral
  rw [MixtureObservation.bind_test]
  exact (h id (Or.inr rfl) (fun b => integrate b fun x => some x) fun _ => rfl).trans (first_moment m hv)

theorem mean {d : Law} {m v : ℝ} (hv : 0 < v) (h : Model d m v) :
    ConditionalMean (bindValue d (some some)) (fun x => x) m := by
  refine ⟨1, one_pos, ?_, ?_⟩
  · unfold massValue
    rw [MixtureObservation.bind_test]
    exact (h (fun _ => 1) (Or.inl ⟨measurable_const, 1, by simp⟩)
      (fun b => integrate b fun _ => some 1) fun _ => rfl).trans (mass_one m hv)
  · rw [one_mul]
    exact moment hv h

theorem unit (m : ℝ) {v : ℝ} (hv : 0 < v) :
    massValue (withFailure (law (pdf m v)) 0) = some 1 :=
  Marks.mass.trans (mass_one m hv)

theorem arc_weight (t : ℝ) {p : Option Bool} {q : Option ℝ}
    (hp : p = some (decide (0 < t) && decide (t < 1)))
    (hq : 0 < t → 0 < 1-t → q = some ((√t)⁻¹ * ((√(1-t))⁻¹ * π⁻¹))) :
    Value.mask p q = some (arc t) := by
  rw [hp, ← Bool.decide_and]
  by_cases h : 0 < t ∧ t < 1
  · rw [decide_eq_true h, arc, indicator_of_mem (show t ∈ Ioo (0:ℝ) 1 from h)]
    exact hq h.1 (sub_pos.mpr h.2)
  · rw [decide_eq_false h, arc, indicator_of_not_mem (show t ∉ Ioo (0:ℝ) 1 from h)]
    rfl

theorem ray_weight (v r : ℝ) {p : Option Bool} {q : Option ℝ}
    (hp : p = some (decide (0 ≤ r)))
    (hq : q = some (2*(2*v)⁻¹*r * exp (-(2*v)⁻¹ * r^2))) :
    Value.mask p q = some (ray v r) := by
  subst p q
  rcases lt_trichotomy 0 r with h|h|h
  · rw [decide_eq_true h.le, ray, indicator_of_mem (mem_Ioi.mpr h)]; rfl
  · subst r; simp [ray, Value.mask]
  · rw [decide_eq_false (not_le.mpr h), ray, indicator_of_not_mem (show r ∉ Ioi (0:ℝ) from not_lt.mpr h.le)]; rfl

#qsym_check_axioms project
#qsym_check_axioms angle
#qsym_check_axioms project_reverse
#qsym_check_axioms radius
#qsym_check_axioms report
#qsym_check_axioms moment
#qsym_check_axioms mean
#qsym_check_axioms unit
end QSym.Distribution.Gaussian.RadialProjection
