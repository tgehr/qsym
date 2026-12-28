import QSym.UniformMellin
import QSym.DistributionSequentialModel

noncomputable section
namespace QSym.Distribution.Uniform.Mellin
open MeasureTheory Set

/-- The oriented primitive of a score anchored at zero works for both
signs of the slope, including intervals which cross the origin. -/
theorem affine_average {a b c d : ℝ} (hab : a < b) (hc : c ≠ 0)
    {f : ℝ → ℝ} (hf : Score f) :
    partialIntegral volume (fun x => some (Uniform.pdf a b x * f (c*x+d))) =
      some (((c*b+d) * average f (c*b+d) - (c*a+d) * average f (c*a+d)) /
        ((c*b+d)-(c*a+d))) := by
  have hi : Integrable (fun x => Uniform.pdf a b x * f (c*x+d)) := by
    rcases hf with ⟨hm,C,hC⟩ | ⟨k,rfl⟩
    · have hb : Bounded (fun x => f (c*x+d)) :=
        ⟨hm.comp (by fun_prop : Measurable (fun x => c*x+d)), C, fun _ => hC _⟩
      exact hb.pair (Uniform.integrable a b)
    let g : ℝ → ℝ := fun x => k*(c*x+d)
    change Integrable (fun x => Uniform.pdf a b x * g x)
    unfold Uniform.pdf
    simp_rw [← indicator_mul_left]
    exact (integrable_indicator_iff measurableSet_Icc).mpr (by
      apply Continuous.integrableOn_Icc
      unfold g
      fun_prop)
  have localInt (t : ℝ) : IntervalIntegrable f volume 0 t := by
    rcases hf with ⟨hm,C,hC⟩ | ⟨k,rfl⟩
    · have h : IntegrableOn (fun _ : ℝ => C) (uIcc 0 t) :=
        integrableOn_const.mpr (Or.inr measure_Icc_lt_top)
      exact intervalIntegrable_iff'.mpr
        (h.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall hC))
    exact (continuous_const.mul continuous_id).intervalIntegrable _ _
  have primitive (t : ℝ) : t * average f t = ∫ x in (0:ℝ)..t, f x := by
    by_cases h : t = 0
    · simp [h]
    rw [average, Uniform.pairing zero_le_one, intervalIntegral.integral_comp_mul_left f h,
      smul_eq_mul, sub_zero, inv_one, one_mul, mul_zero, mul_one, mul_inv_cancel_left₀ h]
  rw [Convolution.partial_of_integrable hi, Uniform.pairing hab.le,
    intervalIntegral.integral_comp_mul_left (fun x => f (x+d)) hc, smul_eq_mul,
    intervalIntegral.integral_comp_add_right f d, primitive, primitive,
    intervalIntegral.integral_interval_sub_left (localInt _) (localInt _),
    show (c*b+d)-(c*a+d) = c*(b-a) by ring, div_eq_mul_inv, mul_inv_rev]
  congr 1
  ring

#qsym_check_axioms affine_average

/-- Closing over a translated uniform only needs one endpoint of the
translated interval to be zero. The translation belongs to the use of
the draw, so it may be hidden by distribution or reassociation. -/
theorem bindShift (a b t s : ℝ) (m : ℕ) (c : ℝ)
    {k : ℝ → Option (D ℝ)} {z : ℝ}
    (hab : a < b) (hs : (a+t = 0 ∧ b+t = s) ∨ (a+t = s ∧ b+t = 0))
    (hz : c*s = z) (hk : ∀ x, Model (k x) m (c*(x+t))) :
    Model (GraphFibre.realBindValue (Convolution.law (Uniform.pdf a b)) (some k)) (1+m) z := by
  intro f hf
  subst z
  rw [Function.iterate_add_apply, ← scale_iterate, Convolution.applyLaw]
  simp_rw [fun x => hk x f hf]
  have h := affine_average (c := 1) (d := t) hab one_ne_zero ((hf.iterate m).scale c)
  simp only [one_mul] at h
  refine h.trans ?_
  have hn : s ≠ 0 := by rcases hs with h | h <;> linarith
  rcases hs with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
    rw [ha,hb] <;> simp [mul_div_cancel_left₀ _ hn]

#qsym_check_axioms bindShift

/-- Iterating the two endpoint evaluations avoids a separate change of
variables for each orthant. All factors can straddle zero. -/
def endpoints : List (ℝ × ℝ) → (ℝ → ℝ) → ℝ → ℝ
  | [], f, s => f s
  | (a,b)::ws, f, s => (b*endpoints ws f (s*b) - a*endpoints ws f (s*a))/(b-a)

theorem Score.endpoints {f : ℝ → ℝ} (hf : Score f) (ws : List (ℝ × ℝ)) :
    Score (Mellin.endpoints ws f) := by
  induction ws with
  | nil => exact hf
  | cons w ws ih =>
    obtain ⟨a,b⟩ := w
    rcases ih with ⟨hm,C,hC⟩ | ⟨c,h⟩
    · left
      refine ⟨?_, (‖b‖*C+‖a‖*C)/‖b-a‖,fun x => ?_⟩
      · change Measurable (fun s => (b*Mellin.endpoints ws f (s*b) -
          a*Mellin.endpoints ws f (s*a))/(b-a))
        fun_prop
      rw [Mellin.endpoints, norm_div]
      refine div_le_div_of_nonneg_right ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
      rw [norm_mul, norm_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _))
    · right
      refine ⟨(b*(c*b)-a*(c*a))/(b-a),?_⟩
      funext s
      rw [Mellin.endpoints, h]
      ring

theorem Score.pair {f : ℝ → ℝ} (hf : Score f) (s : ℝ) :
    Integrable (fun x => Uniform.pdf 0 1 x * f (s*x)) := by
  rcases hf with hb | ⟨k,rfl⟩
  · exact (hb.scale s).pair (Uniform.integrable 0 1)
  let g : ℝ → ℝ := fun x => k*(s*x)
  change Integrable (fun x => Uniform.pdf 0 1 x * g x)
  unfold Uniform.pdf
  simp_rw [← indicator_mul_left]
  exact (integrable_indicator_iff measurableSet_Icc).mpr (by
    apply Continuous.integrableOn_Icc
    unfold g
    fun_prop)

theorem average_endpoints {f : ℝ → ℝ} (hf : Score f) (ws : List (ℝ × ℝ)) (s : ℝ) :
    average (endpoints ws f) s = endpoints ws (average f) s := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨a,b⟩ := w
    rw [endpoints, ← ih, ← ih, average, average, average]
    have hi := (hf.endpoints ws).pair
    rw [←integral_const_mul, ←integral_const_mul,
      ←integral_sub ((hi (s*b)).const_mul b) ((hi (s*a)).const_mul a), ←integral_div]
    apply integral_congr_ae
    filter_upwards with x
    rw [endpoints, mul_right_comm s x b, mul_right_comm s x a]
    ring

def Box (d : Option (D ℝ)) (ws : List (ℝ × ℝ)) (s : ℝ) :=
  ∀ f, Score f → (d.bind fun m => integrate m (fun x => some (f x))) =
    some (endpoints ws (average^[ws.length] f) s)

theorem boxPoint {s x : ℝ} (h : x = s) : Box (some (.dirac x)) [] s := by
  subst s
  intro f hf
  rfl

theorem boxValue {d : Option (D ℝ)} {s : ℝ} (h : d = some (.dirac s)) : Box d [] s := by
  rw [h]
  exact boxPoint rfl

theorem boxBind (a b t : ℝ) {s u v : ℝ} {ws : List (ℝ × ℝ)}
    {p : ℝ → Option ℝ} {k : ℝ → Option (D ℝ)}
    (hab : a < b) (hu : a+t = u) (hv : b+t = v)
    (hp : ∀ x, p x = some (Uniform.pdf a b x))
    (hk : ∀ x, Box (k x) ws (s*(x+t))) :
    Box (GraphFibre.realBindValue (weightValue (some p) lebesgueValue) (some k))
      ((u,v)::ws) s := by
  subst u v
  intro f hf
  rw [Convolution.weight_law hp, Convolution.applyLaw]
  simp_rw [fun x => hk x f hf]
  have hg := hf.iterate ws.length
  have h := affine_average (c := 1) (d := t) hab one_ne_zero ((hg.endpoints ws).scale s)
  have scale (z : ℝ) : average (fun x => endpoints ws (average^[ws.length] f) (s*x)) z =
      endpoints ws (average (average^[ws.length] f)) (s*z) :=
    (scale_iterate _ 1 s z).trans (average_endpoints hg _ _)
  simp only [one_mul, scale] at h
  rw [List.length_cons, Function.iterate_succ_apply', endpoints]
  exact h

/-- Inclusion and exclusion over the endpoints. A zero vertex has
coefficient zero in its enclosing row and never needs an inverse. -/
def cornerLaw (n : ℕ) : List (ℝ × ℝ) → ℝ → Option (D ℝ)
  | [], s => if s = 0 then some (.dirac 0) else Convolution.law (density n s)
  | (a,b)::ws, s =>
    addValue (scaleValue (some (b/(b-a))) (cornerLaw n ws (s*b)))
      (scaleValue (some (-a/(b-a))) (cornerLaw n ws (s*a)))

def boxLaw (ws : List (ℝ × ℝ)) := cornerLaw (ws.length-1) ws

theorem observeCorners {f : ℝ → ℝ} (hf : Bounded f) (n : ℕ) (ws : List (ℝ × ℝ)) (s : ℝ) :
    ((cornerLaw n ws s).bind fun m => integrate m (fun x => some (f x))) =
    some (endpoints ws (average^[n+1] f) s) := by
  induction ws generalizing s with
  | nil =>
    rw [cornerLaw,endpoints]
    split
    · subst s
      have hz (g : ℝ → ℝ) : average g 0 = g 0 := by
        rw [average, Uniform.pairing zero_le_one]
        simp_rw [zero_mul]
        rw [intervalIntegral.integral_const]
        simp
      have hn (m : ℕ) : average^[m] f 0 = f 0 := by
        induction m with
        | zero => rfl
        | succ m ih => rw [Function.iterate_succ_apply',hz,ih]
      rw [hn]
      rfl
    · exact transport (by assumption) hf
  | cons w ws ih =>
    obtain ⟨a,b⟩ := w
    rw [cornerLaw, integrate_addValue, integrate_scaleValue, integrate_scaleValue, ih, ih,
      endpoints]
    simp only [Value.add,Value.mul]
    congr 1
    ring

def ProperBox (ws : List (ℝ × ℝ)) := ∀ w ∈ ws, w.1 < w.2

theorem properNil : ProperBox [] := by simp [ProperBox]

theorem properCons {a b : ℝ} {ws : List (ℝ × ℝ)} (h : a < b) (hs : ProperBox ws) :
    ProperBox ((a,b) :: ws) := by
  intro w hw
  rcases List.mem_cons.mp hw with rfl | ht
  · exact h
  · exact hs _ ht

theorem endpoints_one {ws : List (ℝ × ℝ)} (h : ProperBox ws) (s : ℝ) :
    endpoints ws (fun _ => 1) s = 1 := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨a,b⟩ := w
    have hv : a < b := h _ List.mem_cons_self
    have hw : ProperBox ws := fun z hz => h z (List.mem_cons_of_mem _ hz)
    rw [endpoints,ih hw,ih hw,mul_one,mul_one,div_self (sub_ne_zero.mpr hv.ne')]

theorem average_one (n : ℕ) : average^[n] (fun _ => 1) = fun _ => 1 := by
  apply Function.iterate_fixed
  funext x
  rw [average, Uniform.pairing zero_le_one, intervalIntegral.integral_const]
  simp

theorem boxMass {ws : List (ℝ × ℝ)} {s : ℝ} (hw : ProperBox ws) :
    massValue (boxLaw ws s) = some 1 := by
  rw [boxLaw,massValue,observeCorners ⟨measurable_const,‖(1:ℝ)‖, fun _ => le_rfl⟩,
      average_one,endpoints_one hw]

theorem boxReport (ws : List (ℝ × ℝ)) (s : ℝ) (hn : 0 < ws.length)
    {d : Option (D ℝ)} (h : Box d ws s) : BoundedEq d (boxLaw ws s) := by
  intro f hf hb
  rw [h _ (Or.inl ⟨hf,hb⟩),boxLaw,observeCorners ⟨hf,hb⟩,Nat.sub_add_cancel hn]

theorem endpoints_linear {ws : List (ℝ × ℝ)} (h : ProperBox ws) (s c : ℝ) :
    endpoints ws (fun x => c*x) s = c*s*(ws.map fun w => w.1+w.2).prod := by
  induction ws generalizing s with
  | nil => simp [endpoints]
  | cons w ws ih =>
    obtain ⟨a,b⟩ := w
    have hv : a < b := h _ List.mem_cons_self
    have hw : ProperBox ws := fun z hz => h z (List.mem_cons_of_mem _ hz)
    rw [endpoints,ih hw,ih hw,List.map_cons,List.prod_cons,div_eq_iff (sub_ne_zero.mpr hv.ne')]
    ring

theorem boxMean (ws : List (ℝ × ℝ)) (s : ℝ) (hw : ProperBox ws)
    {d : Option (D ℝ)} {r : ℝ} (hr : 1/2^ws.length*s*(ws.map fun w => w.1+w.2).prod = r)
    (h : Box d ws s) : ConditionalMean d (fun x => x) r := by
  have lin (m : ℕ) : average^[m] (fun x => x) = fun x => ((1:ℝ)/2^m)*x := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply',ih,linear]
      simp [pow_succ,div_eq_mul_inv,mul_comm]
  refine ⟨1,one_pos,?_,?_⟩
  · rw [massValue,h _ (Or.inl ⟨measurable_const,‖(1:ℝ)‖,fun _ => le_rfl⟩),
        average_one,endpoints_one hw]
  · rw [h _ (Or.inr ⟨1,by simp⟩),lin,endpoints_linear hw,hr]
    simp

#qsym_check_axioms boxBind
#qsym_check_axioms boxPoint
#qsym_check_axioms boxReport
#qsym_check_axioms boxMass
#qsym_check_axioms boxMean

end QSym.Distribution.Uniform.Mellin
