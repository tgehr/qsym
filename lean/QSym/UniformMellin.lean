import QSym.LogPowers
import QSym.DistributionBindObservation
import QSym.IntegrationAxisChange

/-! Multiplicative averaging preserves bounded measurable tests and
linear scores. This allows products from nested binds to be flattened
without assuming associativity of partial integrals on arbitrary tests. -/
noncomputable section
namespace QSym.Distribution.Uniform.Mellin
open MeasureTheory Set

def Bounded (f : ℝ → ℝ) : Prop :=
  Measurable f ∧ ∃ C, ∀ x, ‖f x‖ ≤ C

def Score (f : ℝ → ℝ) : Prop := Bounded f ∨ ∃ c, f = fun x => c*x

theorem Bounded.scale {f : ℝ → ℝ} (hf : Bounded f) (a : ℝ) :
    Bounded (fun x => f (a*x)) := by
  obtain ⟨hm,C,hC⟩ := hf
  exact ⟨hm.comp (measurable_const.mul measurable_id),C,fun _ => hC _⟩

theorem Score.scale {f : ℝ → ℝ} (hf : Score f) (a : ℝ) :
    Score (fun x => f (a*x)) := by
  rcases hf with hb | ⟨c,rfl⟩
  · exact Or.inl (hb.scale a)
  · exact Or.inr ⟨c*a, by simp [mul_assoc]⟩

theorem Bounded.pair {f p : ℝ → ℝ} (hf : Bounded f) (hp : Integrable p) :
    Integrable (fun x => p x * f x) :=
  (hp.bdd_mul hf.1.aestronglyMeasurable hf.2).congr
    (Filter.Eventually.of_forall fun _ => mul_comm _ _)

theorem Bounded.average {f : ℝ → ℝ} (hf : Bounded f) : Bounded (Mellin.average f) := by
  let h (t x : ℝ) := Uniform.pdf 0 1 x * f (t*x)
  have hi (t : ℝ) : Integrable (h t) := (hf.scale t).pair (Uniform.integrable 0 1)
  have hh : Measurable (Function.uncurry h) :=
    ((Uniform.measurable 0 1).comp measurable_snd).mul (hf.1.comp (measurable_fst.mul measurable_snd))
  obtain ⟨C,hC⟩ := hf.2
  refine ⟨hh.stronglyMeasurable.integral_prod_right.measurable,
     ∫ x, ‖Uniform.pdf 0 1 x‖ * C, fun t => ?_⟩
  refine (norm_integral_le_integral_norm (h t)).trans (integral_mono (hi t).norm
    ((Uniform.integrable 0 1).norm.mul_const C) (fun x => ?_))
  simp only [h, norm_mul]
  exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)

theorem linear (c : ℝ) :
    average (fun x => c*x) = fun x => (c/2)*x := by
  funext t
  rw [average, Uniform.pairing zero_le_one, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_id]
  ring

theorem Score.iterate {f : ℝ → ℝ} (hf : Score f) (n : ℕ) : Score (average^[n] f) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | ⟨c,hc⟩
    · exact Or.inl h.average
    · rw [hc,linear]; exact Or.inr ⟨_,rfl⟩

theorem scale_iterate (f : ℝ → ℝ) (n : ℕ) (c y : ℝ) :
    average^[n] (fun x => f (c*x)) y = average^[n] f (c*y) := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', average, average]
    simp_rw [ih, mul_assoc]

def Model (d : Option (D ℝ)) (n : ℕ) (s : ℝ) :=
  ∀ f, Score f → (d.bind fun m => integrate m (fun x => some (f x))) =
    some (average^[n] f s)

theorem point {s x : ℝ} (h : x = s) : Model (some (.dirac x)) 0 s := by
  subst s
  intro f hf
  rfl

theorem bind (n m : ℕ) (s c : ℝ) {d : Option (D ℝ)} {k : ℝ → Option (D ℝ)}
    {t : ℝ} (ht : c*s = t)
    (hd : Model d n s) (hk : ∀ x, Model (k x) m (c*x)) :
    Model (GraphFibre.realBindValue d (some k)) (n+m) t := by
  intro f hf
  subst t
  rw [Function.iterate_add_apply, ← scale_iterate]
  refine Eq.trans ?_ (hd _ ((hf.iterate m).scale c))
  rw [GraphFibre.realBind_total]
  cases d with
  | none => rfl
  | some d =>
    rw [show bindValue (some d) (some k) = Distribution.bind d k from rfl, integrate_bind]
    simp_rw [fun y => hk y f hf]
    rfl

theorem draw (a b : ℝ) {s : ℝ} {p : ℝ → Option ℝ}
    (hp : ∀ x, p x = some (Uniform.pdf a b x))
    (hs : (a = 0 ∧ b = s ∧ 0 < s) ∨ (a = s ∧ b = 0 ∧ s < 0)) :
    Model (weightValue (some p) lebesgueValue) 1 s := by
  rw [Convolution.weight_law hp]
  intro f hf
  have hi : Integrable (fun x => Uniform.pdf a b x * f x) := by
    rcases hf with hb | ⟨c,rfl⟩
    · exact hb.pair (Uniform.integrable _ _)
    unfold Uniform.pdf
    simp_rw [← indicator_mul_left]
    exact (integrable_indicator_iff measurableSet_Icc).mpr (by
      apply Continuous.integrableOn_Icc
      fun_prop)
  change partialIntegral volume (fun x => some (Uniform.pdf a b x * f x)) =
    some (average f s)
  have pos : a ≤ b := by rcases hs with ⟨rfl,rfl,h⟩ | ⟨rfl,rfl,h⟩ <;> exact h.le
  have nz : s ≠ 0 := by rcases hs with h | h <;> linarith
  rw [Convolution.partial_of_integrable hi, Uniform.pairing pos, average, Uniform.pairing zero_le_one,
    intervalIntegral.integral_comp_mul_left f nz, smul_eq_mul]
  rcases hs with ⟨rfl,rfl,h⟩ | ⟨rfl,rfl,h⟩
  · simp
  · simp [intervalIntegral.integral_symm (0:ℝ)]

theorem Model.mass {d n s} (h : Model d n s) : massValue d = some 1 := by
  have eq : average (fun _ => 1) = fun _ => 1 := by
    funext t
    rw [average, Uniform.pairing zero_le_one, intervalIntegral.integral_const]
    simp
  rw [massValue, h _ (Or.inl ⟨measurable_const,‖(1:ℝ)‖, fun _ => le_rfl⟩),
      Function.iterate_fixed eq]

theorem Model.mean {d n s} (h : Model d n s) {r : ℝ} (hr : s/2^n = r) :
    ConditionalMean d (fun x => x) r := by
  have lin (m : ℕ) : average^[m] (fun x => x) = fun x => ((1:ℝ)/2^m)*x := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, linear]
      simp [pow_succ, div_eq_mul_inv, mul_comm]
  refine ⟨1,one_pos,h.mass,?_⟩
  rw [h _ (Or.inr ⟨1,by simp⟩),lin,←hr]
  ring_nf

/-- A zero endpoint is immaterial for measurable bounded probes. -/
theorem average_pdf (n : ℕ) {f : ℝ → ℝ} (hf : Bounded f) :
    average^[n+1] f 1 = ∫ x, pdf n x * f x := by
  induction n generalizing f with
  | zero =>
    change average f 1 = _
    apply integral_congr_ae
    filter_upwards [show ∀ᵐ z : ℝ, z ≠ 0 from by simp [ae_iff]] with z hz
    simp [pdf, Uniform.pdf, Set.indicator, le_iff_lt_or_eq, hz.symm]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih hf.average, product_step n hf.1 hf.2]

def density (n : ℕ) (s : ℝ) (z : ℝ) := |s⁻¹| * pdf n (s⁻¹*z)

theorem transport {n : ℕ} {s : ℝ} (hs : s ≠ 0) {f : ℝ → ℝ} (hf : Bounded f) :
    ((Convolution.law (density n s)).bind fun d => integrate d (fun x => some (f x))) =
    some (average^[n+1] f s) := by
  let g (x : ℝ) := pdf n x * f (s*x)
  have h := StepSource.partialIntegral_scaled (inv_ne_zero hs) 0 (fun x => some (g x))
  rw [Convolution.partial_of_integrable ((hf.scale s).pair (integrable n)),
    ← average_pdf n (hf.scale s), scale_iterate, mul_one] at h
  simpa only [g,Value.mul,sub_zero,mul_inv_cancel_left₀ hs,← mul_assoc] using h

theorem density_mass (n : ℕ) (s : ℝ) (hs : s ≠ 0) :
    massValue (Convolution.law (density n s)) = some 1 := by
  have eq : average (fun _ => 1) = fun _ => 1 := by
    funext t
    rw [average, Uniform.pairing zero_le_one, intervalIntegral.integral_const]
    simp
  rw [massValue, transport hs ⟨measurable_const,‖(1:ℝ)‖,fun _ => le_rfl⟩, Function.iterate_fixed eq]

theorem report (n : ℕ) (s : ℝ) (hs : s ≠ 0) {d : Option (D ℝ)} (h : Model d (n+1) s) :
    BoundedEq d (Convolution.law (density n s)) :=
  fun _ hf hb => (h _ (Or.inl ⟨hf,hb⟩)).trans (transport hs ⟨hf,hb⟩).symm

#qsym_check_axioms point
#qsym_check_axioms bind
#qsym_check_axioms draw
#qsym_check_axioms report
#qsym_check_axioms density_mass
#qsym_check_axioms Model.mean

macro "qsym_mellin " n:term:max s:term:max : tactic => `(tactic| (
  qsym_uniform_eval
  first
  | apply report $n $s (by norm_num)
  | refine Model.mean (n := $n + 1) (s := $s) ?_ (by norm_num)
))

macro "qsym_mellin_bind " name:ident n:term:max m:term:max s:term:max c:term:max : tactic => `(tactic| (
  apply bind $n $m $s $c
  · ring
  rotate_left
  intro $name:ident
  rotate_right
))

macro "qsym_mellin_draw " a:term:max b:term:max : tactic => `(tactic| (
  apply draw $a $b
  · qsym_uniform_weight $a $b
  · norm_num
))

macro "qsym_mellin_point" : tactic => `(tactic| (
  try norm_num [Functions.castQR, Functions.castZQ, Functions.castNZ, Function1.apply,
    Value.and, Binding.guardValue]
  apply point
  ring
))

end QSym.Distribution.Uniform.Mellin
