import QSym.MellinThreshold

/-! Clipping an independent uniform multiplier restricts its support
and scales the retained mass by the ratio of interval lengths. -/
noncomputable section
namespace QSym.Distribution.Uniform.Mellin
open MeasureTheory Set

def Retained (d : Option (D Bool)) (n : ℕ) (s : ℝ) (strict : Bool) (t : ℝ)
    (label : Bool → Bool) (q : ℝ) :=
  ∀ f : Bool → ℝ, (d.bind fun m => integrate m (fun x => some (f x))) =
    some (q * average^[n] (fun x => f (label (test strict t x))) s)

theorem Bounded.iterate {f : ℝ → ℝ} (hf : Bounded f) (n : ℕ) :
    Bounded (Mellin.average^[n] f) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.average

theorem Bounded.const_mul {f : ℝ → ℝ} (hf : Bounded f) (q : ℝ) :
    Bounded (fun x => q * f x) := by
  obtain ⟨hm,C,hC⟩ := hf
  refine ⟨measurable_const.mul hm, ‖q‖ * C, fun x => ?_⟩
  dsimp only
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)

theorem iterate_const_mul (q : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    average^[n] (fun x => q * f x) = fun x => q * average^[n] f x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    funext x
    simp only [average]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    ring

theorem Retained.bind (n m : ℕ) (s c : ℝ) {d : Option (D ℝ)}
    {k : ℝ → Option (D Bool)} {a t q : ℝ} {strict : Bool} {label : Bool → Bool}
    (ha : c*s = a) (hd : Model d n s)
    (hk : ∀ x, Retained (k x) m (c*x) strict t label q) :
    Retained (bindValue d (some k)) (n+m) a strict t label q := by
  intro f
  subst a
  rw [Function.iterate_add_apply, ← scale_iterate]
  let g (x : ℝ) := f (label (test strict t x))
  have hb : Bounded g := Bounded.test (f ∘ label) strict t
  have score := hd _ (Or.inl (((hb.iterate m).scale c).const_mul q))
  rw [iterate_const_mul] at score
  refine Eq.trans ?_ score
  cases d with
  | none => rfl
  | some d =>
    rw [show bindValue (some d) (some k) = Distribution.bind d k from rfl, integrate_bind]
    simp_rw [fun y => hk y f]
    rfl

#qsym_check_axioms Retained.bind

private theorem Bounded.cut {f : ℝ → ℝ} (hf : Bounded f) (c p : ℝ) :
    Bounded ((Iic c).indicator (fun x => p * f x)) := by
  obtain ⟨hm,C,hC⟩ := hf
  refine ⟨(measurable_const.mul hm).indicator measurableSet_Iic,
    max (‖p‖ * C) 0, fun x => ?_⟩
  by_cases hx : x ∈ Iic c
  · rw [indicator_of_mem hx, norm_mul]
    exact le_max_of_le_left (mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _))
  · rw [indicator_of_not_mem hx, norm_zero]
    exact le_max_right _ _

private theorem average_eq {a : ℝ} (ha : 0 < a) (f : ℝ → ℝ) :
    average f a = a⁻¹ * ∫ x in Ioc 0 a, f x := by
  rw [average, Uniform.pairing zero_le_one, intervalIntegral.integral_comp_mul_left f ha.ne',
    mul_zero, mul_one, smul_eq_mul, intervalIntegral.integral_of_le ha.le]
  simp

theorem average_cut {a c : ℝ} (hc : 0 < c) (hle : c ≤ a) (p : ℝ) (f : ℝ → ℝ) :
    average ((Iic c).indicator (fun x => p * f x)) a = (c/a)*p * average f c := by
  have ha := hc.trans_le hle
  rw [average_eq ha, setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic,
    inf_eq_right.mpr hle, integral_const_mul, average_eq hc]
  field_simp
  ring

/-- Only the part of the continuation on the retained side of the guard
must have the specified law. -/
theorem Retained.restrict_on (a c : ℝ) (m : ℕ) (u : ℝ) (p : ℝ)
    {d : Option (D ℝ)} {k : ℝ → Option (D Bool)} {s t q : ℝ} {strict : Bool}
    {label : Bool → Bool} (hs : u*c=s) (hq : (c/a)*p=q) (hc : 0 < c)
    (hle : c ≤ a) (hd : Model d 1 a)
    (hk : ∀ x, x ≤ c → Retained (k x) m (u*x) strict t label p) :
    Retained (bindValue d (some fun x => if x ≤ c then k x else zeroValue))
      (1+m) s strict t label q := by
  intro f
  let g (x : ℝ) := f (label (test strict t x))
  have hg : Bounded g := Bounded.test (fun b => f (label b)) strict t
  let score (x : ℝ) := (Iic c).indicator (fun y => p * average^[m] g (u*y)) x
  have hscore : Bounded score := ((hg.iterate m).scale u).cut c p
  have eq : average^[1] score a = q * average^[1+m] g s := by
    rw [Function.iterate_add_apply, Function.iterate_one, ← hs, ← hq]
    exact (average_cut hc hle p (fun y => average^[m] g (u*y))).trans
      (congrArg (fun x => (c/a)*p*x) (scale_iterate (average^[m] g) 1 u c))
  refine Eq.trans ?_ ((hd _ (Or.inl hscore)).trans (congrArg some eq))
  cases d with
  | none => rfl
  | some d =>
    rw [show bindValue (some d) (some _) = Distribution.bind d _ from rfl, integrate_bind]
    apply congrArg (integrate d)
    funext x
    by_cases hx : x ≤ c
    · rw [if_pos hx, hk x hx]
      simp [score, hx, g]
    · rw [if_neg hx, show score x = 0 by simp [score,hx]]
      rfl

theorem Retained.restrict (a c : ℝ) (m : ℕ) (u : ℝ) (p : ℝ)
    {d : Option (D ℝ)} {k : ℝ → Option (D Bool)} {s t q : ℝ} {strict : Bool}
    {label : Bool → Bool} (hs : u*c=s) (hq : (c/a)*p=q) (hc : 0 < c)
    (hle : c ≤ a) (hd : Model d 1 a)
    (hk : ∀ x, Retained (k x) m (u*x) strict t label p) :
    Retained (bindValue d (some fun x => if x ≤ c then k x else zeroValue))
      (1+m) s strict t label q :=
  Retained.restrict_on a c m u p hs hq hc hle hd (fun x _ => hk x)

#qsym_check_axioms Retained.restrict_on
#qsym_check_axioms Retained.restrict
end QSym.Distribution.Uniform.Mellin
