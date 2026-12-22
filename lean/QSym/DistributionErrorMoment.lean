import QSym.DistributionErrorLine

/-! First moments of an affine error function under a Gaussian on the real line.
Integration by parts reduces the moment to the existing zeroth moment and a
Gaussian of increased precision. The factors can occur in any order. -/

noncomputable section
namespace QSym.Distribution.StepSource
open MeasureTheory Filter Topology

private theorem moment_formula (c : Bool) (t k a b : ℝ) {q : ℝ} (hq : q < 0) :
    let f := fun x => errValue c (t + k * x) * Real.exp (a + b * x + q * x ^ 2)
    let d := -q + k * k
    let z := b + -2 * (t * k)
    Integrable (fun x => x * f x) ∧
      (∫ x, x * f x) = (2 * -q)⁻¹ * b * (∫ x, f x) +
        errSign c * (-q)⁻¹ * k * ((√d)⁻¹ * Real.exp (a + -1 * (t * t) + 1/4 * (z * z * d⁻¹))) := by
  intro f d z
  have hd : 0 < d := by dsimp [d]; nlinarith [sq_nonneg k]
  have hpi := Real.sqrt_pos.2 Real.pi_pos
  have hc : Continuous fun x : ℝ => errValue c (t + k * x) :=
    (errValue_continuous c).comp (by fun_prop)
  have hpow (n : ℕ) : Integrable (fun x : ℝ => x^n * f x) := by
    have hi := (pow_gaussian_integrable a b hq n).bdd_mul hc.aestronglyMeasurable
      ⟨2, fun x => by rw [Real.norm_eq_abs]; exact errValue_abs_le c _⟩
    simpa only [f, mul_left_comm] using hi
  have h0 : Integrable f := by simpa using hpow 0
  have h1 : Integrable (fun x => x * f x) := by simpa using hpow 1
  refine ⟨h1, ?_⟩
  let K := errSign c * (2 / √Real.pi) * k
  let g := fun x : ℝ => Real.exp (a + -1 * (t * t) + z * x + -d * x ^ 2)
  have hg : Integrable g := gaussian_integrable _ _ _ (neg_neg_of_pos hd)
  have deriv (x : ℝ) : HasDerivAt f
      (K * g x + b * f x + 2 * q * (x * f x)) x := by
    have hu : HasDerivAt (fun y => t + k * y) k x := by
      simpa using ((hasDerivAt_id x).const_mul k).const_add t
    have he : HasDerivAt (fun y : ℝ => a + b * y + q * y ^ 2) (b + q * (2 * x)) x := by
      convert (((hasDerivAt_id x).const_mul b).const_add a).add
        ((hasDerivAt_pow 2 x).const_mul q) using 1
      simp
    have h := ((errValue_hasDerivAt c (t + k*x)).comp x hu).mul he.exp
    refine h.congr_deriv ?_
    have eq : g x = Real.exp (-(t + k * x) ^ 2) * Real.exp (a + b*x + q*x^2) := by
      rw [← Real.exp_add]
      dsimp [g,d,z]
      congr 1
      ring
    rw [eq]
    dsimp [K,f,Function.comp_def]
    ring
  have vanish (l : Filter ℝ)
      (hl : Tendsto (fun x : ℝ => x^0 * Real.exp (a + b*x + q*x^2)) l (𝓝 0)) :
      Tendsto f l (𝓝 0) := by
    have ht := hl.const_mul 2
    simp only [pow_zero,one_mul,mul_zero] at ht
    refine squeeze_zero_norm (fun x => ?_) ht
    dsimp [f]
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (errValue_abs_le c _) (Real.exp_pos _).le
  have i := hg.const_mul K
  have j := h0.const_mul b
  have l := h1.const_mul (2*q)
  have h := integral_of_hasDerivAt_of_tendsto deriv ((i.add j).add l)
    (vanish _ (pow_gaussian_atBot a b hq 0)) (vanish _ (pow_gaussian_atTop a b hq 0))
  have add := integral_add (i.add j) l
  simp only [Pi.add_apply] at add
  rw [add,integral_add i j,integral_const_mul,integral_const_mul,
    integral_const_mul,sub_zero] at h
  have hG : (∫ x, g x) = Real.exp (a + -1 * (t*t) + 1/4 * (z*z*d⁻¹)) * (√Real.pi / √d) := by
    dsimp [g]
    rw [gaussian_integral _ _ _ (neg_neg_of_pos hd),neg_neg,Real.sqrt_div Real.pi_pos.le]
    congr 2
    ring
  rw [hG] at h
  apply (mul_right_inj' (show 2*q ≠ 0 from mul_ne_zero (by norm_num) hq.ne)).mp
  rw [show 2*q * (∫ x, x*f x) = _ from eq_neg_of_add_eq_zero_right h]
  dsimp [K]
  have hq0 := hq.ne
  have hd0 := (Real.sqrt_pos.2 hd).ne'
  field_simp
  ring

/-- Remove at most one coordinate from a product. ErrShape checks the
    other factors, including the scale outside the binder. -/
def MomentShape (err : Option ℝ → Option ℝ) (φ E v : ℝ → Option ℝ)
    (S : Option (Option ℝ)) (a b u : Bool) : Prop :=
  ∃ w, ErrShape err φ E w S a b ∧ ∀ x, v x = if u then Value.mul (some x) (w x) else w x

namespace MomentShape
variable (err : Option ℝ → Option ℝ) (φ E : ℝ → Option ℝ)

theorem axis : MomentShape err φ E some none false false true := by
  refine ⟨fun _ => some 1, ⟨fun _ => ?_⟩, fun _ => ?_⟩ <;> simp [Value.mul,scaleBy]

theorem error : MomentShape err φ E (fun x => err (φ x)) none true false false :=
  ⟨_, ErrShape.error _ _ _, fun _ => rfl⟩

theorem exponential : MomentShape err φ E (fun x => Functions.expR.apply (E x)) none false true false :=
  ⟨_, ErrShape.exponential _ _ _, fun _ => rfl⟩

theorem factor (s : Option ℝ) : MomentShape err φ E (fun _ => s) (some s) false false false :=
  ⟨_, ErrShape.factor _ _ _ s, fun _ => rfl⟩

theorem mul {err : Option ℝ → Option ℝ} {φ E v w : ℝ → Option ℝ}
    {S T : Option (Option ℝ)} {a b u a' b' u' : Bool}
    (hv : MomentShape err φ E v S a b u) (hw : MomentShape err φ E w T a' b' u')
    (ha : (a && a') = false) (hb : (b && b') = false) (hu : (u && u') = false) :
    MomentShape err φ E (fun x => Value.mul (v x) (w x)) (joinScale S T)
      (a || a') (b || b') (u || u') := by
  obtain ⟨g, hg, eg⟩ := hv
  obtain ⟨h, hh, eh⟩ := hw
  refine ⟨_, hg.mul hh ha hb, fun x => ?_⟩
  dsimp only
  rw [eg,eh]
  cases u <;> cases u' <;> cases g x <;> cases h x <;>
    simp [Value.mul, mul_assoc, mul_left_comm] at hu ⊢
end MomentShape

def errMoment (c : Bool) (k0 k1 e0 e1 pi w g m n o sign neg two quarter : Option ℝ) : Option ℝ :=
  let d := Value.add w (Value.mul k1 k1)
  let z := Value.add e1 (Value.mul two (Value.mul k0 k1))
  let e := Value.add (Value.add e0 (Value.mul neg (Value.mul k0 k0)))
    (Value.mul quarter (Value.mul (Value.mul z z) (Value.inv d)))
  Value.add (Value.mul (Value.mul m e1) (errLine c k0 k1 e0 e1 pi w g m n o))
    (Value.mul (Value.mul (Value.mul sign n) k1)
      (Value.mul (Value.inv (Functions.sqrtR.apply d)) (Functions.expR.apply e)))
/-- Integration on the whole line, also valid as a summand. -/
theorem error_moment_piece (complement : Bool) {v : ℝ → Option ℝ}
    {S : Option (Option ℝ)} {φ E : ℝ → Option ℝ} {k0 k1 e0 e1 e2 : Option ℝ}
    (q2 w γ μ ν : ℚ) (hv : MomentShape (errApply complement) φ E v S true true true)
    (hφ : Quadratic φ (some k0) (some k1) none) (hE : Quadratic E (some e0) (some e1) (some e2))
    (h2 : e2 = some (Numeric.denote (s := .real) q2))
    (hc : errLineCheck q2 w γ μ ν = true) {pi wv g m n o : Option ℝ}
    (hpi : pi = some Functions.pi) (hw : wv = some (Numeric.denote (s := .real) w))
    (hg : g = some (Numeric.denote (s := .real) γ))
    (hm : m = some (Numeric.denote (s := .real) μ))
    (hn : n = some (Numeric.denote (s := .real) ν))
    (ho : o = some (Numeric.denote (s := .real) (1 : ℚ)))
    {sign neg two quarter : Option ℝ}
    (hs : sign = some (Numeric.denote (s := .real) (if complement then -1 else (1 : ℚ))))
    (hneg : neg = some (Numeric.denote (s := .real) (-1 : ℚ)))
    (htwo : two = some (Numeric.denote (s := .real) (-2 : ℚ)))
    (hquarter : quarter = some (Numeric.denote (s := .real) (1/4 : ℚ))) :
    Piece v (scaleBy S (errMoment complement k0 k1 e0 e1 pi wv g m n o sign neg two quarter)) := by
  obtain ⟨f, hf, he⟩ := hv
  obtain ⟨hbad, hgood⟩ := errShape_value hf hφ hE h2
  by_cases hund : S = some none ∨ k0 = none ∨ k1 = none ∨ e0 = none ∨ e1 = none
  · refine Or.inr ⟨⟨0, ?_⟩, ?_⟩
    · rw [he, hbad hund]
      rfl
    · rcases hund with rfl | hund
      · rfl
      rw [errMoment,errLine_missing complement pi wv g m n o hund]
      have hz : Value.mul (Value.mul m e1) none = none := by cases Value.mul m e1 <;> rfl
      rw [hz]
      rcases S with _ | _ | s <;> rfl
  simp only [not_or] at hund
  obtain ⟨hS,h0,h1,h3,h4⟩ := hund
  obtain ⟨t, rfl⟩ := Option.ne_none_iff_exists'.1 h0
  obtain ⟨k, rfl⟩ := Option.ne_none_iff_exists'.1 h1
  obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.1 h3
  obtain ⟨b, rfl⟩ := Option.ne_none_iff_exists'.1 h4
  let G := fun x => errValue complement (t + k * x) * Real.exp (a + b*x + q2*x^2)
  obtain ⟨hqR, hline⟩ := errLine_some complement hc t k a b hpi hw hg hm hn ho
  obtain ⟨hi, hi'⟩ := moment_formula complement t k a b hqR
  have hout : errMoment complement (some t) (some k) (some a) (some b)
      pi wv g m n o sign neg two quarter = some (∫ x, x * G x) := by
    simp only [errLineCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨_, hwq⟩, _⟩, hμ⟩, hν⟩ := hc
    have hwR : (w : ℝ) = -(q2 : ℝ) := by exact_mod_cast hwq
    have hwpos : (0 : ℝ) < w := by rw [hwR]; linarith
    have hμR : (μ : ℝ) = (2 * -(q2 : ℝ))⁻¹ := by
      have h : (μ : ℝ) * (2 * (w : ℝ)) = 1 := by exact_mod_cast hμ
      rw [← hwR]; field_simp; linarith
    have hνR : (ν : ℝ) = (-(q2 : ℝ))⁻¹ := by
      have h : (ν : ℝ) * (w : ℝ) = 1 := by exact_mod_cast hν
      rw [← hwR]; field_simp; linarith
    have hd : 0 < -(q2 : ℝ) + k*k := by nlinarith [sq_nonneg k]
    have hsign : sign = some (errSign complement) := by
      rw [hs]; cases complement <;> norm_num [Numeric.denote,errSign]
    rw [errMoment,hline,hw,hm,hn,hsign,hneg,htwo,hquarter]
    unfold G
    rw [hi']
    simp [Numeric.denote,hwR,hμR,hνR,Value.add,Value.mul,Value.inv,Function1.apply,
      Functions.expR,Functions.sqrtR,hd.ne',hd.le,(Real.sqrt_pos.2 hd).ne']
  have eq (x : ℝ) : v x = Value.mul (some x) (scaleBy S (some (G x))) := by
    rw [he,hgood t k a b rfl rfl rfl rfl x]
    rfl
  rw [hout]
  rcases S with _ | _ | s
  · have hv : (fun x => (v x).getD 0) = fun x => x * G x := funext fun x => by rw [eq]; rfl
    refine Or.inl ⟨fun x => ⟨_,eq x⟩, ?_, ?_⟩ <;> rw [hv]
    · exact hi
    · rfl
  · exact absurd rfl hS
  · have hv : (fun x => (v x).getD 0) = fun x => s * (x * G x) := by
      funext x
      rw [eq]
      simp [scaleBy,Value.mul,mul_left_comm]
    refine Or.inl ⟨fun x => ⟨_,eq x⟩, ?_, ?_⟩ <;> rw [hv]
    · exact hi.const_mul s
    · rw [integral_const_mul]; rfl

end QSym.Distribution.StepSource

namespace QSym.Distribution.DensityProgram
open MeasureTheory

theorem presentation_mass_error_moment (complement : Bool) {v : ℝ → Option ℝ}
    {S : Option (Option ℝ)} {φ E : ℝ → Option ℝ} {k0 k1 e0 e1 e2 : Option ℝ}
    (q2 w γ μ ν : ℚ)
    (hv : StepSource.MomentShape (StepSource.errApply complement) φ E v S true true true)
    (hφ : StepSource.Quadratic φ (some k0) (some k1) none)
    (hE : StepSource.Quadratic E (some e0) (some e1) (some e2))
    (h2 : e2 = some (Numeric.denote (s := .real) q2))
    (hc : StepSource.errLineCheck q2 w γ μ ν = true) {pi wv g m n o : Option ℝ}
    (hpi : pi = some Functions.pi) (hw : wv = some (Numeric.denote (s := .real) w))
    (hg : g = some (Numeric.denote (s := .real) γ))
    (hm : m = some (Numeric.denote (s := .real) μ))
    (hn : n = some (Numeric.denote (s := .real) ν))
    (ho : o = some (Numeric.denote (s := .real) (1 : ℚ)))
    {sign neg two quarter : Option ℝ}
    (hs : sign = some (Numeric.denote (s := .real) (if complement then -1 else (1 : ℚ))))
    (hneg : neg = some (Numeric.denote (s := .real) (-1 : ℚ)))
    (htwo : two = some (Numeric.denote (s := .real) (-2 : ℚ)))
    (hquarter : quarter = some (Numeric.denote (s := .real) (1/4 : ℚ))) :
    massValue (DensityProgram.weight v .lebesgue).presentation =
      StepSource.scaleBy S (StepSource.errMoment complement k0 k1 e0 e1 pi wv g m n o sign neg two quarter) := by
  rw [mass_weight]
  exact (StepSource.error_moment_piece complement q2 w γ μ ν hv hφ hE h2 hc hpi hw hg hm hn
    ho hs hneg htwo hquarter).integral

end QSym.Distribution.DensityProgram
