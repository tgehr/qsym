import QSym.GaussianLatent

/-! First moments under two centered affine Gaussian tests. Reflecting all
innovations converts the difference of two joint probabilities into the sum
of their marginals minus one. The contribution of a centered linear readout
therefore requires only the two score covariances and scalar boundary terms. -/
noncomputable section
namespace QSym.Distribution.Gaussian.Orthant
open MeasureTheory Set Partition Pair Projected

def Joint.second (j : Joint) := j.k^2*j.v+j.u

theorem Joint.second_pos (j : Joint) : 0 < j.second := by
  have := j.hv
  have := j.hu
  unfold second
  positivity

theorem Joint.second_add (j : Joint) (a b s : ℝ) (hs : 0 < s) :
    (j.add a b s hs).second = b^2*s+j.second := by
  have := j.hv
  simp only [second, Joint.add]
  field_simp
  ring

theorem Joint.meas (j : Joint) : Measurable (Function.uncurry j.eval) := by
  have h := (cdf_measurable j.u).comp (show Measurable (fun z : (ℝ × ℝ) × ℝ =>
    z.1.2+j.k*(z.2-z.1.1)) by fun_prop)
  exact ((show Measurable (fun z : (ℝ × ℝ) × ℝ => pdf z.1.1 j.v z.2) by
    unfold pdf; fun_prop).mul h).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Iic (0:ℝ))) |>.measurable

theorem Joint.bound (j : Joint) (m n : ℝ) : ‖j.eval m n‖ ≤ 1 := by
  unfold Joint.eval
  refine (norm_integral_le_integral_norm _).trans ?_
  refine le_trans (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    ((integrable m j.hv).integrableOn (s := Iic 0)) ?_) ?_
  · refine Filter.Eventually.of_forall fun x => ?_
    dsimp only
    rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ pdf m j.v x by unfold pdf; positivity)]
    exact mul_le_of_le_one_right (by unfold pdf; positivity) (cdf_bound _ _)
  · rw [lower _ j.hv]
    exact (cdf_bounds _ j.hv).2

theorem Joint.skew (j : Joint) (m n : ℝ) :
    j.eval m n - j.eval (-m) (-n) = cdf m j.v 0 + cdf n j.second 0 - 1 := by
  let f (x : ℝ) := pdf m j.v x * cdf (n+j.k*(x-m)) j.u 0
  have i := integrable m j.hv
  have hi : Integrable f := by
    unfold f
    simp_rw [mul_comm (pdf _ _ _)]
    exact i.bdd_mul ((cdf_measurable j.u).comp (show Measurable
      (fun x : ℝ => n+j.k*(x-m)) by fun_prop)).aestronglyMeasurable ⟨1, fun _ => cdf_bound _ _⟩
  have eq : (∫ x, f x) = cdf n j.second 0 := by
    unfold f second
    simp_rw [show ∀ x, n+j.k*(x-m) = j.k*x+(n-j.k*m) by intro x; ring]
    rw [linear j.hv j.hu, show j.k*m+(n-j.k*m) = n by ring]
  have neg : j.eval (-m) (-n) = ∫ x in Ioi (0:ℝ), pdf m j.v x - f x := by
    rw [Joint.eval, integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio,
      ← integral_neg_eq_self, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have e : -x ∈ Iio (0:ℝ) ↔ x ∈ Ioi 0 := by simp
    have e' : pdf (-m) j.v (-x) = pdf m j.v x := by
      unfold pdf
      rw [show -x - -m = -(x-m) by ring, neg_sq]
    simp only [indicator_apply,e,e',show -n+j.k*(-x- -m) = -(n+j.k*(x-m)) by ring,
      cdf_neg, f]
    rw [mul_sub, mul_one]
  have h := integral_add_compl (measurableSet_Iic (a := (0:ℝ))) hi
  have t := integral_add_compl (measurableSet_Iic (a := (0:ℝ))) i
  rw [compl_Iic,eq] at h
  rw [compl_Iic,lower _ j.hv,integral _ j.hv] at t
  rw [neg, integral_sub i.integrableOn hi.integrableOn]
  change (∫ x in Iic 0, f x) - _ = _
  linarith

namespace Moment

private theorem scalar {s v : ℝ} (hs : 0 < s) (hv : 0 < v) (p a : ℝ) :
    Integrable (fun x => pdf 0 s x * pdf (p+a*x) v 0) ∧
    (∫ x, pdf 0 s x * pdf (p+a*x) v 0) = pdf p (a^2*s+v) 0 := by
  simp_rw [posterior hs hv p a]
  have ht : 0 < s*v/(a^2*s+v) := by positivity
  exact ⟨(integrable _ ht).const_mul _, by rw [integral_const_mul,integral _ ht,mul_one]⟩

theorem first {s : ℝ} (hs : 0 < s) :
    Integrable (fun x => pdf 0 s x * x) ∧ (∫ x, pdf 0 s x * x) = 0 := by
  have hi : Integrable (fun x => pdf 0 s x * x) := by
    exact ((integrable_mul_exp_neg_mul_sq (show 0 < (2*s)⁻¹ by positivity)).const_mul
      (√(2 * Real.pi * s))⁻¹).congr (Filter.Eventually.of_forall fun x => by simp [pdf]; ring)
  have h := shift_mean 0 hs 0
  simp only [add_zero] at h
  rw [Convolution.partial_of_integrable hi] at h
  exact ⟨hi,Option.some.inj h⟩

theorem pdf_derivative {s : ℝ} (hs : 0 < s) (x : ℝ) : HasDerivAt (fun x => -s*pdf 0 s x) (pdf 0 s x*x) x := by
  have h := ((((hasDerivAt_id' x).sub_const 0).pow 2).const_mul (-(2*s)⁻¹)).exp
  convert (h.const_mul (√(2 * Real.pi * s))⁻¹).const_mul (-s) using 1
  unfold pdf
  field_simp
  ring

theorem cdf_derivative {v : ℝ} (hv : 0 < v) (p a : ℝ) (x : ℝ) : HasDerivAt (fun x => cdf (p+a*x) v 0) (-a*pdf (p+a*x) v 0) x := by
  have h := (hasDerivAt_primitive 0 hv (-(p+a*x))).comp x
    ((((hasDerivAt_id' x).const_mul a).const_add p).neg)
  convert h.const_add (1/2) using 1
  · ext z; simp [cdf, primitive]
  · simp [pdf,mul_comm]

private theorem stein {s v : ℝ} (hs : 0 < s) (hv : 0 < v) (p a : ℝ) :
    Integrable (fun x => pdf 0 s x * x * cdf (p+a*x) v 0) ∧
    (∫ x, pdf 0 s x * x * cdf (p+a*x) v 0) = -a*s * pdf p (a^2*s+v) 0 := by
  have du := pdf_derivative hs
  have dv := cdf_derivative hv p a
  have hm := ((cdf_measurable v).comp (show Measurable (fun x : ℝ => p+a*x) by
    fun_prop)).aestronglyMeasurable (μ := volume)
  have i : Integrable (fun x => pdf 0 s x * x * cdf (p+a*x) v 0) := by
    simp_rw [mul_comm (pdf 0 s _ * _)]
    exact (first hs).1.bdd_mul hm ⟨1, fun _ => cdf_bound _ _⟩
  refine ⟨i, ?_⟩
  have h := scalar hs hv p a
  have eq (x : ℝ) : -s*pdf 0 s x * (-a*pdf (p+a*x) v 0) =
      (s*a)*(pdf 0 s x * pdf (p+a*x) v 0) := by ring
  have t := integral_mul_deriv_eq_deriv_mul_of_integrable du dv
    (by simp only [Pi.mul_apply, Pi.mul_def, eq]; exact h.1.const_mul _) i
    (by simp only [Pi.mul_def, mul_comm (-s*_)]
        exact ((integrable 0 hs).const_mul _).bdd_mul hm ⟨1,fun _ => cdf_bound _ _⟩)
  simp_rw [eq] at t
  rw [integral_const_mul,h.2] at t
  linarith

/-- The weighted mean is the prior mean times the evidence plus h.
r and t are the covariances of the readout with each score. -/
structure Stats where
  j : Joint
  r : ℝ
  t : ℝ
  h : ℝ → ℝ → ℝ
  meas : Measurable (Function.uncurry h)
  bound : ∃ C, ∀ p q, ‖h p q‖ ≤ C
  reflect : ∀ p q, h p q + h (-p) (-q) = -(r*pdf p j.v 0 + t*pdf q j.second 0)

def start (j : Joint) : Stats where
  j := j
  r := 0
  t := 0
  h := fun _ _ => 0
  meas := measurable_const
  bound := ⟨0,fun _ _ => by simp⟩
  reflect _ _ := by simp

def Stats.term (M : Stats) (a b d s p q x : ℝ) :=
  pdf 0 s x * (M.h (p+a*x) (q+b*x) + d*x*M.j.eval (p+a*x) (q+b*x))

theorem Stats.termMeas (M : Stats) (a b d s : ℝ) :
    Measurable (fun z : (ℝ × ℝ) × ℝ => M.term a b d s z.1.1 z.1.2 z.2) := by
  have h : Measurable (fun z : (ℝ × ℝ) × ℝ => (z.1.1 + a*z.2, z.1.2 + b*z.2)) := by fun_prop
  have g : Measurable (fun z : (ℝ × ℝ) × ℝ => d*z.2) := by fun_prop
  unfold term
  simpa only [Function.uncurry,Function.comp_apply] using (show Measurable (fun z : (ℝ × ℝ) × ℝ => pdf 0 s z.2) by unfold pdf; fun_prop).mul
    ((M.meas.comp h).add (g.mul (M.j.meas.comp h)))

theorem Stats.dom (M : Stats) (a b d s : ℝ) (hs : 0 < s) :
    ∃ g : ℝ → ℝ, Integrable g ∧ ∀ p q x, ‖M.term a b d s p q x‖ ≤ g x := by
  obtain ⟨C,hC⟩ := M.bound
  refine ⟨_,((integrable 0 hs).norm.mul_const C).add ((first hs).1.norm.mul_const ‖d‖),
    fun p q x => ?_⟩
  dsimp only [term]
  rw [norm_mul]
  refine le_trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)) ?_
  rw [mul_add]
  refine add_le_add (mul_le_mul_of_nonneg_left (hC _ _) (norm_nonneg _)) ?_
  dsimp only
  rw [norm_mul, norm_mul, norm_mul]
  calc
    _ ≤ ‖pdf 0 s x‖ * (‖d‖*‖x‖*1) := by
      gcongr
      exact M.j.bound _ _
    _ = _ := by ring

theorem Stats.int (M : Stats) (a b d s p q : ℝ) (hs : 0 < s) :
    Integrable (M.term a b d s p q) := by
  obtain ⟨g,hi,hg⟩ := M.dom a b d s hs
  exact hi.mono' (((M.termMeas a b d s).comp
    (show Measurable (fun x : ℝ => ((p,q),x)) by fun_prop))).aestronglyMeasurable
      (Filter.Eventually.of_forall (hg p q))

theorem Stats.update (M : Stats) (a b d s p q : ℝ) (hs : 0 < s) :
    (∫ x, M.term a b d s p q x) + (∫ x, M.term a b d s (-p) (-q) x) =
    -((M.r + a*d*s)*pdf p (M.j.add a b s hs).v 0 +
      (M.t + b*d*s)*pdf q (M.j.add a b s hs).second 0) := by
  have ip := scalar hs M.j.hv p a
  have iq := scalar hs M.j.second_pos q b
  have sp := stein hs M.j.hv p a
  have sq := stein hs M.j.second_pos q b
  have e (x : ℝ) : M.term a b d s p q x + M.term a b d s (-p) (-q) (-x) =
      -(M.r*(pdf 0 s x * pdf (p+a*x) M.j.v 0) + M.t*(pdf 0 s x * pdf (q+b*x) M.j.second 0)) +
      d*((pdf 0 s x*x*cdf (p+a*x) M.j.v 0 + pdf 0 s x*x*cdf (q+b*x) M.j.second 0) - pdf 0 s x*x) := by
    unfold term
    rw [show pdf 0 s (-x) = pdf 0 s x by simp [pdf],
        show -p+a*(-x) = -(p+a*x) by ring, show -q+b*(-x) = -(q+b*x) by ring,
        show M.h (-(p+a*x)) (-(q+b*x)) = _ from eq_sub_of_add_eq'
          (M.reflect (p+a*x) (q+b*x)),
        show M.j.eval (-(p+a*x)) (-(q+b*x)) = M.j.eval (p+a*x) (q+b*x) -
           (cdf (p+a*x) M.j.v 0 + cdf (q+b*x) M.j.second 0 - 1)
          by rw [← M.j.skew,sub_sub_cancel]]
    ring
  rw [← integral_neg_eq_self (M.term a b d s (-p) (-q)),
      ← integral_add (M.int a b d s p q hs) ((M.int a b d s (-p) (-q) hs).comp_neg)]
  simp_rw [e]
  have L := ((ip.1.const_mul M.r).add (iq.1.const_mul M.t)).neg
  have R := ((sp.1.add sq.1).sub (first hs).1).const_mul d
  have I := sp.1.add sq.1
  simp only [Pi.neg_def,Pi.add_def,Pi.sub_def] at L R I
  rw [integral_add L R, integral_neg,
      integral_add (ip.1.const_mul M.r) (iq.1.const_mul M.t), integral_const_mul,integral_const_mul,
      integral_const_mul, integral_sub I (first hs).1, integral_add sp.1 sq.1,
      ip.2,iq.2,sp.2,sq.2,(first hs).2,Joint.second_add]
  simp only [Joint.add]
  ring

def add (M : Stats) (a b d s : ℝ) (hs : 0 < s) : Stats where
  j := M.j.add a b s hs
  r := M.r + a*d*s
  t := M.t + b*d*s
  h p q := ∫ x, M.term a b d s p q x
  meas := (M.termMeas a b d s).stronglyMeasurable.integral_prod_right' (ν := volume) |>.measurable
  bound := by
    obtain ⟨g,hi,hg⟩ := M.dom a b d s hs
    exact ⟨_,fun p q => (norm_integral_le_integral_norm _).trans
      (integral_mono (M.int a b d s p q hs).norm hi (hg p q))⟩
  reflect p q := M.update a b d s p q hs

variable {α : Type} {e : Option (D α)} {k : ℝ → Option (D α)} {f : α → ℝ}

def Reads (e : Option (D α)) (f : α → ℝ) (M : Stats) (p q m : ℝ) :=
  pair e f = some (m * M.j.eval p q + M.h p q)

theorem leaf (j : Joint) (p q : ℝ) (x : α) (f : α → ℝ) :
    Reads (some (.scale (j.eval p q) (.dirac x))) f (start j) p q (f x) := by
  change some (j.eval p q * f x) = some (f x * j.eval p q + 0)
  rw [add_zero,mul_comm]

theorem two (v u : ℝ) (hv : 0 < v) (hu : 0 < u) (p q : ℝ) (x : α) (f : α → ℝ) :
    Reads (some (.scale (cdf p v 0 * (cdf q u 0 * 1)) (.dirac x))) f
      (start ⟨v,0,u,hv,hu⟩) p q (f x) := by
  rw [mul_one, ← base_eval hv hu]
  exact leaf _ _ _ _ _

theorem reduce {M : Stats} {p q m : ℝ} (x y z : ℝ) (hp : p = x) (hq : q = y) (hm : m = z)
    (h : Reads e f M x y z) : Reads e f M p q m := hp.symm ▸ hq.symm ▸ hm.symm ▸ h

theorem step (m s : ℝ) (hs : 0 < s) (p q c a b d : ℝ) (M : Stats)
    (h : ∀ z, Reads (k z) f M (p+a*(z-m)) (q+b*(z-m)) (c+d*(z-m))) :
    Reads (bindValue (Convolution.law (pdf m s)) (some k)) f (add M a b d s hs) p q c := by
  unfold Reads at *
  rw [pairing]
  simp_rw [h]
  let g (x : ℝ) := c * (pdf 0 s x * M.j.eval (p+a*x) (q+b*x)) + M.term a b d s p q x
  obtain ⟨i,t⟩ := M.j.integrate p q a b s hs
  have hi := M.int a b d s p q hs
  have ig : Integrable g := (i.const_mul c).add hi
  have eq (x : ℝ) : pdf m s x *
      ((c+d*(x-m))*M.j.eval (p+a*(x-m)) (q+b*(x-m)) + M.h (p+a*(x-m)) (q+b*(x-m)))
      = g (x-m) := by
    rw [show pdf m s x = pdf 0 s (x-m) by simp [pdf]]
    unfold g Stats.term
    ring
  change partialIntegral volume (fun x => some (pdf m s x * _)) = _
  simp_rw [eq]
  rw [Convolution.partial_of_integrable (ig.comp_sub_right m),integral_sub_right_eq_self g m]
  unfold g
  rw [integral_add (i.const_mul c) hi, integral_const_mul,t]
  rfl

def value (M : Stats) (c : ℝ) :=
  c - (M.r * pdf 0 M.j.v 0 + M.t * pdf 0 M.j.second 0) / (2*M.j.prob)

theorem finish (M : Stats) (c : ℝ) (h : Reads e f M 0 0 c) :
    pair (scaleValue (some M.j.prob⁻¹) e) f = some (value M c) := by
  have eq : pair (scaleValue (some M.j.prob⁻¹) e) f =
      Value.mul (some M.j.prob⁻¹) (pair e f) := by cases e <;> rfl
  rw [eq,h,Joint.center]
  change some (M.j.prob⁻¹ * (c*M.j.prob + M.h 0 0)) = _
  have hh := M.reflect 0 0
  rw [neg_zero] at hh
  have hp := joint_pos M.j
  unfold value
  congr 1
  field_simp
  linarith only [congrArg (fun x => x * M.j.prob) hh]

#qsym_check_axioms two
#qsym_check_axioms leaf
#qsym_check_axioms reduce
#qsym_check_axioms step
#qsym_check_axioms finish
end Moment
end QSym.Distribution.Gaussian.Orthant
