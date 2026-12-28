import QSym.GaussianPair

/-! Affine Gaussian evidence. Propagate a pair of noisy scores by conditioning
on the first. For a third centered score, reflection cancels the odd terms
and leaves just the three bivariate probabilities. -/
noncomputable section
namespace QSym.Distribution.Gaussian.Orthant
open MeasureTheory Set Partition Pair

structure Joint where
  v : ℝ
  k : ℝ
  u : ℝ
  hv : 0 < v
  hu : 0 < u

/-- First score variance v. Conditional on the first, the second has
slope k and residual variance u. -/
def Joint.eval (j : Joint) (m n : ℝ) :=
  ∫ y in Iic (0:ℝ), pdf m j.v y * cdf (n+j.k*(y-m)) j.u 0

def Joint.add (j : Joint) (a b s : ℝ) (hs : 0 < s) : Joint :=
  let v := a^2*s+j.v
  have hv := j.hv
  have hu := j.hu
  ⟨v,(a*b*s+j.k*j.v)/v,(b-j.k*a)^2*(s*j.v/v)+j.u,by unfold v; positivity, by unfold v; positivity⟩

def Joint.prob (j : Joint) :=
  1/4 + Real.arcsin (j.k*j.v / √(j.v*j.u+(j.k*j.v)^2)) / (2*Real.pi)

theorem Joint.center (j : Joint) : j.eval 0 0 = j.prob := by
  unfold Joint.prob Joint.eval
  rw [← sector j.hv j.hu (j.k*j.v), mul_div_cancel_right₀ _ j.hv.ne',
    integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio,
    ← integral_neg_eq_self, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  have e : -y ∈ Iio (0:ℝ) ↔ y ∈ Ioi 0 := by simp
  simp only [indicator_apply,e,pdf,sub_zero,neg_sq,zero_add,mul_neg]

private theorem posterior {s v : ℝ} (hs : 0 < s) (hv : 0 < v) (m a x y : ℝ) :
    pdf 0 s x * pdf (m+a*x) v y =
      pdf m (a^2*s+v) y * pdf (a*s/(a^2*s+v)*(y-m)) (s*v/(a^2*s+v)) x := by
  unfold pdf
  rw [mul_mul_mul_comm, mul_mul_mul_comm (√(2 * Real.pi * (a^2*s+v)))⁻¹,
      ← Real.exp_add, ← Real.exp_add]
  congr 1
  · rw [← mul_inv, ← mul_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 2
    field_simp
    ring
  · congr 1
    field_simp
    ring

theorem linear {v u : ℝ} (hv : 0 < v) (hu : 0 < u) (m a b : ℝ) :
    (∫ x, pdf m v x * cdf (a*x+b) u 0) = cdf (a*m+b) (a^2*v+u) 0 := by
  have h := Affine.fold m a b hv hu.le ((Iic (0:ℝ)).indicator (fun _ => (1:ℝ)))
    (measurable_const.indicator measurableSet_Iic) ⟨1, fun x => by
      by_cases hx : x ∈ Iic (0:ℝ) <;> simp [hx]⟩
  simp_rw [fun z => half z hu, half _ (show 0 < a^2*v+u by positivity)] at h
  change partialIntegral volume (fun x => some (pdf m v x * cdf (a*x+b) u 0)) = _ at h
  have hi : Integrable (fun x => pdf m v x * cdf (a*x+b) u 0) := by
    simp_rw [mul_comm (pdf m v _)]
    exact (integrable m hv).bdd_mul
      ((cdf_measurable u).comp ((measurable_const.mul measurable_id').add measurable_const)).aestronglyMeasurable
      ⟨1,fun x => cdf_bound _ _⟩
  rw [Convolution.partial_of_integrable hi] at h
  exact Option.some.inj h

theorem joint_integrable (j : Joint) (m n a b s : ℝ) (hs : 0 < s) :
    Integrable (Function.uncurry fun x y => pdf 0 s x *
      (pdf (m+a*x) j.v y * cdf (n+b*x+j.k*(y-(m+a*x))) j.u 0))
        (volume.prod (volume.restrict (Iic (0:ℝ)))) := by
  let p (x y : ℝ) := pdf 0 s x * pdf (m+a*x) j.v y
  have h : Integrable (Function.uncurry p) (volume.prod (volume.restrict (Iic 0))) := by
    have hm : Measurable (Function.uncurry p) := by unfold p Function.uncurry pdf; fun_prop
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · exact Filter.Eventually.of_forall fun x =>
        (integrable (m+a*x) j.hv).integrableOn.const_mul (pdf 0 s x)
    · have i := (integrable 0 hs).norm.bdd_mul
        ((cdf_measurable j.v).comp (show Measurable (fun x : ℝ => m+a*x) by fun_prop)).aestronglyMeasurable
        ⟨1,fun x => cdf_bound _ _⟩
      refine i.congr (Filter.Eventually.of_forall fun x => ?_)
      have pos (y : ℝ) : 0 ≤ pdf (m+a*x) j.v y := by unfold pdf; positivity
      simp only [Function.uncurry,Function.comp_apply,p,norm_mul,Real.norm_of_nonneg (pos _),
        integral_const_mul, lower _ j.hv]
      ring
  have hc := (cdf_measurable j.u).comp
    (show Measurable (fun z : ℝ × ℝ => n+b*z.1+j.k*(z.2-(m+a*z.1))) by fun_prop)
  exact (h.bdd_mul hc.aestronglyMeasurable ⟨1,fun z => cdf_bound _ _⟩).congr
    (Filter.Eventually.of_forall fun z => by dsimp [p,Function.uncurry];ring)

theorem Joint.integrate (j : Joint) (m n a b s : ℝ) (hs : 0 < s) :
    Integrable (fun x => pdf 0 s x * j.eval (m+a*x) (n+b*x)) ∧
    (∫ x, pdf 0 s x * j.eval (m+a*x) (n+b*x)) = (j.add a b s hs).eval m n := by
  have hv := j.hv
  have hi := joint_integrable j m n a b s hs
  unfold eval
  simp_rw [← integral_const_mul]
  refine ⟨hi.integral_prod_left, ?_⟩
  rw [integral_integral_swap hi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  let t := a^2*s+j.v
  have eq (x : ℝ) :
      pdf 0 s x * (pdf (m+a*x) j.v y * cdf (n+b*x+j.k*(y-(m+a*x))) j.u 0) =
      pdf m t y * (pdf (a*s/t*(y-m)) (s*j.v/t) x *
        cdf ((b-j.k*a)*x+(n+j.k*(y-m))) j.u 0) := by
    rw [← mul_assoc, posterior hs hv, mul_assoc,
      show n+b*x+j.k*(y-(m+a*x)) = (b-j.k*a)*x+(n+j.k*(y-m)) by ring]
  simp_rw [eq]
  rw [integral_const_mul, linear (by unfold t; positivity) j.hu]
  unfold add
  dsimp [t]
  congr 2
  field_simp
  ring

abbrev Point := ℝ × ℝ × ℝ

def move (p a : Point) (x : ℝ) : Point :=
  (p.1+a.1*x,p.2.1+a.2.1*x,p.2.2+a.2.2*x)

def evenPart (l m r : Joint) (p : Point) :=
  1 - cdf p.1 l.v 0 - cdf p.2.1 m.v 0 - cdf p.2.2 r.v 0 +
    l.eval p.1 p.2.1 + m.eval p.2.1 p.2.2 + r.eval p.2.2 p.1

theorem cdf_int (j : Joint) (p a s : ℝ) (hs : 0 < s) :
    Integrable (fun x => pdf 0 s x * cdf (p+a*x) j.v 0) ∧
    (∫ x, pdf 0 s x * cdf (p+a*x) j.v 0) = cdf p (a^2*s+j.v) 0 := by
  constructor
  · simp_rw [mul_comm (pdf 0 s _)]
    exact (integrable 0 hs).bdd_mul
      ((cdf_measurable j.v).comp (show Measurable (fun x : ℝ => p+a*x) by fun_prop)).aestronglyMeasurable
      ⟨1,fun x => cdf_bound _ _⟩
  · simp_rw [add_comm p (a*_)]
    rw [linear hs j.hv, mul_zero, zero_add]

theorem evenPart_int (l m r : Joint) (p a : Point) (s : ℝ) (hs : 0 < s) :
    (∫ x, pdf 0 s x * evenPart l m r (move p a x)) =
    evenPart (l.add a.1 a.2.1 s hs) (m.add a.2.1 a.2.2 s hs) (r.add a.2.2 a.1 s hs) p := by
  obtain ⟨hi₁, h₁⟩ := cdf_int l p.1 a.1 s hs
  obtain ⟨hi₂, h₂⟩ := cdf_int m p.2.1 a.2.1 s hs
  obtain ⟨hi₃, h₃⟩ := cdf_int r p.2.2 a.2.2 s hs
  obtain ⟨hj₁, e₁⟩ := l.integrate p.1 p.2.1 a.1 a.2.1 s hs
  obtain ⟨hj₂, e₂⟩ := m.integrate p.2.1 p.2.2 a.2.1 a.2.2 s hs
  obtain ⟨hj₃, e₃⟩ := r.integrate p.2.2 p.1 a.2.2 a.1 s hs
  have i := integrable 0 hs
  have i₁ := i.sub' hi₁
  have i₂ := i₁.sub' hi₂
  have i₃ := i₂.sub' hi₃
  simp only [evenPart,move,mul_add,mul_sub,mul_one]
  rw [integral_add ((i₃.add'' hj₁).add'' hj₂) hj₃,integral_add (i₃.add'' hj₁) hj₂,
      integral_add i₃ hj₁,integral_sub i₂ hi₃,integral_sub i₁ hi₂,integral_sub i hi₁,
      integral 0 hs,h₁,h₂,h₃,e₁,e₂,e₃]
  rfl

structure Model where
  f : Point → ℝ
  l : Joint
  m : Joint
  r : Joint
  meas : Measurable f
  bounds : ∀ p, 0 < f p ∧ f p ≤ 1
  symmetry : ∀ p, f p + f (-p) = evenPart l m r p

private theorem cdf_neg (m v : ℝ) : cdf (-m) v 0 = 1-cdf m v 0 := by
  unfold cdf primitive
  rw [zero_sub,neg_neg,zero_sub,neg_div,StepSource.erf_neg]
  ring

theorem base_eval {v u : ℝ} (hv : 0 < v) (hu : 0 < u) (m n : ℝ) :
    Joint.eval ⟨v,0,u,hv,hu⟩ m n = cdf m v 0 * cdf n u 0 := by
  simp only [Joint.eval,zero_mul,add_zero,integral_mul_const,lower m hv]

def base (v u w : ℝ) (hv : 0 < v) (hu : 0 < u) (hw : 0 < w) : Model where
  f p := cdf p.1 v 0 * (cdf p.2.1 u 0 * cdf p.2.2 w 0)
  l := ⟨v,0,u,hv,hu⟩
  m := ⟨u,0,w,hu,hw⟩
  r := ⟨w,0,v,hw,hv⟩
  meas := ((cdf_measurable _).comp measurable_fst).mul
    (((cdf_measurable _).comp measurable_snd.fst).mul ((cdf_measurable _).comp measurable_snd.snd))
  bounds p := by
    obtain ⟨a,b⟩ := cdf_bounds p.1 hv
    obtain ⟨c,d⟩ := cdf_bounds p.2.1 hu
    obtain ⟨e,f⟩ := cdf_bounds p.2.2 hw
    exact ⟨mul_pos a (mul_pos c e),mul_le_one₀ b (mul_pos c e).le (mul_le_one₀ d e.le f)⟩
  symmetry p := by
    simp only [Prod.fst_neg, Prod.snd_neg, cdf_neg,evenPart,base_eval]
    ring

theorem Model.integrable (M : Model) (a p : Point) (s : ℝ) (hs : 0 < s) :
    Integrable (fun x => pdf 0 s x * M.f (move p a x)) := by
  simp_rw [mul_comm (pdf 0 s _)]
  refine (Gaussian.integrable 0 hs).bdd_mul
    (M.meas.comp (show Measurable (move p a) by unfold move; fun_prop)).aestronglyMeasurable
    ⟨1,fun x => ?_⟩
  simpa only [Function.comp_apply, Real.norm_of_nonneg (M.bounds _).1.le] using
    (M.bounds (move p a x)).2

def add (M : Model) (a : Point) (s : ℝ) (hs : 0 < s) : Model where
  f p := ∫ x, pdf 0 s x * M.f (move p a x)
  l := M.l.add a.1 a.2.1 s hs
  m := M.m.add a.2.1 a.2.2 s hs
  r := M.r.add a.2.2 a.1 s hs
  meas := by
    have h : Measurable (fun z : Point × ℝ => pdf 0 s z.2 * M.f (move z.1 a z.2)) := by
      apply Measurable.mul _ (M.meas.comp
        (show Measurable (fun z : Point × ℝ => move z.1 a z.2) by unfold move; fun_prop))
      unfold pdf
      fun_prop
    exact h.stronglyMeasurable.integral_prod_right'.measurable
  bounds p := by
    have hi := M.integrable a p s hs
    have pos (x : ℝ) : 0 < pdf 0 s x := by unfold pdf; positivity
    have h (x : ℝ) := mul_pos (pos x) (M.bounds (move p a x)).1
    constructor
    · rw [integral_pos_iff_support_of_nonneg (fun x => (h x).le) hi]
      rw [show Function.support (fun x => pdf 0 s x * M.f (move p a x)) = Set.univ from
        Set.eq_univ_of_forall fun x => (h x).ne']
      simp
    · rw [← Gaussian.integral 0 hs]
      exact integral_mono hi (Gaussian.integrable 0 hs)
        (fun x => mul_le_of_le_one_right (pos x).le (M.bounds (move p a x)).2)
  symmetry p := by
    have h : (∫ x, pdf 0 s x * M.f (move (-p) a x)) =
        ∫ x, pdf 0 s x * M.f (-(move p a x)) := by
      rw [← integral_neg_eq_self]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      have eq : move (-p) a (-x) = -(move p a x) := by
        simp [move,mul_neg,neg_add,add_comm]
      dsimp only
      rw [eq]
      simp [pdf]
    have hi : Integrable (fun x => pdf 0 s x * M.f (-(move p a x))) := by
      convert M.integrable (-a) (-p) s hs using 1
      simp [move,neg_add,add_comm]
    rw [h, ← integral_add (M.integrable a p s hs) hi]
    simp_rw [← mul_add, M.symmetry]
    exact evenPart_int _ _ _ _ _ _ _

def probability (M : Model) := (M.l.prob + M.m.prob + M.r.prob)/2 - 1/4

theorem centered (M : Model) : M.f (0,0,0) = probability M := by
  have h := M.symmetry (0,0,0)
  simp only [Prod.neg_mk, neg_zero, evenPart, cdf_center, Joint.center] at h
  unfold probability
  linarith

open Projected
variable {α : Type} {d e : Option (D α)} {k : ℝ → Option (D α)}

def Score (d : Option (D α)) (z : ℝ) := pair d (fun _ => 1) = some z

theorem average {g : ℝ → ℝ} (m s : ℝ)
    (hi : Integrable (fun x => pdf 0 s x * g x))
    (h : ∀ x, Score (k x) (g (x-m))) :
    Score (bindValue (Convolution.law (pdf m s)) (some k)) (∫ x, pdf 0 s x * g x) := by
  unfold Score at *
  rw [pairing]
  simp_rw [h]
  change partialIntegral volume (fun x => some (pdf m s x * g (x-m))) = _
  have eq (x : ℝ) : pdf m s x = pdf 0 s (x-m) := by simp [pdf]
  simp_rw [eq]
  rw [Convolution.partial_of_integrable (hi.comp_sub_right m),
    integral_sub_right_eq_self (fun x => pdf 0 s x * g x) m]

theorem leaf (v u w : ℝ) (hv : 0 < v) (hu : 0 < u) (hw : 0 < w) (x y z : ℝ) (t : α) :
    Score (some (.scale (cdf x v 0 * (cdf y u 0 * (cdf z w 0 * 1))) (.dirac t)))
      ((base v u w hv hu hw).f (x,y,z)) := by
  unfold Score
  rw [mul_one]
  change some (_ * 1) = _
  rw [mul_one]
  rfl

theorem reindex {M : Model} {p : Point} (x y z : ℝ)
    (hx : p.1 = x) (hy : p.2.1 = y) (hz : p.2.2 = z)
    (h : Score d (M.f (x,y,z))) : Score d (M.f p) := by
  subst x y z
  exact h

theorem step (m s : ℝ) (hs : 0 < s) (p a : Point) (M : Model)
    (h : ∀ x, Score (k x) (M.f (move p a (x-m)))) :
    Score (bindValue (Convolution.law (pdf m s)) (some k)) ((add M a s hs).f p) :=
  average (g := fun x => M.f (move p a x)) m s (M.integrable a p s hs) h

theorem normalize (M : Model) (h : TotalEq d e) (p : Score e (M.f (0,0,0))) :
    Normalized d (scaleValue (some (probability M)⁻¹) e) := by
  rw [← centered]
  exact ⟨_, (M.bounds _).1, h.mass.trans p, rescale _ h⟩

theorem joint_pos (j : Joint) : 0 < j.prob := by
  rw [← j.center, Joint.eval]
  have hv := j.hv
  have hp (x : ℝ) : 0 < pdf 0 j.v x * cdf (0+j.k*(x-0)) j.u 0 :=
    mul_pos (by unfold pdf; positivity) (cdf_bounds _ j.hu).1
  have hi : Integrable (fun x => pdf 0 j.v x * cdf (0+j.k*(x-0)) j.u 0) := by
    simpa only [zero_add,sub_zero,add_zero] using (cdf_int ⟨j.u,0,j.u,j.hu,j.hu⟩ 0 j.k j.v hv).1
  rw [integral_pos_iff_support_of_nonneg (fun x => (hp x).le) hi.integrableOn,
    show Function.support (fun x => pdf 0 j.v x * cdf (0+j.k*(x-0)) j.u 0) = Set.univ from
      Set.eq_univ_of_forall fun x => (hp x).ne', Measure.restrict_apply_univ]
  exact Real.volume_Iic ▸ by simp

theorem two (v u : ℝ) (hv : 0 < v) (hu : 0 < u) (x y : ℝ) (t : α) :
    Score (some (.scale (cdf x v 0 * (cdf y u 0 * 1)) (.dirac t)))
      (Joint.eval ⟨v,0,u,hv,hu⟩ x y) := by
  unfold Score
  rw [mul_one, base_eval]
  change some (_ * 1) = _
  rw [mul_one]

theorem reduce {j : Joint} {x y : ℝ} (u v : ℝ) (hx : x = u) (hy : y = v)
    (h : Score d (j.eval u v)) : Score d (j.eval x y) := hx.symm ▸ hy.symm ▸ h

theorem integrate (m s : ℝ) (hs : 0 < s) (x y a b : ℝ) (j : Joint)
    (h : ∀ z, Score (k z) (j.eval (x+a*(z-m)) (y+b*(z-m)))) :
    Score (bindValue (Convolution.law (pdf m s)) (some k)) ((j.add a b s hs).eval x y) := by
  obtain ⟨hi,he⟩ := j.integrate x y a b s hs
  rw [← he]
  exact average (g := fun z => j.eval (x+a*z) (y+b*z)) m s hi h

theorem normalizeTwo (j : Joint) (h : TotalEq d e) (p : Score e (j.eval 0 0)) :
    Normalized d (scaleValue (some j.prob⁻¹) e) := by
  exact ⟨_,joint_pos j,h.mass.trans (p.trans (congrArg some j.center)),rescale _ h⟩

#qsym_check_axioms leaf
#qsym_check_axioms reindex
#qsym_check_axioms step
#qsym_check_axioms normalize
#qsym_check_axioms two
#qsym_check_axioms reduce
#qsym_check_axioms integrate
#qsym_check_axioms normalizeTwo
end QSym.Distribution.Gaussian.Orthant
