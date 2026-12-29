import QSym.GaussianScoreMoment

/-! A general affine readout under three centered Gaussian comparisons.
Differentiate each score separately. Its boundary density multiplies the
conditional bivariate probability of the other two scores. Both factors
are closed under Gaussian convolution. -/
noncomputable section
namespace QSym.Distribution.Gaussian.Orthant.Triple
open MeasureTheory Partition Moment Projected

structure Face where
  v : ℝ
  hv : 0 < v
  k : ℝ
  l : ℝ
  j : Joint

def Face.f (t : Face) (p : Point) :=
  pdf p.1 t.v 0 * t.j.eval (p.2.1-t.k*p.1) (p.2.2-t.l*p.1)

def Face.push (t : Face) (a : Point) (s : ℝ) (hs : 0 < s) : Face :=
  have := t.hv
  let v := a.1^2*s+t.v
  let b := a.2.1-t.k*a.1
  let c := a.2.2-t.l*a.1
  ⟨v, by unfold v; positivity, t.k+b*(a.1*s/v), t.l+c*(a.1*s/v),
    t.j.add b c (s*t.v/v) (by unfold v; positivity)⟩

theorem Face.convolve (t : Face) (a p : Point) (s : ℝ) (hs : 0 < s) :
    Integrable (fun x => pdf 0 s x * t.f (move p a x)) ∧
    (∫ x, pdf 0 s x * t.f (move p a x)) = (t.push a s hs).f p := by
  have := t.hv
  let v := a.1^2*s+t.v
  let b := a.2.1-t.k*a.1
  let c := a.2.2-t.l*a.1
  let m := a.1*s/v*(0-p.1)
  let r := s*t.v/v
  let y := p.2.1-(t.k+b*(a.1*s/v))*p.1
  let z := p.2.2-(t.l+c*(a.1*s/v))*p.1
  have hr : 0 < r := by unfold r v; positivity
  let g (x : ℝ) := pdf 0 r x * t.j.eval (y+b*x) (z+c*x)
  have eq (x : ℝ) : pdf 0 s x * t.f (move p a x) = pdf p.1 v 0 * g (x-m) := by
    simp only [g,Face.f,move]
    rw [← mul_assoc,posterior hs t.hv, mul_assoc,
        show pdf m r x = pdf 0 r (x-m) by simp [pdf],
        show p.2.1+a.2.1*x-t.k*(p.1+a.1*x) = y+b*(x-m) by unfold y b m; ring,
        show p.2.2+a.2.2*x-t.l*(p.1+a.1*x) = z+c*(x-m) by unfold z c m; ring]
  obtain ⟨hi,he⟩ := t.j.integrate y z b c r hr
  simp_rw [eq]
  refine ⟨(hi.comp_sub_right m).const_mul _, ?_⟩
  rw [integral_const_mul,integral_sub_right_eq_self g]
  exact congrArg (pdf p.1 v 0 * ·) he

theorem Face.meas (t : Face) : Measurable t.f := by
  have e := t.j.meas.comp (show Measurable
    (fun p : Point => (p.2.1-t.k*p.1,p.2.2-t.l*p.1)) by fun_prop)
  exact (show Measurable (fun p : Point => pdf p.1 t.v 0) by unfold pdf; fun_prop).mul e

theorem Face.bound (t : Face) (p : Point) : ‖t.f p‖ ≤ (√(2 * Real.pi * t.v))⁻¹ := by
  have := t.hv
  unfold f
  rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ pdf p.1 t.v 0 by unfold pdf; positivity)]
  refine (mul_le_of_le_one_right (by unfold pdf; positivity) (t.j.bound _ _)).trans ?_
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)))

def rot (p : Point) : Point := (p.2.1,p.2.2,p.1)
structure Faces where
  x : Face
  y : Face
  z : Face

def Faces.slope (g : Faces) (b p : Point) :=
  -(b.1*g.x.f p + b.2.1*g.y.f (rot p) + b.2.2*g.z.f (rot (rot p)))

def Faces.push (g : Faces) (a : Point) (s : ℝ) (hs : 0 < s) : Faces :=
  ⟨g.x.push a s hs,g.y.push (rot a) s hs,g.z.push (rot (rot a)) s hs⟩

theorem Faces.convolve (g : Faces) (a p b : Point) (s : ℝ) (hs : 0 < s) :
    Integrable (fun x => pdf 0 s x * g.slope b (move p a x)) ∧
    (∫ x, pdf 0 s x * g.slope b (move p a x)) = (g.push a s hs).slope b p := by
  obtain ⟨hx,ex⟩ := g.x.convolve a p s hs
  obtain ⟨hy,ey⟩ := g.y.convolve (rot a) (rot p) s hs
  obtain ⟨hz,ez⟩ := g.z.convolve (rot (rot a)) (rot (rot p)) s hs
  have eq (r : ℝ) : pdf 0 s r * g.slope b (move p a r) =
      -(b.1*(pdf 0 s r * g.x.f (move p a r)) +
       b.2.1*(pdf 0 s r * g.y.f (move (rot p) (rot a) r)) +
       b.2.2*(pdf 0 s r * g.z.f (move (rot (rot p)) (rot (rot a)) r))) := by
    unfold slope rot move
    dsimp only
    ring
  simp_rw [eq]
  have i := (hx.const_mul b.1).add (hy.const_mul b.2.1)
  refine ⟨(i.add (hz.const_mul b.2.2)).neg,?_⟩
  simp only [Pi.add_def] at i
  rw [integral_neg,integral_add i (hz.const_mul _),
      integral_add (hx.const_mul _) (hy.const_mul _),integral_const_mul,integral_const_mul,
      integral_const_mul,ex,ey,ez]
  rfl

structure System where
  model : Model
  g : Faces
  deriv : ∀ p b t, HasDerivAt (fun x => model.f (move p b x)) (g.slope b (move p b t)) t

def start (v u w : ℝ) (hv : 0 < v) (hu : 0 < u) (hw : 0 < w) : System where
  model := base v u w hv hu hw
  g := ⟨⟨v,hv,0,0,⟨u,0,w,hu,hw⟩⟩,⟨u,hu,0,0,⟨w,0,v,hw,hv⟩⟩,⟨w,hw,0,0,⟨v,0,u,hv,hu⟩⟩⟩
  deriv p b t := by
    convert (cdf_derivative hv p.1 b.1 t).mul
      ((cdf_derivative hu p.2.1 b.2.1 t).mul (cdf_derivative hw p.2.2 b.2.2 t)) using 1
    simp only [Faces.slope,Face.f,rot,move,zero_mul,sub_zero,base_eval]
    ring

theorem Faces.bdd (g : Faces) (b : Point) :
    ∃ C, ∀ p, ‖g.slope b p‖ ≤ C := by
  refine ⟨‖b.1‖*(√(2 * Real.pi * g.x.v))⁻¹ + ‖b.2.1‖*(√(2 * Real.pi * g.y.v))⁻¹ +
    ‖b.2.2‖*(√(2 * Real.pi * g.z.v))⁻¹,fun p => ?_⟩
  unfold slope
  rw [norm_neg]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (g.x.bound _) (norm_nonneg _)))
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (g.y.bound _) (norm_nonneg _)))))
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (g.z.bound _) (norm_nonneg _))))

def push (M : System) (a : Point) (s : ℝ) (hs : 0 < s) : System where
  model := Orthant.add M.model a s hs
  g := M.g.push a s hs
  deriv p b t := by
    let F (x y : ℝ) := pdf 0 s y * M.model.f (move (move p b x) a y)
    let D (x y : ℝ) := pdf 0 s y * M.g.slope b (move (move p b x) a y)
    have hi (x : ℝ) : Integrable (F x) := M.model.integrable a _ s hs
    obtain ⟨C,hC⟩ := M.g.bdd b
    have d (y x : ℝ) : HasDerivAt (fun x => F x y) (D x y) x := by
      have h (z : ℝ) : move (move p b z) a y = move (move p a y) b z := by
        simp only [move]
        exact Prod.ext (add_right_comm _ _ _) (Prod.ext (add_right_comm _ _ _) (add_right_comm _ _ _))
      unfold F D
      simp_rw [h]
      exact (M.deriv _ _ _).const_mul _
    have h := M.g.convolve a (move p b t) b s hs
    have e := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := D) (x₀ := t) (show 0 < (1:ℝ) by norm_num)
      (Filter.Eventually.of_forall fun x => (hi x).aestronglyMeasurable)
      (hi t) h.1.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y x _ => by
        unfold D
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _))
      ((integrable 0 hs).norm.mul_const C)
      (Filter.Eventually.of_forall fun y x _ => d y x)
    rw [← h.2]
    exact e.2

theorem System.stein (M : System) (a p : Point) (s : ℝ) (hs : 0 < s) :
    Integrable (fun x => pdf 0 s x*x*M.model.f (move p a x)) ∧
    (∫ x, pdf 0 s x*x*M.model.f (move p a x)) = s*(M.g.push a s hs).slope a p := by
  have i : Integrable (fun x => pdf 0 s x*x*M.model.f (move p a x)) := by
    simp_rw [mul_comm (pdf _ _ _ * _)]
    refine (first hs).1.bdd_mul
      (M.model.meas.comp (show Measurable (move p a) by unfold move; fun_prop)).aestronglyMeasurable
      ⟨1,fun x => ?_⟩
    rw [Real.norm_of_nonneg (M.model.bounds _).1.le]
    exact (M.model.bounds _).2
  obtain ⟨hi,he⟩ := M.g.convolve a p a s hs
  refine ⟨i,?_⟩
  have e := integral_mul_deriv_eq_deriv_mul_of_integrable (pdf_derivative hs) (M.deriv p a)
    (by simp only [Pi.mul_def,mul_assoc];exact hi.const_mul _) i
    (by simp only [Pi.mul_def,mul_assoc];exact (M.model.integrable a p s hs).const_mul _)
  simp_rw [mul_assoc (-s)] at e
  rw [integral_const_mul,he] at e
  linarith

structure Stats where
  sys : System
  cov : Point

def initial (v u w : ℝ) (hv : 0 < v) (hu : 0 < u) (hw : 0 < w) : Stats :=
  ⟨start v u w hv hu hw, (0,0,0)⟩

def extend (M : Stats) (a : Point) (d s : ℝ) (hs : 0 < s) : Stats :=
  ⟨push M.sys a s hs, move M.cov a (d*s)⟩

variable {α : Type} {e : Option (D α)} {k : ℝ → Option (D α)} {f : α → ℝ}

def Reads (e : Option (D α)) (f : α → ℝ) (M : Stats) (p : Point) (c : ℝ) :=
  pair e f = some (c * M.sys.model.f p + M.sys.g.slope M.cov p)

theorem leaf (v u w : ℝ) (hv : 0 < v) (hu : 0 < u) (hw : 0 < w) (p q r : ℝ)
    (x : α) (f : α → ℝ) :
    Reads (some (.scale (cdf p v 0 * (cdf q u 0 * (cdf r w 0 * 1))) (.dirac x))) f
      (initial v u w hv hu hw) (p,q,r) (f x) := by
  change some (cdf p v 0 * (cdf q u 0 * (cdf r w 0 * 1)) * f x) =
    some (f x * (cdf p v 0 * (cdf q u 0 * cdf r w 0)) + Faces.slope _ (0,0,0) _)
  simp [Faces.slope,mul_comm]

theorem reduce {M : Stats} {p : Point} {m : ℝ} (x y z c : ℝ)
    (hx : p.1 = x) (hy : p.2.1 = y) (hz : p.2.2 = z) (hm : m = c)
    (h : Reads e f M (x,y,z) c) : Reads e f M p m := by
  have eq : p = (x,y,z) := Prod.ext hx (Prod.ext hy hz)
  exact eq.symm ▸ hm.symm ▸ h

theorem step (m s : ℝ) (hs : 0 < s) (p : Point) (c : ℝ) (a : Point) (d : ℝ) (M : Stats)
    (h : ∀ z, Reads (k z) f M (move p a (z-m)) (c+d*(z-m))) :
    Reads (bindValue (Convolution.law (pdf m s)) (some k)) f (extend M a d s hs) p c := by
  unfold Reads at *
  rw [pairing]
  simp_rw [h]
  let g (x : ℝ) := c * (pdf 0 s x * M.sys.model.f (move p a x)) +
    d * (pdf 0 s x*x*M.sys.model.f (move p a x)) + pdf 0 s x * M.sys.g.slope M.cov (move p a x)
  have i := M.sys.model.integrable a p s hs
  obtain ⟨hi,ht⟩ := M.sys.stein a p s hs
  obtain ⟨ji,jt⟩ := M.sys.g.convolve a p M.cov s hs
  have l := (i.const_mul c).add (hi.const_mul d)
  have ig : Integrable g := l.add ji
  have eq (x : ℝ) : pdf m s x *
      ((c+d*(x-m))*M.sys.model.f (move p a (x-m)) + M.sys.g.slope M.cov (move p a (x-m)))
      = g (x-m) := by
    rw [show pdf m s x = pdf 0 s (x-m) by simp [pdf]]
    unfold g
    ring
  change partialIntegral volume (fun x => some (pdf m s x * _)) = _
  simp_rw [eq]
  rw [Convolution.partial_of_integrable (ig.comp_sub_right m),integral_sub_right_eq_self g m]
  simp only [Pi.add_def] at l
  unfold g
  rw [integral_add l ji,integral_add (i.const_mul c) (hi.const_mul d),
      integral_const_mul,integral_const_mul,ht,jt]
  change some (_ + _ + _) = some
    (c*(∫ x, pdf 0 s x * M.sys.model.f (move p a x)) +
      (M.sys.g.push a s hs).slope (move M.cov a (d*s)) p)
  congr 1
  simp only [Faces.slope,move]
  ring

def Face.center (t : Face) := pdf 0 t.v 0 * t.j.prob
def value (M : Stats) (c : ℝ) :=
  let g := M.sys.g
  c - (M.cov.1*g.x.center + M.cov.2.1*g.y.center + M.cov.2.2*g.z.center) /
    probability M.sys.model

theorem finish (M : Stats) (c : ℝ) (h : Reads e f M (0,0,0) c) :
    pair (scaleValue (some (probability M.sys.model)⁻¹) e) f = some (value M c) := by
  have eq : pair (scaleValue (some (probability M.sys.model)⁻¹) e) f =
      Value.mul (some (probability M.sys.model)⁻¹) (pair e f) := by cases e <;> rfl
  rw [eq,h,centered]
  change some ((probability M.sys.model)⁻¹ * (c*probability M.sys.model +
    M.sys.g.slope M.cov (0,0,0))) = _
  have hp : 0 < probability M.sys.model := by
    rw [← centered]; exact (M.sys.model.bounds _).1
  simp only [value,Faces.slope,Face.f,Face.center,rot,mul_zero,sub_zero,Joint.center]
  congr 1
  field_simp
  ring

#qsym_check_axioms leaf
#qsym_check_axioms reduce
#qsym_check_axioms step
#qsym_check_axioms finish

end QSym.Distribution.Gaussian.Orthant.Triple
