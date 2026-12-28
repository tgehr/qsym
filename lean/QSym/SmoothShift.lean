import QSym.GaussianAffine
import QSym.MixtureSpline
import QSym.MixedConvolution
import QSym.DistributionErrorIntegral
import QSym.DistributionBindObservation

/-!
A smooth probability density can be averaged over an affine image of an
independent uniform draw by taking endpoint differences of its primitive.
Carrying the entire family of primitives makes this operation compositional.
We only exchange integrals when observing bounded measurable output tests.
-/
noncomputable section
namespace QSym.Distribution.SmoothShift
open MeasureTheory
open StepSource.HasPrimitive

structure Profile where
  center : ℝ
  p : ℕ → ℝ → ℝ
  continuous : Continuous (p 0)
  integrable : Integrable (p 0)
  unit : (∫ z, p 0 z) = 1
  primitive : ∀ n x, HasDerivAt (p (n+1)) (p n x) x

def normalAt (v : ℝ) : ℕ → ℝ → ℝ
  | 0 => Gaussian.pdf 0 v
  | n+1 => fun x => (√(2*v))^n * (1/2 : ℝ) *
      ((errorPair n).1 (some (x / √(2*v)))).getD 0

def normal (v : ℝ) (hv : 0 < v) : Profile where
  center := 0
  p := normalAt v
  continuous := by rw [normalAt]; unfold Gaussian.pdf; fun_prop
  integrable := Gaussian.integrable 0 hv
  unit := Gaussian.integral 0 hv
  primitive := by
    intro n x
    cases n with
    | zero =>
      have e : normalAt v 1 = Gaussian.primitive 0 v := by
        funext u
        simp [normalAt, Gaussian.primitive, errorPair, StepSource.erf_apply]
      rw [e]
      exact Gaussian.hasDerivAt_primitive 0 hv x
    | succ n =>
      obtain ⟨f,g,hf,hg,_,dg⟩ := errorIterate n
      let w := √(2*v)
      have hw : w ≠ 0 := by unfold w; positivity
      have e : normalAt v (n+2) = fun u => w^(n+1)*(1/2)*g (u / w) := by
        funext u
        change w^(n+1)*(1/2)*((errorPair n).2 (some (u/w))).getD 0 = _
        rw [hg]; rfl
      have d := ((dg (x/w)).comp x ((hasDerivAt_id' x).div_const w)).const_mul (w^(n+1)*(1/2))
      rw [e]
      simp only [normalAt, hf]
      change HasDerivAt _ (w^n*(1/2)*f (x/w)) x
      convert d using 1
      rw [pow_succ]
      field_simp
      ring

def average (p : Profile) (a b c : ℝ) (n : ℕ) (z : ℝ) :=
  (b-a)⁻¹ * c⁻¹ * (p.p (n+1) (z - c*a) - p.p (n+1) (z - c*b))

private theorem average_integral (p : Profile) {a b c : ℝ} (hab : a < b) (hc : c ≠ 0) (z : ℝ) :
    (∫ x, Uniform.pdf a b x * p.p 0 (z - c*x)) = average p a b c 0 z := by
  let F := fun x => (-c)⁻¹ * p.p 1 (z - c*x)
  have d (x : ℝ) : HasDerivAt F (p.p 0 (z - c*x)) x := by
    have h : HasDerivAt (fun u => z - c*u) (-c) x := by
      simpa using ((hasDerivAt_id' x).const_mul c).const_sub z
    convert ((p.primitive 0 _).comp x h).const_mul (-c)⁻¹ using 1
    field_simp
  have H : Continuous (fun x => p.p 0 (z - c*x)) :=
    p.continuous.comp (by fun_prop : Continuous (fun x => z - c*x))
  rw [Uniform.pairing hab.le (fun x => p.p 0 (z - c*x)),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x) (H.intervalIntegrable _ _)]
  simp only [average, F, inv_neg]
  ring

private theorem joint (p : Profile) (a b c m : ℝ) :
    Integrable (Function.uncurry fun x z => Uniform.pdf a b x * p.p 0 (z - (c*x+m)))
      (volume.prod volume) := by
  let g (x z : ℝ) := Uniform.pdf a b x * p.p 0 (z - (c*x+m))
  have mg : Measurable (Function.uncurry g) :=
    ((Uniform.measurable a b).comp measurable_fst).mul
      (p.continuous.measurable.comp (measurable_snd.sub
        ((measurable_const.mul measurable_fst).add measurable_const)))
  refine (integrable_prod_iff mg.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · exact Filter.Eventually.of_forall fun x =>
      (p.integrable.comp_sub_right (c*x+m)).const_mul (Uniform.pdf a b x)
  · refine ((Uniform.integrable a b).norm.mul_const (∫ z, ‖p.p 0 z‖)).congr
      (Filter.Eventually.of_forall fun x => ?_)
    simp only [Function.uncurry, g, norm_mul, integral_const_mul]
    rw [integral_sub_right_eq_self (fun z => ‖p.p 0 z‖) (c*x+m)]

def slide (p : Profile) (a b c : ℝ) (hab : a < b) (hc : c ≠ 0) : Profile where
  center := c*((a+b)/2) + p.center
  p := average p a b c
  continuous := by
    have h : Continuous (p.p 1) := continuous_iff_continuousAt.mpr
      fun x => (p.primitive 0 x).continuousAt
    unfold average
    fun_prop
  integrable := by
    refine (joint p a b c 0).integral_prod_right.congr (Filter.Eventually.of_forall fun z => ?_)
    simp only [Function.uncurry, add_zero]
    exact average_integral p hab hc z
  unit := by
    have e : average p a b c 0 = fun z => ∫ x, Uniform.pdf a b x * p.p 0 (z - (c*x+0)) := by
      funext z; simp only [add_zero]; exact (average_integral p hab hc z).symm
    rw [e, ← integral_integral_swap (f := fun x z => Uniform.pdf a b x * p.p 0 (z - (c*x+0)))
      (joint p a b c 0)]
    simp_rw [integral_const_mul, integral_sub_right_eq_self (p.p 0), p.unit]
    rw [Uniform.pairing hab.le (fun _ => 1), intervalIntegral.integral_const,
      smul_eq_mul, mul_one, inv_mul_cancel₀ (sub_ne_zero.mpr hab.ne')]
  primitive := by
    intro n x
    have d (u : ℝ) : HasDerivAt (fun z => p.p (n+2) (z - c*u)) (p.p (n+1) (x - c*u)) x := by
      simpa using (p.primitive (n+1) (x - c*u)).comp x ((hasDerivAt_id' x).sub_const (c*u))
    exact ((d a).sub (d b)).const_mul ((b-a)⁻¹ * c⁻¹)


def bounded (f : ℝ → ℝ) := Measurable f ∧ ∃ C, ∀ z, ‖f z‖ ≤ C

def pair (d : Option (D ℝ)) (f : ℝ → ℝ) :=
  d.bind fun a => integrate a (fun z => some (f z))

def test (p : Profile) (m : ℝ) (f : ℝ → ℝ) := ∫ z, p.p 0 (z-m) * f z

def law (p : Profile) (m : ℝ) := Convolution.law (fun z => p.p 0 (z-m))

/-- Carry the requested output coefficient through nested returns. A change
of scale is applied only once, at the independent inputs. -/
def HasLaw (d : Option (D ℝ)) (p : Profile) (m : ℝ) (gain : ℝ := 1) : Prop :=
  (∀ f, bounded f → pair d (fun x => f (gain*x)) = some (test p m f)) ∧
    ∀ t, pair d (fun x => gain*x+t) = some (m+p.center+t)

/-- Sampling a real-valued program as a translation moves one family
of densities to another. This is a statement only about terminal tests. -/
def Shifts (d : Option (D ℝ)) (c : ℝ) (p q : Profile) (m : ℝ) : Prop :=
  (∀ t f, bounded f → pair d (fun x => test p (c*x+t) f) = some (test q (m+t) f)) ∧
    ∀ t, pair d (fun x => c*x+t) = some (m+(q.center-p.center)+t)

private theorem pair_bind {d : Option (D ℝ)} {k : ℝ → Option (D ℝ)}
    {f g : ℝ → ℝ} (hk : ∀ x, pair (k x) f = some (g x)) :
    pair (GraphFibre.realBindValue d (some k)) f = pair d g := by
  unfold pair at *
  rw [GraphFibre.realBind_total]
  cases d with
  | none => rfl
  | some d =>
    exact (integrate_bind d k (fun z => some (f z))).trans
      (congrArg (integrate d) (funext hk))

theorem Shifts.uniform (a b c : ℝ) (hab : a < b) (hc : c ≠ 0) {p : Profile}
    : Shifts (Convolution.law (Uniform.pdf a b)) c p (slide p a b c hab hc) 0 := by
  constructor
  case right =>
    intro t
    have h := Uniform.Spline.Input.affine (d := .uniform a b) hab (fun x => c*x+t)
      (fun x => by ring)
    change _ = some (0 + (c*((a+b)/2)+p.center-p.center)+t)
    rw [zero_add, add_sub_cancel_right]
    exact h
  intro t f hf
  let h (x z : ℝ) := (Uniform.pdf a b x * p.p 0 (z - (c*x+t))) * f z
  have hi : Integrable (Function.uncurry h) (volume.prod volume) := by
    obtain ⟨mf, C, hC⟩ := hf
    exact ((joint p a b c t).bdd_mul (mf.comp measurable_snd).aestronglyMeasurable
      ⟨C, fun v => hC v.2⟩).congr (Filter.Eventually.of_forall fun _ => mul_comm _ _)
  have eq (x : ℝ) : Uniform.pdf a b x * test p (c*x+t) f = ∫ z, h x z := by
    simp only [h, test, mul_assoc, integral_const_mul]
  change partialIntegral volume (fun x => some (Uniform.pdf a b x * test p (c*x+t) f)) = _
  simp_rw [eq]
  rw [Convolution.partial_of_integrable (u := fun x => ∫ z, h x z) hi.integral_prod_left,
    integral_integral_swap (f := h) hi]
  simp only [h, test, zero_add, integral_mul_const]
  apply congrArg some
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun z => ?_
  simp only [show ∀ x, z - (c*x+t) = z-t-c*x from fun x => by ring]
  rw [average_integral p hab hc]
  rfl

/-- A translated row is identified on the original sampling coordinate.
This step retains the pointwise equality of the mask, including endpoints. -/
def translated (a b s : ℝ) (x : ℝ) := Uniform.pdf a b (x-s)

theorem weight (a b s : ℝ) {w : ℝ → Option ℝ}
    (h : ∀ x, w (x+s) = some (Uniform.pdf a b x)) :
    ∀ x, w x = some (translated a b s x) := by
  intro x; simpa only [sub_add_cancel, translated] using h (x-s)

/-- Displacing a conditional uniform changes its affine location.
Its primitive and the length of the averaging interval are unchanged. -/
theorem Shifts.moving (a b c s : ℝ) (hab : a < b) (hc : c ≠ 0)
    {p : Profile} {m : ℝ} (eq : c*s = m) :
    Shifts (Convolution.law (translated a b s)) c p (slide p a b c hab hc) m := by
  subst m
  have move (f : ℝ → ℝ) :
      pair (Convolution.law (translated a b s)) f =
      pair (Convolution.law (Uniform.pdf a b)) (fun x => f (x+s)) := by
    have e := StepSource.partialIntegral_scaled (one_ne_zero : (1:ℝ) ≠ 0) (-s)
      (fun x => some (Uniform.pdf a b (x-s)*f x))
    simp only [abs_one, Value.mul_one_left, one_mul, sub_neg_eq_add, add_sub_cancel_right] at e
    exact e.symm
  have h := Shifts.uniform a b c hab hc (p := p)
  constructor
  · intro t f hf
    rw [move]
    simp_rw [mul_add,add_assoc]
    simpa only [zero_add] using h.1 (c*s+t) f hf
  · intro t
    rw [move]
    simp_rw [mul_add,add_assoc]
    rw [h.2]; congr 1; ring

#qsym_check_axioms weight
#qsym_check_axioms Shifts.moving

theorem Shifts.point {c x m : ℝ} {p : Profile} (e : c*x = m) :
    Shifts (some (.dirac x)) c p p m := by
  subst m; constructor
  · intro t f _; rfl
  · intro t; rw [sub_self, add_zero]; rfl

theorem Shifts.bind {d : Option (D ℝ)} {k : ℝ → Option (D ℝ)}
    {p q r : Profile} {c m : ℝ} (a b s : ℝ) (eq : s+b = m)
    (hd : Shifts d a q r s) (hk : ∀ x, Shifts (k x) c p q (a*x+b)) :
    Shifts (GraphFibre.realBindValue d (some k)) c p r m := by
  subst m
  constructor
  · intro t f hf
    rw [pair_bind (fun x => (hk x).1 t f hf)]
    simp_rw [add_assoc]
    exact hd.1 (b+t) f hf
  · intro t
    rw [pair_bind (fun x => (hk x).2 t)]
    simp_rw [add_assoc]
    rw [hd.2]; congr 1; ring

theorem HasLaw.bind {d : Option (D ℝ)} {k : ℝ → Option (D ℝ)}
    {p q : Profile} {m gain : ℝ} (a b s : ℝ) (eq : s+b = m)
    (hd : Shifts d a p q s) (hk : ∀ x, HasLaw (k x) p (a*x+b) gain) :
    HasLaw (GraphFibre.realBindValue d (some k)) q m gain := by
  subst m
  constructor
  · intro f hf
    rw [pair_bind (fun x => (hk x).1 f hf)]
    exact hd.1 b f hf
  · intro t
    rw [pair_bind (fun x => (hk x).2 t)]
    simp_rw [add_assoc]
    rw [hd.2]; congr 1; ring

theorem HasLaw.affine {d : Option (D ℝ)} {k : ℝ → Option (D ℝ)}
    {p : Profile} {m gain : ℝ} (a b s : ℝ) (eq : s+b = m) (hd : HasLaw d p s a)
    (hk : ∀ x, ∃ y, k x = some (.dirac y) ∧ gain*y = a*x+b) :
    HasLaw (GraphFibre.realBindValue d (some k)) p m gain := by
  subst m
  have push (f : ℝ → ℝ) (x : ℝ) :
      pair (k x) (fun y => f (gain*y)) = some (f (a*x+b)) := by
    obtain ⟨y,ey,hy⟩ := hk x
    rw [ey, ← hy]; rfl
  constructor
  case right =>
    intro t
    rw [pair_bind (push (fun y => y+t))]
    simp_rw [add_assoc]
    rw [hd.2]; congr 1; ring
  intro f hf
  rw [pair_bind (push f), hd.1 (fun x => f (x+b)) ⟨hf.1.comp (measurable_id.add measurable_const),
    by obtain ⟨C,hC⟩ := hf.2; exact ⟨C, fun x => hC (x+b)⟩⟩]
  unfold test
  rw [← integral_add_right_eq_self (fun z => p.p 0 (z-(s+b)) * f z) b]
  simp only [add_sub_add_right_eq_sub]

private theorem pair_density {g f : ℝ → ℝ} (hg : Integrable g) (hf : bounded f) :
    pair (Convolution.law g) f = some (∫ x, g x * f x) := by
  exact Convolution.partial_of_integrable (u := fun x => g x * f x)
    ((hg.bdd_mul hf.1.aestronglyMeasurable hf.2).congr (Filter.Eventually.of_forall fun _ => mul_comm _ _))

theorem HasLaw.normal (m v : ℝ) (hv : 0 < v) :
    HasLaw (Convolution.law (Gaussian.pdf m v)) (normal v hv) m := by
  simp only [HasLaw, one_mul]
  constructor
  case right =>
    intro t
    change _ = some (m+0+t)
    rw [add_zero]
    exact Gaussian.shift_mean m hv t
  intro f hf
  rw [pair_density (Gaussian.integrable _ hv) hf]
  simp only [test, SmoothShift.normal, normalAt, Gaussian.pdf, sub_zero]

theorem HasLaw.scaled (m v a : ℝ) {s w : ℝ} (hv : 0 < v) (ha : a ≠ 0)
    {hw : 0 < w} (hs : a*m = s) (he : a^2*v = w) :
    HasLaw (Convolution.law (Gaussian.pdf m v)) (SmoothShift.normal w hw) s a := by
  subst s w
  have e (f : ℝ → ℝ) : pair (Convolution.law (Gaussian.pdf m v)) (fun x => f (a*x)) =
      pair (Convolution.law (Gaussian.pdf (a*m) (a^2*v))) f := by
    have h := Gaussian.Affine.change_axis m 0 hv ha (fun y => some (f y))
    simp only [add_zero] at h
    exact h
  have h := HasLaw.normal (a*m) (a^2*v) hw
  simp only [HasLaw, one_mul] at h
  exact ⟨fun f hf => (e f).trans (h.1 f hf), fun t => (e (fun x => x+t)).trans (h.2 t)⟩

theorem report {d : Option (D ℝ)} {p : Profile} {m : ℝ} (h : HasLaw d p m) :
    BoundedEq d (law p m) := by
  intro f hf hb
  simp only [HasLaw, one_mul] at h
  exact (h.1 f ⟨hf,hb⟩).trans (pair_density (p.integrable.comp_sub_right m) ⟨hf,hb⟩).symm

theorem conserved (p : Profile) (m : ℝ) : massValue (law p m) = some 1 := by
  change pair (Convolution.law (fun z => p.p 0 (z-m))) (fun _ => 1) = some 1
  rw [pair_density (p.integrable.comp_sub_right m) ⟨measurable_const, ‖(1:ℝ)‖, fun _ => le_rfl⟩]
  simp only [mul_one, integral_sub_right_eq_self (p.p 0), p.unit]


open Uniform.Spline

def groupLaw (v : ℝ) (n : ℕ) (width lower : ℝ) :=
  Convolution.law (fun z => alternating n
    (fun k => normalAt v n (z-lower-k*width)) / width^n)

def Grouped (p : Profile) (v : ℝ) (n : ℕ) (width lower : ℝ) : Prop :=
  ∀ j z, p.p j z = alternating n
    (fun k => normalAt v (j+n) (z-lower-k*width)) / width^n

theorem Grouped.base {v w l : ℝ} {hv : 0 < v} (hl : l = 0) :
    Grouped (normal v hv) v 0 w l := by
  intro j z
  simp [alternating, hl, normal]

private theorem endpoints (p : Profile) {a b c w : ℝ} (hab : a < b) (hc : c ≠ 0)
    (hw : w = |c| *(b-a)) (j : ℕ) (z : ℝ) :
    average p a b c j z =
      (p.p (j+1) (z-min (c*a) (c*b)) - p.p (j+1) (z-min (c*a) (c*b)-w)) / w := by
  subst w
  unfold average
  rcases lt_or_gt_of_ne hc with h|h
  · rw [min_eq_right (mul_le_mul_of_nonpos_left hab.le h.le), abs_of_neg h,
        show z-c*b- -c*(b-a) = z-c*a by ring, div_eq_mul_inv, mul_inv, inv_neg]
    ring
  · rw [min_eq_left (mul_le_mul_of_nonneg_left hab.le h.le), abs_of_pos h,
        show z-c*a-c*(b-a) = z-c*b by ring, div_eq_mul_inv, mul_inv]
    ring

theorem Grouped.step {p : Profile} {v w l a b c : ℝ} {hab : a < b} {hc : c ≠ 0} {n : ℕ}
    (hw : w = |c| *(b-a)) (h : Grouped p v n w (l-min (c*a) (c*b))) :
    Grouped (slide p a b c hab hc) v (n+1) w l := by
  intro j z
  change average p a b c j z = _
  rw [endpoints p hab hc hw, h, h, alternating_succ, pow_succ]
  have h₁ : z-min (c*a) (c*b)-(l-min (c*a) (c*b)) = z-l := by ring
  have h₂ (k : ℕ) : z-min (c*a) (c*b)-w-(l-min (c*a) (c*b))-k*w =
      z-l-(↑(k+1 : ℕ))*w := by push_cast; ring
  simp_rw [h₁, h₂, show j+1+n = j+(n+1) by omega]
  ring

theorem group_eq (p : Profile) (m : ℝ) {v w l : ℝ} {n : ℕ}
    (h : Grouped p v n w (l-m)) : groupLaw v n w l = law p m := by
  unfold groupLaw law
  apply congrArg Convolution.law
  funext z
  rw [h 0 (z-m), zero_add, show z-m-(l-m) = z-l by ring]

#qsym_check_axioms Grouped.base
#qsym_check_axioms Grouped.step
#qsym_check_axioms group_eq


theorem Grouped.extend {p : Profile} {v w l a b c t : ℝ} {hab : a < b} {hc : c ≠ 0} {n : ℕ}
    (e : (0 < c ∧ w = c*(b-a) ∧ t+c*a = l) ∨ (c < 0 ∧ w = -c*(b-a) ∧ t+c*b = l))
    (h : Grouped p v n w t) : Grouped (slide p a b c hab hc) v (n+1) w l := by
  rcases e with ⟨h',rfl,rfl⟩|⟨h',rfl,rfl⟩
  · apply Grouped.step (by rw [abs_of_pos h'])
    rwa [min_eq_left (mul_le_mul_of_nonneg_left hab.le h'.le), add_sub_cancel_right]
  · apply Grouped.step (by rw [abs_of_neg h'])
    rwa [min_eq_right (mul_le_mul_of_nonpos_left hab.le h'.le), add_sub_cancel_right]

theorem HasLaw.atCenter {d p m t s} (eq : m = t) (h : HasLaw d p m s) :
    HasLaw d p t s := eq ▸ h

theorem Shifts.atCenter {d c p q m t} (eq : m = t) (h : Shifts d c p q m) :
    Shifts d c p q t := eq ▸ h

structure Result (d out : Option (D ℝ)) (r : ℝ) : Prop where
  law : BoundedEq d out
  mass : massValue out = some 1
  mean : ConditionalMean d (fun x => x) r

theorem finish (p : Profile) (m : ℝ) {d out : Option (D ℝ)} {r : ℝ} (h : HasLaw d p m)
    (he : out = law p m) (hr : m+p.center = r) : Result d out r := by
  subst out r
  refine ⟨report h, conserved p m, 1, one_pos, (report h).mass.trans (conserved p m), ?_⟩
  simpa only [add_zero, one_mul, pair] using h.2 0

#qsym_check_axioms Grouped.extend
#qsym_check_axioms HasLaw.normal
#qsym_check_axioms HasLaw.bind
#qsym_check_axioms HasLaw.affine
#qsym_check_axioms HasLaw.scaled
#qsym_check_axioms Shifts.uniform
#qsym_check_axioms Shifts.point
#qsym_check_axioms Shifts.bind
#qsym_check_axioms finish
end QSym.Distribution.SmoothShift
