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
namespace QSym.Distribution.Smooth
open MeasureTheory
open StepSource.HasPrimitive

structure Profile where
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

def HasLaw (d : Option (D ℝ)) (p : Profile) (m : ℝ) : Prop :=
  ∀ f, bounded f → pair d f = some (test p m f)

/-- Sampling a real-valued program as a translation moves one family
of densities to another. This is a statement only about terminal tests. -/
def Shifts (d : Option (D ℝ)) (c : ℝ) (p q : Profile) (m : ℝ) : Prop :=
  ∀ t f, bounded f → pair d (fun x => test p (c*x+t) f) = some (test q (m+t) f)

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
    {w : ℝ → Option ℝ} (hw : ∀ x, w x = some (Uniform.pdf a b x)) :
    Shifts (weightValue (some w) lebesgueValue) c p (slide p a b c hab hc) 0 := by
  rw [Convolution.weight_law hw]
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

theorem Shifts.point {c x m : ℝ} {p : Profile} (e : c*x = m) :
    Shifts (some (.dirac x)) c p p m := by
  subst m; intro t f _; rfl

theorem Shifts.bind {d : Option (D ℝ)} {k : ℝ → Option (D ℝ)}
    {p q r : Profile} {c m : ℝ} (a b s : ℝ) (eq : s+b = m)
    (hd : Shifts d a q r s) (hk : ∀ x, Shifts (k x) c p q (a*x+b)) :
    Shifts (GraphFibre.realBindValue d (some k)) c p r m := by
  subst m
  intro t f hf
  rw [pair_bind (fun x => hk x t f hf)]
  simp_rw [add_assoc]
  exact hd (b+t) f hf

theorem HasLaw.bind {d : Option (D ℝ)} {k : ℝ → Option (D ℝ)}
    {p q : Profile} {m : ℝ} (a b s : ℝ) (eq : s+b = m)
    (hd : Shifts d a p q s) (hk : ∀ x, HasLaw (k x) p (a*x+b)) :
    HasLaw (GraphFibre.realBindValue d (some k)) q m := by
  subst m
  intro f hf
  rw [pair_bind (fun x => hk x f hf)]
  exact hd b f hf

theorem HasLaw.translate {d : Option (D ℝ)} {k : ℝ → Option (D ℝ)}
    {p : Profile} {m : ℝ} (b s : ℝ) (eq : s+b = m) (hd : HasLaw d p s)
    (hk : ∀ x, k x = some (.dirac (x+b))) :
    HasLaw (GraphFibre.realBindValue d (some k)) p m := by
  subst m
  intro f hf
  have h : ∀ x, pair (k x) f = some (f (x+b)) := by intro x; rw [hk]; rfl
  rw [pair_bind h, hd (fun x => f (x+b)) ⟨hf.1.comp (measurable_id.add measurable_const),
    by obtain ⟨C,hC⟩ := hf.2; exact ⟨C, fun x => hC (x+b)⟩⟩]
  unfold test
  rw [← integral_add_right_eq_self (fun z => p.p 0 (z-(s+b)) * f z) b]
  simp only [add_sub_add_right_eq_sub]

private theorem pair_density {g f : ℝ → ℝ} (hg : Integrable g) (hf : bounded f) :
    pair (Convolution.law g) f = some (∫ x, g x * f x) := by
  exact Convolution.partial_of_integrable (u := fun x => g x * f x)
    ((hg.bdd_mul hf.1.aestronglyMeasurable hf.2).congr (Filter.Eventually.of_forall fun _ => mul_comm _ _))

theorem HasLaw.normal (v : ℝ) (hv : 0 < v) {w : ℝ → Option ℝ} {m : ℝ}
    (hw : ∀ x, w x = some (Gaussian.pdf m v x)) :
    HasLaw (weightValue (some w) lebesgueValue) (normal v hv) m := by
  rw [Convolution.weight_law hw]
  intro f hf
  rw [pair_density (Gaussian.integrable _ hv) hf]
  simp only [test, Smooth.normal, normalAt, Gaussian.pdf, sub_zero]

theorem report {d : Option (D ℝ)} {p : Profile} {m : ℝ} (h : HasLaw d p m) :
    BoundedEq d (law p m) := by
  intro f hf hb
  exact (h f ⟨hf,hb⟩).trans (pair_density (p.integrable.comp_sub_right m) ⟨hf,hb⟩).symm

theorem conserved (p : Profile) (m : ℝ) : massValue (law p m) = some 1 := by
  change pair (Convolution.law (fun z => p.p 0 (z-m))) (fun _ => 1) = some 1
  rw [pair_density (p.integrable.comp_sub_right m) ⟨measurable_const, ‖(1:ℝ)‖, fun _ => le_rfl⟩]
  simp only [mul_one, integral_sub_right_eq_self (p.p 0), p.unit]
end QSym.Distribution.Smooth
