import QSym.GaussianAffine
import QSym.ImageDensity
import QSym.DistributionBindObservation

/-! Isotropic quadratic images of independent Gaussian coordinates.
Deterministic maps of the individual coordinates can precede the final
projection. Only their composite has to be a squared radius. -/

noncomputable section
namespace QSym.Distribution.Gaussian.Radius
open MeasureTheory Set Convolution GraphFibre

def density (v : ℝ) : ℝ → ℝ := ImageDensity.erlang 0 (2*v)⁻¹ false

theorem mass {v : ℝ} (hv : 0 < v) : massValue (law (density v)) = some 1 :=
  ImageDensity.erlang_mass 0 false (by positivity)

private theorem polar {v : ℝ} (hv : 0 < v) (f : ℝ → ℝ) :
    (∫ p : ℝ × ℝ, pdf 0 v p.1 * pdf 0 v p.2 * f (p.1^2+p.2^2)) =
      ∫ z, density v z * f z := by
  let c := (2 * Real.pi * v)⁻¹
  let k (u : ℝ) := Real.exp (-(2*v)⁻¹*u) * f u
  have h (p : ℝ × ℝ) : pdf 0 v p.1 * pdf 0 v p.2 * f (p.1^2+p.2^2) =
      c * k (p.1^2+p.2^2) := by
    unfold pdf c k
    rw [sub_zero, sub_zero, mul_mul_mul_comm, ← Real.exp_add,
      ← mul_inv, ← sq, Real.sq_sqrt (by positivity), ← mul_add, mul_assoc]
  have e : (fun z => density v z * f z) =
      (Ioi (0 : ℝ)).indicator (fun z => (2*v)⁻¹*k z) := by
    funext z
    by_cases hz : 0 < z <;> simp [density, ImageDensity.erlang, indicator, hz, k, mul_assoc]
  simp_rw [h]
  calc
    _ = (∫ r in Ioi (0 : ℝ), r * (c * k (r^2))) * ∫ θ in Ioo (-Real.pi) Real.pi, (1:ℝ) := by
      rw [← integral_comp_polarCoord_symm, ← setIntegral_prod_mul]
      congr with p : 1
      simp only [polarCoord_symm_apply, smul_eq_mul, mul_one, mul_pow,
        ← mul_add, Real.cos_sq_add_sin_sq]
    _ = _ := by
      simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply,
        univ_inter, smul_eq_mul, mul_one]
      rw [Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos]), ← integral_mul_const,
        e, integral_indicator measurableSet_Ioi, ← integral_comp_rpow_Ioi_of_pos (g := fun z => (2*v)⁻¹*k z) zero_lt_two]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      norm_num [smul_eq_mul, c, Real.rpow_two]
      field_simp
      ring

theorem test {α : Type} [MeasurableSpace α] {μ : Measure α} {p : α → ℝ}
    (hp : Integrable p μ) {g : α → ℝ} (hg : Measurable g) {f : ℝ → ℝ}
    (hf : Measurable f) (hb : ∃ C, ∀ x, ‖f x‖ ≤ C) :
    Integrable (fun x => p x * f (g x)) μ := by
  obtain ⟨C,hC⟩ := hb
  exact (hp.bdd_mul (hf.comp hg).aestronglyMeasurable ⟨C, fun x => hC (g x)⟩).congr
    (Filter.Eventually.of_forall fun x => mul_comm _ _)

/-- Product integration only for total, bounded measurable terminal scores.
The inner integral must exist everywhere for the source bind to be defined. -/
theorem productPair (m n : ℝ) {v w : ℝ} (hv : 0 < v) (hw : 0 < w)
    {f : ℝ → ℝ} (hf : Measurable f) (hb : ∃ C, ∀ x, ‖f x‖ ≤ C)
    (g : ℝ × ℝ → ℝ) (hg : Measurable g) :
    Affine.expect m v (fun x => Affine.expect n w (fun y => some (f (g (x,y))))) =
      some (∫ p : ℝ × ℝ, pdf m v p.1 * pdf n w p.2 * f (g p)) := by
  have hp := integrable m hv
  have hq := integrable n hw
  have hj := test (hp.mul_prod hq) hg hf hb
  have row (x : ℝ) : Affine.expect n w (fun y => some (f (g (x,y)))) =
      some (∫ y, pdf n w y * f (g (x,y))) :=
    partial_of_integrable (test hq (g := fun y => g (x,y)) (by fun_prop) hf hb)
  simp_rw [row]
  have inner := partial_of_integrable hj.integral_prod_left
  rw [Measure.volume_eq_prod, integral_prod _ hj]
  simp only [mul_assoc, integral_const_mul] at inner ⊢
  exact inner

theorem centered {v : ℝ} (hv : 0 < v) {f : ℝ → ℝ}
    (hf : Measurable f) (hb : ∃ C, ∀ x, ‖f x‖ ≤ C) :
    Affine.expect 0 v (fun x => Affine.expect 0 v (fun y => some (f (x^2+y^2)))) =
      ImageDensity.pair (density v) f := by
  have hi : Integrable (density v) := by
    have h := mass hv
    change partialIntegral volume (fun x => some (density v x * 1)) = some 1 at h
    by_contra hn
    simp [partialIntegral, hn] at h
  rw [productPair 0 0 hv hv hf hb (fun p => p.1^2+p.2^2) (by fun_prop), polar hv f]
  exact (partial_of_integrable (test hi (g := fun x => x) measurable_id hf hb)).symm

/-- An image of a Gaussian coordinate, expressed on total test functions. -/
def Image (d : Option (D ℝ)) (φ : ℝ → ℝ) (m v : ℝ) : Prop :=
  ∀ t : ℝ → ℝ, (d.bind fun a => integrate a (fun x => some (t x))) =
    Affine.expect m v (fun x => some (t (φ x)))

theorem draw {p : ℝ → Option ℝ} {m v : ℝ} (hp : ∀ x, p x = some (pdf m v x)) :
    Image (weightValue (some p) lebesgueValue) id m v := by
  rw [weight_law hp]
  intro _
  rfl

theorem Image.bind {d : Option (D ℝ)} {φ : ℝ → ℝ} {m v : ℝ} (hd : Image d φ m v)
    {k : ℝ → Option (D ℝ)} {t u : ℝ → ℝ}
    (hk : ∀ x, (k x).bind (fun a => integrate a (fun y => some (t y))) = some (u x)) :
    ((realBindValue d (some k)).bind fun a => integrate a (fun y => some (t y))) =
      Affine.expect m v (fun x => some (u (φ x))) := by
  rw [realBind_total, ← hd u]
  cases d with
  | none => rfl
  | some a =>
    change (Distribution.bind a k).bind _ = _
    rw [integrate_bind]
    simp_rw [hk]
    rfl

theorem project {d : Option (D ℝ)} {φ : ℝ → ℝ} {m v : ℝ} {k : ℝ → Option (D ℝ)}
    (g : ℝ → ℝ) (hd : Image d φ m v) (hk : ∀ x, k x = some (.dirac (g x))) :
    Image (realBindValue d (some k)) (fun x => g (φ x)) m v := by
  intro t
  exact hd.bind (u := t ∘ g) (by intro x; rw [hk]; rfl)

theorem standardize {v w : ℝ} (m : ℝ) (hv : 0 < v) (hw : 0 < w) (t : ℝ → Option ℝ) :
    Affine.expect m w t = Affine.expect 0 v (fun x => t (√(w / v)*x+m)) := by
  rw [Affine.change_axis 0 m hv (by positivity : √(w / v) ≠ 0) t,
    mul_zero, zero_add, Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hv.ne']

private theorem square {v w : ℝ} (hv : 0 < v) (hw : 0 < w) (m x : ℝ) :
    v / w * (√(w / v)*x+m-m)^2 = x^2 := by
  rw [add_sub_cancel_right, mul_pow, Real.sq_sqrt (by positivity)]
  field_simp
  ring

theorem Image.pair {p : Option (D ℝ)} {q : ℝ → Option (D ℝ)}
    {k : ℝ → ℝ → Option (D ℝ)} {φ ψ : ℝ → ℝ} {m s n w : ℝ}
    {g : ℝ → ℝ → ℝ} (hw : 0 < w)
    (hp : Image p φ m s) (hq : ∀ x, Image (q x) ψ n w)
    (hk : ∀ x y, k x y = some (.dirac (g x y))) (hψ : Measurable ψ)
    (hg : ∀ x, Measurable (g x))
    {f : ℝ → ℝ} (hf : Measurable f) (hb : ∃ C, ∀ x, ‖f x‖ ≤ C) :
    ((realBindValue p (some fun x => realBindValue (q x) (some (k x)))).bind
      fun a => integrate a (fun y => some (f y))) =
    Affine.expect m s (fun x => Affine.expect n w (fun y => some (f (g (φ x) (ψ y))))) := by
  let u (x : ℝ) := ∫ y, pdf n w y * f (g x (ψ y))
  have integrals (x : ℝ) : Affine.expect n w (fun y => some (f (g x (ψ y)))) = some (u x) :=
    partial_of_integrable (test (integrable n hw) ((hg x).comp hψ) hf hb)
  simp_rw [integrals]
  apply hp.bind
  intro x
  rw [(hq x).bind (u := f ∘ g x) (by intro y; rw [hk]; rfl)]
  exact integrals x

/-- The quadratic form is isotropic in standardized coordinates. The
draws may have different means and variances. The inner expectation must
exist on *all* inputs to the outer image, including off-support values. -/
theorem report {v : ℝ} {p : Option (D ℝ)} {q : ℝ → Option (D ℝ)}
    {k : ℝ → ℝ → Option (D ℝ)} {φ ψ : ℝ → ℝ}
    (m s n w : ℝ) (g : ℝ → ℝ → ℝ) (hv : 0 < v) (hs : 0 < s) (hw : 0 < w)
    (hp : Image p φ m s) (hq : ∀ x, Image (q x) ψ n w)
    (hk : ∀ x y, k x y = some (.dirac (g x y))) (hψ : Measurable ψ)
    (hg : ∀ x, Measurable (g x))
    (h : ∀ x y, g (φ x) (ψ y) = v/s * (x-m)^2 + v/w * (y-n)^2) :
    BoundedEq (realBindValue p (some fun x => realBindValue (q x) (some (k x))))
      (law (density v)) := by
  intro f hf hb
  rw [Image.pair hw hp hq hk hψ hg hf hb]
  change _ = ImageDensity.pair (density v) f
  rw [← centered hv hf hb]
  simp_rw [standardize m hv hs, standardize n hv hw, h, square hv hs, square hv hw]

#qsym_check_axioms report

open scoped QSym.Readable
macro "qsym_radius_point" : tactic => `(tactic| (
  norm_num [Functions.castQR, Functions.castZQ, Functions.castNZ,
    Function1.apply, Function2.apply, Functions.powRN, Value.mul, Value.add] <;> ring
))

end QSym.Distribution.Gaussian.Radius
