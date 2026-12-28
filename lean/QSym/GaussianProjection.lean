import QSym.GaussianRadius

/-! Orthogonal projection of a spherical Gaussian in three dimensions.
The normal is arbitrary. A reflection carries it to the first coordinate,
leaving the two-dimensional radial integral on its orthogonal complement. -/

noncomputable section
namespace QSym.Distribution.Gaussian.Projection
open MeasureTheory Convolution GraphFibre Radius

private abbrev Space := ℝ × ℝ × ℝ

private def dot (p q : Space) := p.1*q.1 + p.2.1*q.2.1 + p.2.2*q.2.2

private def reflect (u : Space) : Space →ₗ[ℝ] Space where
  toFun p := p - (2 * dot u p / dot u u) • u
  map_add' p q := by
    rw [show dot u (p+q) = dot u p + dot u q by simp [dot]; ring, mul_add, add_div, add_smul]
    abel
  map_smul' a p := by
    rw [show dot u (a • p) = a * dot u p by simp [dot]; ring, smul_sub, smul_smul]
    simp only [RingHom.id_apply]
    congr 2
    ring

private theorem flip (u : Space) (hu : dot u u ≠ 0) :
    Function.Involutive (reflect u) := by
  intro p
  have d : dot u (reflect u p) = -dot u p := by
    let t := 2 * dot u p / dot u u
    change dot u (p - t • u) = _
    rw [show dot u (p - t • u) = dot u p - t * dot u u by simp [dot]; ring]
    unfold t
    rw [div_mul_cancel₀ _ hu]
    ring
  change reflect u p - (2 * dot u (reflect u p) / dot u u) • u = p
  rw [d, mul_neg, neg_div, neg_smul, sub_neg_eq_add]
  exact sub_add_cancel _ _

private theorem length (u p : Space) (hu : dot u u ≠ 0) :
    dot (reflect u p) (reflect u p) = dot p p := by
  let t := 2 * dot u p / dot u u
  change dot (p - t • u) (p - t • u) = _
  rw [show dot (p - t • u) (p - t • u) =
      dot p p - t * (2 * dot u p - t * dot u u) by simp [dot]; ring]
  unfold t
  rw [div_mul_cancel₀ _ hu, sub_self, mul_zero, sub_zero]

private theorem invariant (T : Space →ₗ[ℝ] Space) (h : Function.Involutive T) (g : Space → ℝ) :
    (∫ p, g (T p)) = ∫ p, g p := by
  have e : T * T = 1 := LinearMap.ext h
  have d : LinearMap.det T * LinearMap.det T = 1 := by rw [← map_mul, e, map_one]
  have a : |LinearMap.det T| = 1 := by
    apply (sq_eq_sq₀ (abs_nonneg _) one_pos.le).mp
    rw [sq_abs, sq, d, one_pow]
  have m := T.continuous_of_finiteDimensional.measurable
  let σ : Space ≃ᵐ Space := ⟨⟨T, T, h, h⟩, m, m⟩
  have hm : Measure.map σ volume = volume := by
    have nz : LinearMap.det T ≠ 0 := abs_pos.mp (a.symm ▸ one_pos)
    change Measure.map T volume = _
    letI : Measure.IsAddHaarMeasure (volume : Measure Space) := by
      rw [Measure.volume_eq_prod ℝ (ℝ × ℝ), Measure.volume_eq_prod ℝ ℝ]; infer_instance
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ nz, abs_inv, a]
    simp
  exact (integral_map_equiv σ g).symm.trans (by rw [hm])

private def product (v : ℝ) (p : Space) :=
  pdf 0 v p.1 * (pdf 0 v p.2.1 * pdf 0 v p.2.2)

private theorem rotate (v : ℝ) (n : Space) (hn : 0 < dot n n) (ha : 0 ≤ n.1) (f : ℝ → ℝ) :
    (∫ p, product v p * f (dot p p - (dot n p)^2 / dot n n)) =
      ∫ p, product v p * f (p.2.1^2 + p.2.2^2) := by
  let l := √(dot n n)
  have hl : 0 < l := Real.sqrt_pos.mpr hn
  have hs : l^2 = dot n n := Real.sq_sqrt hn.le
  let u : Space := (n.1 + l,n.2)
  have h : dot u u = 2 * l * (n.1+l) := by
    dsimp [u,dot]
    unfold dot at hs
    nlinarith
  have hu : dot u u ≠ 0 := h.symm ▸ (by positivity : 2*l*(n.1+l) ≠ 0)
  rw [← invariant (reflect u) (flip _ hu) (fun p => product v p * f (p.2.1^2 + p.2.2^2))]
  congr with p : 1
  have first : (reflect u p).1 = -(dot n p) / l := by
    change p.1 - 2 * dot u p / dot u u * u.1 = _
    rw [h]
    dsimp [u,dot]
    field_simp
    ring
  have len := length u p hu
  have sq : (reflect u p).1^2 = (dot n p)^2 / dot n n := by
    rw [first, div_pow, neg_sq, hs]
  have density (q : Space) : product v q =
      (√(2*Real.pi*v))⁻¹^3 * Real.exp (-(2*v)⁻¹ * dot q q) := by
    unfold product pdf dot
    simp only [sub_zero]
    rw [mul_mul_mul_comm (√(2*Real.pi*v))⁻¹ (Real.exp (-(2*v)⁻¹*q.2.1^2)),
      mul_mul_mul_comm, ← Real.exp_add, ← Real.exp_add]
    congr 1
    · ring
    · congr 1
      ring
  rw [density, density, len]
  congr 2
  unfold dot at len sq ⊢
  nlinarith


private theorem triple {v : ℝ} (hv : 0 < v) {f : ℝ → ℝ}
    (hf : Measurable f) (hb : ∃ C, ∀ x, ‖f x‖ ≤ C)
    (g : Space → ℝ) (hg : Measurable g) :
    Affine.expect 0 v (fun x => Affine.expect 0 v (fun y =>
      Affine.expect 0 v (fun z => some (f (g (x,y,z)))))) =
      some (∫ p, product v p * f (g p)) := by
  have hp := integrable 0 hv
  let u (x : ℝ) (p : ℝ × ℝ) := pdf 0 v p.1 * pdf 0 v p.2 * f (g (x,p))
  have row (x : ℝ) : Affine.expect 0 v (fun y =>
      Affine.expect 0 v (fun z => some (f (g (x,y,z))))) = some (∫ p, u x p) := by
    exact productPair 0 0 hv hv hf hb (fun p => g (x,p)) (by fun_prop)
  have hi := test (hp.mul_prod (hp.mul_prod hp)) hg hf hb
  simp_rw [row]
  have hx := partial_of_integrable hi.integral_prod_left
  unfold product
  rw [Measure.volume_eq_prod ℝ (ℝ × ℝ), Measure.volume_eq_prod ℝ ℝ, integral_prod _ hi]
  simp only [u, mul_assoc, integral_const_mul] at hx ⊢
  exact hx

private theorem planar {v : ℝ} (hv : 0 < v) {f : ℝ → ℝ}
    (hf : Measurable f) (hb : ∃ C, ∀ x, ‖f x‖ ≤ C) :
    some (∫ p, product v p * f (p.2.1^2 + p.2.2^2)) = ImageDensity.pair (density v) f := by
  rw [← triple hv hf hb (fun p => p.2.1^2 + p.2.2^2) (by fun_prop)]
  simp_rw [centered hv hf hb]
  cases ImageDensity.pair (density v) f with
  | none => simp [Affine.expect, partialIntegral, Value.Defined, Value.mul]
  | some c =>
    change partialIntegral volume (fun x => some (pdf 0 v x * c)) = some c
    rw [partial_of_integrable ((integrable 0 hv).mul_const c),
      integral_mul_const, integral 0 hv, one_mul]

/-- A multiple of an orthogonal projector of rank two. The source draws
need not be centered at zero. The quadratic identity checks both the
location of the plane and cancellation of every mixed term. -/
theorem report {v : ℝ} {p : Option (D ℝ)} {q : ℝ → Option (D ℝ)}
    {r : ℝ → ℝ → Option (D ℝ)} {k : ℝ → ℝ → ℝ → Option (D ℝ)}
    {φ ψ χ : ℝ → ℝ}
    (m n o w a b c : ℝ) (g : ℝ → ℝ → ℝ → ℝ)
    (hv : 0 < v) (hw : 0 < w) (ha : 0 ≤ a) (hn : 0 < a^2+b^2+c^2)
    (hp : Image p φ m w) (hq : ∀ x, Image (q x) ψ n w)
    (hr : ∀ x y, Image (r x y) χ o w)
    (hk : ∀ x y z, k x y z = some (.dirac (g x y z)))
    (hψ : Measurable ψ) (hχ : Measurable χ)
    (hg : ∀ x, Measurable (Function.uncurry (g x)))
    (h : ∀ x y z, g (φ (x+m)) (ψ (y+n)) (χ (z+o)) = v/w *
      (x^2+y^2+z^2 - (a*x+b*y+c*z)^2/(a^2+b^2+c^2))) :
    BoundedEq (realBindValue p (some fun x =>
      realBindValue (q x) (some fun y => realBindValue (r x y) (some (k x y)))))
      (law (density v)) := by
  intro f hf hb
  let j (x : ℝ) (p : ℝ × ℝ) := g x (ψ p.1) (χ p.2)
  have rows (x : ℝ) := productPair n o hw hw hf hb (j x)
    ((hg x).comp ((hψ.comp measurable_fst).prodMk (hχ.comp measurable_snd)))
  change _ = ImageDensity.pair (density v) f
  have eq : ((realBindValue p (some fun x =>
      realBindValue (q x) (some fun y => realBindValue (r x y) (some (k x y))))).bind
      fun a => integrate a (fun z => some (f z))) =
      Affine.expect m w (fun x => Affine.expect n w (fun y =>
        Affine.expect o w (fun z => some (f (j (φ x) (y,z)))))) := by
    simp_rw [rows]
    apply hp.bind (u := fun x => ∫ t : ℝ × ℝ, pdf n w t.1 * pdf o w t.2 * f (j x t))
    intro x
    rw [Image.pair hw (hq x) (hr x) (hk x) hχ
      (fun y => (hg x).comp (measurable_const (a := y) |>.prodMk measurable_id)) hf hb]
    exact rows x
  rw [eq]
  simp only [j]
  let d : Space := (a,b,c)
  have hd : 0 < dot d d := by simpa [dot,d,sq] using hn
  have step (x y z : ℝ) :
      g (φ (√(w/v)*x+m)) (ψ (√(w/v)*y+n)) (χ (√(w/v)*z+o)) =
      dot (x,y,z) (x,y,z) - (dot d (x,y,z))^2 / dot d d := by
    rw [h, show a*(√(w/v)*x)+b*(√(w/v)*y)+c*(√(w/v)*z) = √(w/v)*(a*x+b*y+c*z) by ring]
    simp only [mul_pow,Real.sq_sqrt (show 0 ≤ w/v by positivity),dot,d]
    simp only [← sq]
    field_simp
    ring
  simp_rw [standardize m hv hw, standardize n hv hw, standardize o hv hw, step]
  rw [triple hv hf hb (fun p => dot p p - (dot d p)^2 / dot d d) (by unfold dot; fun_prop),
      rotate v d hd ha f, planar hv hf hb]

#qsym_check_axioms report

end QSym.Distribution.Gaussian.Projection

namespace QSym.Distribution.Gaussian
open MeasureTheory Convolution GraphFibre Radius

/-- Polynomial certificates compare the actual return value with the
canonical form in the original draw coordinates, before standardization. -/
theorem radialPair (v m s n w : ℝ) {p : Option (D ℝ)} {q : ℝ → Option (D ℝ)}
    {k : ℝ → ℝ → Option (D ℝ)} (hv : 0 < v) (hs : 0 < s) (hw : 0 < w)
    (hp : Image p id m s) (hq : ∀ x, Image (q x) id n w)
    (hk : ∀ x y, k x y = some (.dirac (v/s * (x-m)^2 + v/w * (y-n)^2))) :
    BoundedEq (realBindValue p (some fun x => realBindValue (q x) (some (k x))))
      (law (density v)) :=
  Radius.report m s n w (fun x y => v/s * (x-m)^2 + v/w * (y-n)^2)
    hv hs hw hp hq hk measurable_id (by intro; fun_prop) (fun _ _ => rfl)

theorem radialPlane (v m n o w a b c : ℝ)
    {p : Option (D ℝ)} {q : ℝ → Option (D ℝ)} {r : ℝ → ℝ → Option (D ℝ)}
    {k : ℝ → ℝ → ℝ → Option (D ℝ)}
    (hv : 0 < v) (hw : 0 < w) (ha : 0 ≤ a) (hn : 0 < a^2+b^2+c^2)
    (hp : Image p id m w) (hq : ∀ x, Image (q x) id n w)
    (hr : ∀ x y, Image (r x y) id o w)
    (hk : ∀ x y z, k x y z = some (.dirac (v/w * ((x-m)^2+(y-n)^2+(z-o)^2 -
      (a*(x-m)+b*(y-n)+c*(z-o))^2/(a^2+b^2+c^2))))) :
    BoundedEq (realBindValue p (some fun x =>
      realBindValue (q x) (some fun y => realBindValue (r x y) (some (k x y)))))
      (law (density v)) :=
  Projection.report m n o w a b c (fun x y z => v/w * ((x-m)^2+(y-n)^2+(z-o)^2 -
      (a*(x-m)+b*(y-n)+c*(z-o))^2/(a^2+b^2+c^2)))
    hv hw ha hn hp hq hr hk measurable_id measurable_id
    (by intro; unfold Function.uncurry; fun_prop)
    (by intros; simp only [id_eq, add_sub_cancel_right])

#qsym_check_axioms radialPair
#qsym_check_axioms radialPlane

end QSym.Distribution.Gaussian
