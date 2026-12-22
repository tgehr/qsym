import QSym.UniformMellin

/-! Multiplication by a fresh uniform draw. Only bounded measurable
terminal tests commute with the inner density observation. -/
noncomputable section
namespace QSym.Distribution.Uniform.ProductAverage
open MeasureTheory Set Convolution

variable {s : ℝ} {p : ℝ → ℝ}

def Scaled (p : ℝ → ℝ) (x : ℝ) (d : Option (D ℝ)) :=
  ∀ f, Mellin.Bounded f → (d.bind fun a => integrate a (fun t => some (f t))) =
    some (∫ y, p y * f (x*y))

theorem image {x : ℝ} {d : Option (D ℝ)} {k : ℝ → Option (D ℝ)} (hp : Integrable p)
    (h : BoundedEq d (law p)) (hk : ∀ y, k y = some (.dirac (x*y))) :
    Scaled p x (GraphFibre.realBindValue d (some k)) := by
  intro f hf
  have hs := hf.scale x
  refine Eq.trans ?_ ((h _ hs.1 hs.2).trans (partial_of_integrable (hs.pair hp)))
  rw [GraphFibre.realBind_total]
  cases d with
  | none => rfl
  | some m =>
    rw [show bindValue (some m) (some k) = Distribution.bind m k from rfl, integrate_bind]
    simp only [hk]
    rfl

private theorem average (hs : 0 < s) {y : ℝ} (hy : 0 < y) (f : ℝ → ℝ) :
    (∫ x, pdf 0 s x * f (x*y)) = ∫ z, pdf 0 (s*y) z * f z := by
  rw [pairing hs.le, pairing (mul_pos hs hy).le,
      intervalIntegral.integral_comp_mul_right f hy.ne']
  simp [smul_eq_mul, mul_inv, mul_assoc, mul_left_comm, mul_comm]

private theorem row_norm {x : ℝ} (hx : 0 < x) :
    (∫ z, ‖pdf 0 x z‖) = 1 := by
  have h (z : ℝ) : ‖pdf 0 x z‖ = pdf 0 x z * 1 := by
    rw [mul_one, Real.norm_eq_abs, abs_of_nonneg]
    exact indicator_nonneg (fun _ _ => inv_nonneg.mpr (sub_nonneg.mpr hx.le)) _
  simp_rw [h]
  rw [pairing hx.le, intervalIntegral.integral_const, smul_eq_mul, mul_one,
    inv_mul_cancel₀ (sub_ne_zero.mpr hx.ne')]

/-- The density transform is evaluated separately from the product bind. -/
theorem observe (hs : 0 < s) (hp : Integrable p) (mp : Measurable p)
    (nz : ∀ y, y ≤ 0 → p y = 0) {q : ℝ → ℝ}
    (conv : ∀ z : ℝ, z ≠ 0 → (∫ y, p y * pdf 0 (s*y) z) = q z)
    {k : ℝ → Option (D ℝ)} (hk : ∀ x, Scaled p x (k x)) :
    BoundedEq (GraphFibre.realBindValue (law (pdf 0 s)) (some k)) (law q) := by
  intro f hf hb
  let H (x y : ℝ) := pdf 0 s x * p y * f (x*y)
  have hi : Integrable (Function.uncurry H) (volume.prod volume) := by
    have hm : Measurable (fun v : ℝ × ℝ => f (v.1*v.2)) := hf.comp (by fun_prop)
    obtain ⟨C,hC⟩ := hb
    exact (((integrable 0 s).mul_prod hp).bdd_mul hm.aestronglyMeasurable ⟨C, fun _ => hC _⟩).congr
      (Filter.Eventually.of_forall fun _ => mul_comm _ _)
  let g (y z : ℝ) := p y * pdf 0 (s*y) z
  have mg : Measurable (Function.uncurry g) := by
    refine (mp.comp measurable_fst).mul ?_
    change Measurable (fun v : ℝ × ℝ => pdf 0 (s*v.1) v.2)
    simp only [pdf, indicator, mem_Icc, sub_zero]
    exact Measurable.ite ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_const.mul measurable_fst)))
        (measurable_const.mul measurable_fst).inv measurable_const
  have hg : Integrable (Function.uncurry g) (volume.prod volume) := by
    refine (integrable_prod_iff mg.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · exact Filter.Eventually.of_forall fun y => (integrable 0 (s*y)).const_mul (p y)
    · refine hp.norm.congr (Filter.Eventually.of_forall fun y => ?_)
      simp only [Function.uncurry, g, norm_mul, integral_const_mul]
      by_cases hy : 0 < y
      · rw [row_norm (mul_pos hs hy), mul_one]
      · simp [nz y (le_of_not_gt hy)]
  have he : (fun z => ∫ y, g y z) =ᵐ[volume] q := by
    filter_upwards [show ∀ᵐ z : ℝ, z ≠ 0 from by simp [ae_iff]] with z hz
    exact conv z hz
  let h (y z : ℝ) := g y z * f z
  have hj : Integrable (Function.uncurry h) (volume.prod volume) := by
    obtain ⟨C,hC⟩ := hb
    exact (hg.bdd_mul (hf.comp measurable_snd).aestronglyMeasurable
      ⟨C, fun v => hC v.2⟩).congr (Filter.Eventually.of_forall fun v => mul_comm _ _)
  have row (y : ℝ) : (∫ x, H x y) = ∫ z, h y z := by
    by_cases hy : 0 < y
    · simp only [H, h, g, mul_left_comm (pdf 0 s _) (p y), mul_assoc, integral_const_mul]
      rw [average hs hy]
    · simp [H, h, g, nz y (le_of_not_gt hy)]
  rw [applyLaw]
  simp_rw [fun x => hk x f ⟨hf,hb⟩]
  change partialIntegral volume (fun x => some (pdf 0 s x * ∫ y, p y * f (x*y))) =
    partialIntegral volume (fun z => some (q z * f z))
  have first (x : ℝ) : pdf 0 s x * (∫ y, p y * f (x*y)) = ∫ y, H x y := by
    simp only [H, mul_assoc, integral_const_mul]
  simp_rw [first]
  rw [partial_of_integrable (u := fun x => ∫ y, H x y) hi.integral_prod_left,
    partial_of_integrable (Mellin.Bounded.pair ⟨hf,hb⟩ (hg.integral_prod_right.congr he)),
    integral_integral_swap (f := H) hi]
  simp_rw [row]
  rw [integral_integral_swap (f := h) hj]
  apply congrArg some
  apply integral_congr_ae
  filter_upwards [he] with z hz
  simp only [h, integral_mul_const, hz]

#qsym_check_axioms image
#qsym_check_axioms observe
end QSym.Distribution.Uniform.ProductAverage
