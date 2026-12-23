import QSym.MixedSection

/-! Conditional affine images. A singular row can be dropped in the
real integral only after establishing totality of the source map there. -/
noncomputable section
namespace QSym.Distribution.Gaussian.Fibre
open Plane Set MeasureTheory Convolution

theorem off (c : ℝ) : ∀ᵐ x : ℝ, x ≠ c :=
  ae_iff.mpr (by simp)

variable {p s t : ℝ → ℝ} {m v : ℝ} {k : ℝ → ℝ → Option (D ℝ)}

/-- The functions describing the Gaussian row can depend measurably
on the other draw. Its scale can vanish on a null set. -/
theorem image (hp : Integrable p) (mp : Measurable p) (hv : 0 < v)
    (ms : Measurable s) (mt : Measurable t) (hs : ∀ᵐ x, s x ≠ 0)
    {out : ℝ → ℝ}
    (column : ∀ᵐ z, (∫ x, p x * pdf (t x) ((s x)^2*v) z) = out z)
    (hk : ∀ x y, k x y = some (.dirac (s x * (y-m) + t x))) :
    Cell p (pdf m v) k univ (.density (fun z => some (out z)) some) := by
  let g : XY → ℝ := fun w => s w.1 * (w.2-m) + t w.1
  have mg : Measurable g := by unfold g; fun_prop
  refine ⟨g, mg, fun x y _ => hk x y, ?_⟩
  intro f hf hb
  rw [indicator_univ, Measure.volume_eq_prod]
  have i : Integrable (fun x : XY => joint p (pdf m v) x * f (g x)) (volume.prod volume) :=
    test (hp.mul_prod (integrable m hv)) mg hf hb
  refine ⟨i, ?_⟩
  let d : XY → ℝ := fun w => p w.1 * pdf (t w.1) ((s w.1)^2*v) w.2
  have md : Measurable d := by unfold d pdf; fun_prop
  have hd : Integrable d (volume.prod volume) := by
    refine (integrable_prod_iff md.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards [hs] with x hx
      exact (integrable (t x) (show 0 < (s x)^2*v by positivity)).const_mul (p x)
    refine hp.norm.congr ?_
    filter_upwards [hs] with x hx
    have nn (z : ℝ) : 0 ≤ pdf (t x) ((s x)^2*v) z := by unfold pdf; positivity
    simp only [d, norm_mul, Real.norm_eq_abs, abs_of_nonneg (nn _), integral_const_mul,
      integral _ (show 0 < (s x)^2*v by positivity), mul_one]
  let j : XY → ℝ := fun w => d w * f w.2
  have ij : Integrable j (volume.prod volume) := test hd measurable_snd hf hb
  have row : ∀ᵐ x, (∫ y, joint p (pdf m v) (x,y) * f (g (x,y))) = ∫ z, j (x,z) := by
    filter_upwards [hs] with x hx
    simp only [g,j,d,joint,mul_assoc,integral_const_mul]
    simp_rw [show ∀ y, s x * (y-m) + t x = s x * y + (t x-s x*m) from fun y => by ring]
    rw [Mixed.Section.change m _ hv hx f, add_sub_cancel]
  have col : (fun z => ∫ x, j (x,z)) =ᵐ[volume] fun z => out z * f z := by
    filter_upwards [column] with z hz
    simp only [j,d,integral_mul_const,hz]
  rw [integral_prod _ i, integral_congr_ae row, ← integral_prod _ ij,
    integral_prod_symm _ ij, integral_congr_ae col]
  exact partial_of_integrable (ij.integral_prod_right.congr col)

#qsym_check_axioms image
end QSym.Distribution.Gaussian.Fibre
