import QSym.GaussianConvolution

/-! Mean of an affine observation under a centrally symmetric likelihood.
The two Gaussian scales may differ. Integrability on every inner row
is needed in addition to integrability on the plane. -/
noncomputable section
namespace QSym.Distribution.SymmetricIntegral
open MeasureTheory

def bell (m a x : ℝ) := Real.exp (-a * (x - m)^2)

def nested (m n a b : ℝ) (W : ℝ → ℝ → ℝ) : Option ℝ :=
  partialIntegral volume (fun x => Value.mul
    (partialIntegral volume (fun y => some (bell n b y * W x y))) (some (bell m a x)))

private theorem mass (m : ℝ) {a : ℝ} (ha : 0 < a) : Integrable (bell m a) :=
  (integrable_exp_neg_mul_sq ha).comp_sub_right m

private theorem first (m : ℝ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun x => x * bell m a x) := by
  have h := (integrable_mul_exp_neg_mul_sq ha).comp_sub_right m
  exact (h.add ((mass m ha).const_mul m)).congr
    (Filter.Eventually.of_forall fun x => by simp [bell]; ring)

private def joint (m n a b : ℝ) (W : ℝ → ℝ → ℝ) (p : ℝ × ℝ) :=
  bell m a p.1 * bell n b p.2 * W p.1 p.2

private theorem affine (m n a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (W : ℝ → ℝ → ℝ) (hc : Continuous (Function.uncurry W)) (hp : ∀ x y, 0 < W x y)
    (hbound : ∃ K, ∀ x y, W x y ≤ K) (u v c : ℝ) :
    Integrable (fun p : ℝ × ℝ => (u*p.1 + v*p.2 + c) * joint m n a b W p) ∧
    nested m n a b (fun x y => (u*x + v*y + c) * W x y) =
      some (∫ p : ℝ × ℝ, (u*p.1 + v*p.2 + c) * joint m n a b W p) := by
  obtain ⟨K,hK⟩ := hbound
  have bound (x y : ℝ) : ‖W x y‖ ≤ K := by rw [Real.norm_of_nonneg (hp x y).le]; exact hK x y
  have row (x : ℝ) : Integrable (fun y => bell n b y * ((u*x + v*y + c) * W x y)) := by
    have h := ((first n hb).const_mul v).add ((mass n hb).const_mul (u*x+c))
    have hm : Continuous (W x) := hc.comp (continuous_const.prodMk continuous_id)
    exact (h.bdd_mul hm.aestronglyMeasurable ⟨K,bound x⟩).congr
      (Filter.Eventually.of_forall fun y => by dsimp; ring)
  let f := fun p : ℝ × ℝ => (u*p.1 + v*p.2 + c) * joint m n a b W p
  have hi : Integrable f (volume.prod volume) := by
    have h := ((((first m ha).mul_prod (mass n hb)).const_mul u).add
          (((mass m ha).mul_prod (first n hb)).const_mul v)).add
          (((mass m ha).mul_prod (mass n hb)).const_mul c)
    exact (h.bdd_mul hc.aestronglyMeasurable ⟨K,fun p => bound p.1 p.2⟩).congr
      (Filter.Eventually.of_forall fun p => by simp [f, joint, Function.uncurry]; ring)
  constructor
  · rw [Measure.volume_eq_prod]; exact hi
  have hx (x : ℝ) :
      Value.mul (partialIntegral volume (fun y => some (bell n b y * ((u*x + v*y + c) * W x y))))
        (some (bell m a x)) = some (∫ y, f (x,y)) := by
    rw [Convolution.partial_of_integrable (row x)]
    simp only [Value.mul, ← integral_mul_const]
    apply congrArg some
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => by dsimp [f, joint, Function.uncurry]; ring)
  change _ = some (∫ p, f p)
  rw [Measure.volume_eq_prod, integral_prod _ hi]
  unfold nested
  simp_rw [hx]
  exact Convolution.partial_of_integrable hi.integral_prod_left

private theorem reflect (m a x : ℝ) : bell m a (2*m-x) = bell m a x := by
  unfold bell
  rw [show 2*m-x-m = -(x-m) by ring, neg_sq]

/-- The paired observations at reflected inputs add up to twice their value
at the center. Positivity of the normalizing integral justifies cancellation. -/
theorem mean (m n a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (W : ℝ → ℝ → ℝ) (hc : Continuous (Function.uncurry W)) (hp : ∀ x y, 0 < W x y)
    (hbound : ∃ K, ∀ x y, W x y ≤ K)
    (hsymm : ∀ x y, W (2*m-x) (2*n-y) = W x y) (u v c : ℝ) :
    Value.mul (nested m n a b (fun x y => (u*x + v*y + c) * W x y))
      (Value.inv (nested m n a b W)) = some (u*m + v*n + c) := by
  let d := joint m n a b W
  let f := fun p : ℝ × ℝ => (u*p.1 + v*p.2 + c) * d p
  obtain ⟨hi,e⟩ := affine m n a b ha hb W hc hp hbound u v c
  have hm := affine m n a b ha hb W hc hp hbound 0 0 1
  simp only [zero_mul, zero_add, one_mul] at hm
  have hd (p : ℝ × ℝ) : 0 < d p :=
    mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) (hp _ _)
  have hpos : 0 < ∫ p, d p := by
    rw [integral_pos_iff_support_of_nonneg (fun p => (hd p).le) hm.1]
    have hu : Function.support d = Set.univ :=
      Set.eq_univ_of_forall fun p => (hd p).ne'
    rw [hu]
    exact Measure.measure_univ_pos.mpr (NeZero.ne _)
  have he (p : ℝ × ℝ) : f ((2*m,2*n) - p) =
      (2*(u*m + v*n + c)) * d p - f p := by
    simp only [f, d, joint, Prod.fst_sub, Prod.snd_sub, reflect, hsymm]
    ring
  have eq := integral_sub_left_eq_self f volume (2*m,2*n)
  simp_rw [he] at eq
  rw [integral_sub (hm.1.const_mul _) hi, integral_const_mul] at eq
  have value : (∫ p, f p) = (u*m + v*n + c) * ∫ p, d p := by linarith
  rw [e, hm.2]
  change Value.mul (some (∫ p, f p)) (Value.inv (some (∫ p, d p))) = _
  simp [value, Value.inv, Value.mul, hpos.ne', mul_assoc]

#qsym_check_axioms mean
end QSym.Distribution.SymmetricIntegral
