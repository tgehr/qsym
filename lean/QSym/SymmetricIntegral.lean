import QSym.GaussianConvolution

/-! Mean of a polynomial observation under a centrally symmetric likelihood.
The two Gaussian scales may differ. Integrability on every inner row
is needed in addition to integrability on the plane. -/
noncomputable section
namespace QSym.Distribution.SymmetricIntegral
open MeasureTheory

def bell (m a x : ℝ) := Real.exp (-a * (x - m)^2)

def nested (m n a b : ℝ) (W : ℝ → ℝ → ℝ) : Option ℝ :=
  partialIntegral volume (fun x => Value.mul
    (partialIntegral volume (fun y => some (bell n b y * W x y))) (some (bell m a x)))

/-- Evidence that the probe is polynomial, without expanding products. -/
inductive Probe : (ℝ → ℝ → ℝ) → Prop where
  | x : Probe (fun x _ => x)
  | y : Probe (fun _ y => y)
  | lit (r : ℝ) : Probe (fun _ _ => r)
  | add {p q} (hp : Probe p) (hq : Probe q) : Probe (fun x y => p x y + q x y)
  | mul {p q} (hp : Probe p) (hq : Probe q) : Probe (fun x y => p x y * q x y)

theorem Probe.pow {p} (hp : Probe p) (n : ℕ) : Probe (fun x y => p x y ^ n) := by
  induction n with
  | zero => simpa using Probe.lit 1
  | succ n ih => simpa only [pow_succ] using ih.mul hp

private theorem moment (m : ℝ) {a : ℝ} (ha : 0 < a) (i : ℕ) :
    Integrable (fun x => (x-m)^i * bell m a x) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq ha (lt_of_lt_of_le neg_one_lt_zero (Nat.cast_nonneg i))
  simpa only [Real.rpow_natCast, bell] using h.comp_sub_right m

/-- Multiplication by a polynomial preserves finiteness of every mixed
moment. This applies both to the product measure and to each fixed row. -/
private theorem Probe.moments {p} (hp : Probe p)
    {α : Type} [MeasurableSpace α] {μ : Measure α} (x y : α → ℝ) (m n : ℝ)
    (g : α → ℝ) (h : ∀ i j : ℕ, Integrable (fun t => (x t - m)^i * (y t - n)^j * g t) μ)
    (i j : ℕ) :
    Integrable (fun t => (x t - m)^i * (y t - n)^j * (p (x t) (y t) * g t)) μ := by
  induction hp generalizing g i j with
  | x =>
    exact ((h (i+1) j).add ((h i j).const_mul m)).congr
      (Filter.Eventually.of_forall fun t => by simp only [pow_succ, Pi.add_apply]; ring)
  | y =>
    exact ((h i (j+1)).add ((h i j).const_mul n)).congr
      (Filter.Eventually.of_forall fun t => by simp only [pow_succ, Pi.add_apply]; ring)
  | lit r =>
    exact ((h i j).const_mul r).congr
      (Filter.Eventually.of_forall fun t => by dsimp; ring)
  | add _ _ ip iq =>
    exact ((ip g h i j).add (iq g h i j)).congr
      (Filter.Eventually.of_forall fun t => by simp only [Pi.add_apply]; ring)
  | mul _ _ ip iq => simpa only [mul_assoc] using ip _ (iq g h) i j

private theorem Probe.integrable {p} (hp : Probe p)
    {α : Type} [MeasurableSpace α] {μ : Measure α} (x y : α → ℝ) (m n : ℝ)
    (g : α → ℝ) (h : ∀ i j : ℕ, Integrable (fun t => (x t - m)^i * (y t - n)^j * g t) μ) :
    Integrable (fun t => p (x t) (y t) * g t) μ := by
  simpa only [pow_zero, one_mul] using hp.moments x y m n g h 0 0

private def joint (m n a b : ℝ) (W : ℝ → ℝ → ℝ) (p : ℝ × ℝ) :=
  bell m a p.1 * bell n b p.2 * W p.1 p.2

private theorem pairing (m n a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (W : ℝ → ℝ → ℝ) (hc : Continuous (Function.uncurry W)) (hp : ∀ x y, 0 < W x y)
    (hbound : ∃ K, ∀ x y, W x y ≤ K) (q : ℝ → ℝ → ℝ) (hq : Probe q) :
    Integrable (fun p : ℝ × ℝ => q p.1 p.2 * joint m n a b W p) ∧
    nested m n a b (fun x y => q x y * W x y) =
      some (∫ p : ℝ × ℝ, q p.1 p.2 * joint m n a b W p) := by
  obtain ⟨K,hK⟩ := hbound
  have bound (x y : ℝ) : ‖W x y‖ ≤ K := by rw [Real.norm_of_nonneg (hp x y).le]; exact hK x y
  have row (x : ℝ) : Integrable (fun y => bell n b y * (q x y * W x y)) := by
    have h : Integrable (fun y => q x y * bell n b y) := by
      apply hq.integrable (fun _ => x) id m n (bell n b)
      intro i j
      simpa only [id, mul_assoc] using (moment n hb j).const_mul ((x-m)^i)
    have hm : Continuous (W x) := hc.comp (continuous_const.prodMk continuous_id)
    exact (h.bdd_mul hm.aestronglyMeasurable ⟨K,bound x⟩).congr
      (Filter.Eventually.of_forall fun y => by dsimp; ring)
  let f := fun p : ℝ × ℝ => q p.1 p.2 * joint m n a b W p
  have hi : Integrable f (volume.prod volume) := by
    have h : Integrable (fun p : ℝ × ℝ => q p.1 p.2 * (bell m a p.1 * bell n b p.2))
        (volume.prod volume) := by
      apply hq.integrable Prod.fst Prod.snd m n (fun p => bell m a p.1 * bell n b p.2)
      intro i j
      exact ((moment m ha i).mul_prod (moment n hb j)).congr
        (Filter.Eventually.of_forall fun p => by dsimp; ring)
    exact (h.bdd_mul hc.aestronglyMeasurable ⟨K,fun p => bound p.1 p.2⟩).congr
      (Filter.Eventually.of_forall fun p => by simp [f, joint, Function.uncurry]; ring)
  constructor
  · rw [Measure.volume_eq_prod]; exact hi
  have hx (x : ℝ) :
      Value.mul (partialIntegral volume (fun y => some (bell n b y * (q x y * W x y))))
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
theorem reflected_mean (m n a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (W : ℝ → ℝ → ℝ) (hc : Continuous (Function.uncurry W)) (hp : ∀ x y, 0 < W x y)
    (hbound : ∃ K, ∀ x y, W x y ≤ K)
    (hsymm : ∀ x y, W (2*m-x) (2*n-y) = W x y)
    (q : ℝ → ℝ → ℝ) (hq : Probe q) (r : ℝ)
    (he : ∀ x y, q (2*m-x) (2*n-y) + q x y = 2*r) :
    Value.mul (nested m n a b (fun x y => q x y * W x y))
      (Value.inv (nested m n a b W)) = some r := by
  let d := joint m n a b W
  let f := fun p : ℝ × ℝ => q p.1 p.2 * d p
  obtain ⟨hi,e⟩ := pairing m n a b ha hb W hc hp hbound q hq
  have hm := pairing m n a b ha hb W hc hp hbound _ (Probe.lit 1)
  simp only [one_mul] at hm
  have hd (p : ℝ × ℝ) : 0 < d p :=
    mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) (hp _ _)
  have hpos : 0 < ∫ p, d p := by
    rw [integral_pos_iff_support_of_nonneg (fun p => (hd p).le) hm.1]
    have hu : Function.support d = Set.univ :=
      Set.eq_univ_of_forall fun p => (hd p).ne'
    rw [hu]
    exact Measure.measure_univ_pos.mpr (NeZero.ne _)
  have hr (p : ℝ × ℝ) : f ((2*m,2*n) - p) =
      (2*r) * d p - f p := by
    simp only [f, d, joint, Prod.fst_sub, Prod.snd_sub, reflect, hsymm]
    rw [eq_sub_of_add_eq (he p.1 p.2), sub_mul]
  have eq := integral_sub_left_eq_self f volume (2*m,2*n)
  simp_rw [hr] at eq
  rw [integral_sub (hm.1.const_mul _) hi, integral_const_mul] at eq
  have value : (∫ p, f p) = r * ∫ p, d p := by linarith
  rw [e, hm.2]
  change Value.mul (some (∫ p, f p)) (Value.inv (some (∫ p, d p))) = _
  simp [value, Value.inv, Value.mul, hpos.ne', mul_assoc]

theorem mean (m n a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (W : ℝ → ℝ → ℝ) (hc : Continuous (Function.uncurry W)) (hp : ∀ x y, 0 < W x y)
    (hbound : ∃ K, ∀ x y, W x y ≤ K)
    (hsymm : ∀ x y, W (2*m-x) (2*n-y) = W x y) (u v c : ℝ) :
    Value.mul (nested m n a b (fun x y => (u*x + v*y + c) * W x y))
      (Value.inv (nested m n a b W)) = some (u*m + v*n + c) :=
  reflected_mean m n a b ha hb W hc hp hbound hsymm _
    (((Probe.lit u).mul Probe.x).add ((Probe.lit v).mul Probe.y) |>.add (Probe.lit c))
    _ (fun x y => by ring)

#qsym_check_axioms Probe.pow
#qsym_check_axioms reflected_mean
#qsym_check_axioms mean
end QSym.Distribution.SymmetricIntegral
