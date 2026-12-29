import QSym.ExponentialVariance
import QSym.GaussianThird
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Gaussian mixtures over a positive variance parameter. A scale weight
proportional to t^(n + 1/2) exp(-a t) yields a modified Bessel density
of order n + 1. Keeping the coefficient explicit permits arbitrary
unnormalized weights and subsequent measurable observations. -/
noncomputable section
namespace QSym.Distribution.Gaussian.GammaVariance
open Set MeasureTheory Real
open ExponentialVariance (Mixing modelFrom row readPrior)

def prior (a c : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  c * t^n * √t * exp (-a*t)

/-- A density version on the line. We need the column identity only
away from the location, so its value at the center can be zero. -/
def marginal (a c v m : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  let b := (x-m)^2 / (2*v)
  c / √(2 * π * v) * (2 * √(b/a) ^ (n+1) * Special.besselK ((n:ℝ)+1) (2 * √(a*b)))

def model (a c v m : ℝ) (n : ℕ) (s : Set ℝ) : Option (D (D ℝ)) :=
  modelFrom (prior a c n) v m s

theorem integrable_prior (c : ℝ) (n : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (prior a c n) (Ioi 0) := by
  have hs : -1 < (n:ℝ) + 1/2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow hs (le_refl (1:ℝ)) ha
  refine IntegrableOn.congr_fun (h.const_mul c) (fun t ht => ?_) measurableSet_Ioi
  dsimp only [prior]
  rw [rpow_one, rpow_add (mem_Ioi.mp ht), rpow_natCast, ← sqrt_eq_rpow]
  ring

theorem column (c m : ℝ) (n : ℕ) {a v x : ℝ} (ha : 0 < a) (hv : 0 < v) (hx : x ≠ m) :
    (∫ t in Ioi (0 : ℝ), prior a c n t * pdf m (v*t) x) = marginal a c v m n x := by
  let b := (x-m)^2 / (2*v)
  have hb : 0 < b := div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hx)) (by positivity)
  have h := (Special.besselK_scale ha hb (p := 1) Nat.one_ne_zero (n+1)).2
  simp only [pow_one, Nat.cast_one, div_one,
    show (n:ℝ) + 1 = ((n+1:ℕ):ℝ) from (Nat.cast_succ n).symm, rpow_natCast] at h
  rw [Nat.cast_succ] at h
  unfold marginal
  dsimp only
  rw [← h, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht' : 0 < t := ht
  dsimp only [pdf, prior]
  rw [show 2 * π * (v*t) = 2 * π * v * t by ring, sqrt_mul (by positivity)]
  have he : -(a*t + b/t) = -a*t + -(2*(v*t))⁻¹*(x-m)^2 := by
    unfold b
    field_simp
    ring
  rw [he, exp_add, pow_succ]
  field_simp
  ring

theorem mixing (c m : ℝ) (n : ℕ) {a v : ℝ} (ha : 0 < a) (hv : 0 < v) :
    Mixing m v (prior a c n) (marginal a c v m n) :=
  ⟨hv, by unfold prior; fun_prop, integrable_prior c n ha, column c m n ha hv⟩

theorem law (c m : ℝ) (n : ℕ) {a v : ℝ} (ha : 0 < a) (hv : 0 < v)
    {s : Set ℝ} (hs : MeasurableSet s) :
    MarkedBoundedEq (model a c v m n s)
      (withFailure (Convolution.law (s.indicator (marginal a c v m n))) 0) :=
  (mixing c m n ha hv).law hs

/-- The only possible change of sign in a column is the sign of the
constant c. Its absolute integral is obtained by using the weight |c|. -/
private theorem column_norm (c m : ℝ) (n : ℕ) {a v x : ℝ} (ha : 0 < a) (hv : 0 < v)
    (hx : x ≠ m) :
    (∫ t in Ioi (0:ℝ), ‖prior a c n t * pdf m (v*t) x‖) = ‖marginal a c v m n x‖ := by
  have hm : ‖marginal a c v m n x‖ = marginal a |c| v m n x := by
    simp only [marginal, Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
      abs_of_nonneg (sqrt_nonneg _), abs_of_nonneg (Special.besselK_nonneg _ _),
      abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  rw [hm, ← column |c| m n ha hv hx]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have hp : 0 ≤ pdf m (v*t) x := by unfold pdf; positivity
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp, prior, abs_pow, abs_of_pos (mem_Ioi.mp ht),
    abs_of_nonneg (sqrt_nonneg _), abs_of_pos (exp_pos _)]

/-- An unbounded score can be integrated when the retained rows and
the observed marginal are separately integrable. -/
theorem score (c m : ℝ) (n : ℕ) {a v : ℝ} (ha : 0 < a) (hv : 0 < v)
    {s : Set ℝ} (hs : MeasurableSet s) {g : ℝ → ℝ} (hg : Measurable g)
    (rows : ∀ w : ℝ, 0 < w → Integrable (fun x => pdf m w x * g x))
    (hi : Integrable (fun x => s.indicator (marginal a c v m n) x * g x)) :
    ((model a c v m n s).bind fun d => integrate d (fun y => integrate y (fun x => some (g x)))) =
      some (∫ x, s.indicator (marginal a c v m n) x * g x) := by
  have eq : (fun x => s.indicator (marginal a c v m n) x * g x) =
      fun x => marginal a c v m n x * s.indicator g x := by
    funext x
    by_cases hx : x ∈ s <;> simp [hx]
  rw [eq] at hi ⊢
  have H := mixing c m n ha hv
  obtain ⟨iw, _, he⟩ := H.swap (H.scored (column_norm c m n ha hv) (hg.indicator hs) hi)
  rw [← he]
  refine ExponentialVariance.observed _ _ _ _ _ _ (fun _ => rfl) (bad := 0) rfl ?_ iw
  intro t ht
  simp_rw [← indicator_mul_right]
  exact (rows _ (mul_pos hv ht)).indicator hs

theorem moment (c m : ℝ) (n : ℕ) {a v : ℝ} (ha : 0 < a) (hv : 0 < v)
    {s : Set ℝ} (hs : MeasurableSet s)
    (hi : Integrable (fun x => s.indicator (marginal a c v m n) x * x)) :
    ((model a c v m n s).bind fun d => integrate d (fun y => integrate y some)) =
      some (∫ x, s.indicator (marginal a c v m n) x * x) :=
  score c m n ha hv hs measurable_id (fun _ => Order.integrable_first m) hi

theorem read (a c v m : ℝ) (n : ℕ) (s : Set ℝ)
    {w : ℝ → Option ℝ} {k : ℝ → Option (D (D ℝ))}
    (hw : ∀ t, w t = some (if 0 ≤ t then prior a c n t else 0))
    (hk : ∀ t, k t = some (row v m s t)) :
    bindValue (weightValue (some w) lebesgueValue) (some k) = model a c v m n s :=
  readPrior (prior a c n) v m s hw hk

#qsym_check_axioms law
#qsym_check_axioms moment
#qsym_check_axioms read
end QSym.Distribution.Gaussian.GammaVariance
