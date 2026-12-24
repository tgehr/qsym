import QSym.DistributionWeightedAffine
import QSym.GaussianConvolution
import QSym.UniformPartition

/-! Completion of the square in a raw weighted row. The two normalizers
    and the value of the exponent at its vertex are part of the law.
    A row equality certifies the product, including its overall scale. -/
noncomputable section
namespace QSym.Distribution.Gaussian.Raw
open MeasureTheory
variable {α : Type}

def row (q : ℝ → Option ℝ) (k : ℝ → Option (D α)) (x : ℝ) (f : α → ℝ) :=
  integrate ((scaleValue (Value.mul (some 1) (q x)) (k x)).getD .invalid) (fun z => some (f z))

def factored (x a : ℝ) := Real.exp x * a
theorem factor_exp (x : ℝ) : Real.exp x = factored x 1 := by simp [factored]
theorem factor_left (x a b : ℝ) : factored x a * b = factored x (a*b) := by simp [factored, mul_assoc]
theorem factor_right (x a b : ℝ) : a * factored x b = factored x (a*b) := by simp [factored, mul_left_comm]
theorem factor_flat (x y a : ℝ) : factored x (factored y a) = factored (x+y) a := by
  simp [factored, Real.exp_add, mul_assoc]
theorem factor_pair (x y a b : ℝ) : factored x a * factored y b = factored (x+y) (a*b) := by
  simp [factored, Real.exp_add, mul_mul_mul_comm]

def density (v m c k d x : ℝ) :=
  (Real.sqrt (2*v*Real.pi))⁻¹ * (Real.sqrt d)⁻¹ * Real.exp (-(k)*(x-m)^2+c)

def law (v m c k d : ℝ) := Convolution.law (density v m c k d)

theorem checked (p a b : ℝ) {v m c k d : ℝ} {q : ℝ → Option ℝ} {g : ℝ → Option (D (D ℝ))}
    (ha : a ≠ 0) (hp : 0 < p) (hv : v * p = 1)
    (action : 0 < v → ∀ (f : D ℝ → ℝ) (x : ℝ), Value.mul (some |a|⁻¹) (row q g x f) =
      some (density v m c k d (a*x+b) * f (.dirac (a*x+b)))) :
    MarkedBoundedEq (bindValue (weightValue (some q) lebesgueValue) (some g))
      (withFailure (law v m c k d) 0) := by
  intro f _ _
  have hpos : 0 < v := pos_of_mul_pos_left (by rw [hv]; norm_num) hp.le
  rw [Marks.with_failure_zero]
  change partialIntegral volume (fun x => row q g x f) =
    partialIntegral volume (fun x => some (density v m c k d x * f (.dirac x)))
  apply GraphFibre.affine_integral a b ha
  exact fun x => (action hpos f x).symm

#qsym_check_axioms checked

theorem coeff (f : D ℝ → ℝ) {s t u v : ℝ} (h : s = t) (i : u = v) :
    s * f (.dirac u) = t * f (.dirac v) := by rw [h, i]

theorem sqrt_cube (x : ℝ) (hx : 0 ≤ x) : Real.sqrt x ^ 3 = x * Real.sqrt x := by
  rw [pow_succ, Real.sq_sqrt hx]

macro "qsym_raw_gaussian " p:term:max a:term:max b:term:max : tactic => `(tactic| (
  refine checked $p $a $b (by norm_num) (by positivity) ?_ ?_
  · ring_nf <;> norm_num <;> ring
  intro hv f x
  norm_num [row, density, Functions.castQR, Functions.castZQ, Functions.castNZ, Functions.sqrtR,
    Functions.expR, Functions.pi, Function1.apply, Value.inv, Value.mul, Real.pi_pos.le,
    Real.pi_pos.ne', scaleValue, integrate]
  all_goals simp only [factor_exp, factor_left, factor_right, factor_pair, factor_flat]
  all_goals congr 1
  · ring_nf <;> (try simp (disch := positivity) only [sqrt_cube, Real.sq_sqrt]) <;> ring
  try simp only [neg_div, mul_neg, neg_mul] at hv
  try simp only [← mul_assoc]
  refine coeff f ?_ (by ring)
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  simp (disch := first | positivity | linarith only [hv]) only
    [mul_pow, inv_pow, Real.sq_sqrt, one_pow, mul_one, one_mul]
  apply inv_injective
  simp only [mul_inv, inv_inv, inv_pow, inv_div]
  ring_nf <;> (try simp (disch := positivity) only [sqrt_cube, Real.sq_sqrt]) <;> ring
))


/-- The same row identity gives a posterior whenever the evidence is
    positive. Keep normalization separate from gathering factors. -/
theorem posterior (p c k d : ℝ) {v m : ℝ} {source : Option (D (D ℝ))}
    (hp : 0 < p) (hv : v * p = 1) (hk : 2 * k = p) (hd : 0 < d)
    (h : MarkedBoundedEq source (withFailure (law v m c k d) 0)) :
    MarkedBoundedNormalized source (withFailure (Convolution.law (pdf m v)) 0) := by
  have pos : 0 < v := pos_of_mul_pos_left (by rw [hv]; norm_num) hp.le
  have inv : (2 * v)⁻¹ = k := by
    apply inv_eq_of_mul_eq_one_right
    rw [mul_comm 2 v, mul_assoc, hk, hv]
  let z := Real.exp c * (Real.sqrt d)⁻¹
  have hz : 0 < z := by unfold z; positivity
  have pair (f : D ℝ → ℝ) :
      ((withFailure (law v m c k d) 0).bind fun t => integrate t (fun x => some (f x))) =
        Value.mul (some z) ((withFailure (Convolution.law (pdf m v)) 0).bind fun t =>
          integrate t (fun x => some (f x))) := by
    rw [Marks.with_failure_zero, Marks.with_failure_zero]
    change partialIntegral volume (fun x => some (density v m c k d x * f (.dirac x))) =
      Value.mul (some z) (partialIntegral volume (fun x => some (pdf m v x * f (.dirac x))))
    rw [← partialIntegral_scale_nonzero volume z hz.ne']
    congr 1
    funext x
    simp only [density, pdf, inv, Real.exp_add, z, Value.mul, Option.some.injEq]
    ring_nf
  refine ⟨z, hz, ?_, ?_⟩
  · rw [h.mass]
    have e : massValue (withFailure (law v m c k d) 0) =
        Value.mul (some z) (massValue (withFailure (Convolution.law (pdf m v)) 0)) := pair (fun _ => 1)
    rw [e, Marks.mass, mass_one m pos]
    simp [Value.mul]
  intro f hf hb
  have scaled : ((scaleValue (some z⁻¹) source).bind fun t => integrate t (fun x => some (f x))) =
      Value.mul (some z⁻¹) (source.bind fun t => integrate t (fun x => some (f x))) := by
    cases source <;> rfl
  rw [scaled, h f hf hb, pair]
  cases ((withFailure (Convolution.law (pdf m v)) 0).bind fun t => integrate t (fun x => some (f x))) <;>
    simp [Value.mul, ← mul_assoc, hz.ne']

#qsym_check_axioms posterior

macro "qsym_gaussian_condition " p:term:max c:term:max k:term:max d:term:max a:term:max b:term:max : tactic => `(tactic| (
  refine posterior $p $c $k $d (by positivity) ?_ (by ring) (by positivity) ?_
  · ring_nf <;> norm_num <;> ring
  qsym_raw_gaussian $p $a $b
))

end QSym.Distribution.Gaussian.Raw
