import QSym.AxiomCheck
import QSym.GeometricMomentsNewton
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Reciprocal observations of geometric rows. Absolute convergence excludes
both boundary rates, even though the alternating harmonic series converges
in the order of its partial sums. -/

noncomputable section
namespace QSym.GeometricReciprocal
open Summation GeometricMoments

private theorem series_sum {r : ℝ} (hr : |r| < 1) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1)⁻¹ * r^n)
      (if r = 0 then 1 else -Real.log (1 - r) * r⁻¹) := by
  by_cases hz : r = 0
  · subst r
    rw [if_pos rfl]
    convert hasSum_ite_eq (0 : ℕ) (1 : ℝ) using 1
    funext n
    cases n <;> simp
  rw [if_neg hz]
  convert (Real.hasSum_pow_div_log_of_abs_lt_one hr).mul_right r⁻¹ using 1
  funext n
  simp only [pow_succ, div_eq_mul_inv]
  rw [mul_right_comm _ _ (_ : ℝ)⁻¹, mul_assoc _ r, mul_inv_cancel₀ hz, mul_one, mul_comm]

/-- The logarithmic series is the first member. Each step removes its
initial term, then divides the tail by the rate. Keeping the offset as
well gives the value at rate zero without evaluating a singular quotient. -/
def At (r : Option ℝ) (k : ℕ) (v offset : Option ℝ) : Prop :=
  offset = some ((k : ℝ) + 1) ∧
  ∀ x : ℝ, r = some x → |x| < 1 → x ≠ 0 →
    ∃ y, v = some y ∧ HasSum (fun n : ℕ => ((n : ℝ) + (k + 1))⁻¹ * x^n) y

theorem At.start (r one minus : Option ℝ) (h1 : one = some 1) (hm : minus = some (-1)) :
    At r 0 (Value.mul (Value.mul minus (Functions.logR.apply (Value.add one (Value.mul r minus))))
      (Value.inv r)) one := by
  subst one minus
  refine ⟨by simp, fun x hx hr hn => ?_⟩
  subst r
  have pos : 0 < 1 - x := sub_pos.mpr (abs_lt.mp hr).2
  refine ⟨-Real.log (1-x) * x⁻¹, ?_, ?_⟩
  · simp [Value.add, Value.inv, Value.mul, Functions.logR, Function1.apply, ← sub_eq_add_neg, pos, hn]
  · simpa [hn] using series_sum hr

theorem At.step {r v offset : Option ℝ} {k : ℕ} (prev : At r k v offset)
    (one minus : Option ℝ) (h1 : one = some 1) (hm : minus = some (-1)) :
    At r (k+1) (Value.mul (Value.add v (Value.mul minus (Value.inv offset))) (Value.inv r))
      (Value.add offset one) := by
  subst one minus
  obtain ⟨rfl, prev⟩ := prev
  refine ⟨by simp [Value.add], fun x hx hr hn => ?_⟩
  obtain ⟨y,rfl,hy⟩ := prev x hx hr hn
  subst r
  refine ⟨(y - ((k:ℝ)+1)⁻¹) * x⁻¹, ?_, ?_⟩
  · simp [Value.add, Value.mul, Value.inv, hn, (Nat.cast_add_one_pos (α := ℝ) k).ne', sub_eq_add_neg]
  · have tail := ((hasSum_nat_add_iff' 1).mpr hy).mul_right x⁻¹
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, pow_zero, mul_one] at tail
    convert tail using 1
    funext n
    rw [pow_succ, mul_assoc, mul_assoc, mul_inv_cancel₀ hn, mul_one]
    push_cast
    ring_nf

private theorem divergent {r : ℝ} (hr : ¬ |r| < 1) (k : ℕ) :
    ¬ Summable (fun n : ℕ => ‖((n : ℝ) + (k + 1))⁻¹ * r^n‖) := by
  intro hs
  apply Real.not_summable_natCast_inv
  apply (summable_nat_add_iff (k+1)).mp
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) hs
  rw [Nat.cast_add, Nat.cast_add_one, norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < ((i : ℝ) + (k + 1))⁻¹)]
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (le_of_not_gt hr))

/-- Polynomial reification checks the entire denominator, including its
scale. Requiring a positive offset keeps every reciprocal defined. -/
private theorem reciprocal {den : ℕ → Option ℝ} {p : SampledPolynomial}
    (ht : NatTest den p) (a : ℚ) (k : ℕ) (ha : a ≠ 0)
    (h : Newton.sameSamples p (.mul (.constant a) (.add .index (.constant (k+1)))) = true)
    (n : ℕ) : Value.inv (den n) = some ((a:ℝ)⁻¹ * ((n : ℝ) + (k + 1))⁻¹) := by
  rw [ht n, Newton.samples_equal h]
  have hn : (a:ℝ) * ((n:ℝ)+(k+1)) ≠ 0 := mul_ne_zero (by exact_mod_cast ha) (by positivity)
  simp [SampledPolynomial.mul, SampledPolynomial.add, SampledPolynomial.index,
    SampledPolynomial.constant, Value.inv, hn, mul_inv]
  exact mul_comm ..

def row (power den : ℕ → Option ℝ) (left : Bool) (n : ℕ) : Option ℝ :=
  if left then Value.mul (Value.inv (den n)) (power n)
  else Value.mul (power n) (Value.inv (den n))

/-- This witness permits a constant multiplier to be factored out even when
it vanishes, without discarding a missing rate. -/
theorem present {power den : ℕ → Option ℝ} {r : Option ℝ} {p : SampledPolynomial}
    (hp : ∀ n, power n = r.map (fun q => q^n)) (ht : NatTest den p)
    (a : ℚ) (k : ℕ) (ha : a ≠ 0)
    (h : Newton.sameSamples p (.mul (.constant a) (.add .index (.constant (k+1)))) = true) (left : Bool) (n : ℕ) :
    (row power den left n).isSome = r.isSome := by
  cases left <;> cases r <;> simp [row, hp, reciprocal ht a k ha h, Value.mul]

theorem series {power den : ℕ → Option ℝ} {r : Option ℝ} {p : SampledPolynomial}
    (hp : ∀ n, power n = r.map (fun q => q^n)) (ht : NatTest den p)
    (a : ℚ) (k : ℕ) (ha : a ≠ 0)
    (h : Newton.sameSamples p (.mul (.constant a) (.add .index (.constant (k+1)))) = true) (left : Bool)
    (one minus : Option ℝ) (h1 : one = some 1) (hm : minus = some (-1))
    {slope v offset : Option ℝ} (hslope : slope = some (a:ℝ)) (calc_ : At r k v offset) :
    value norm (some (row power den left)) =
      Binding.guardValue (Value.and (Value.lt minus r) (Value.lt r one))
        (Value.mul (Value.inv slope)
          (Binding.conditionalValue (Value.nonzero r) v (Value.inv offset))) := by
  subst one minus
  have hne : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  cases r with
  | none =>
    apply undefined_term _ _ 0
    cases left <;> simp [row, hp, Value.mul]
  | some r =>
    have he : row power den left = fun n : ℕ =>
        some ((a:ℝ)⁻¹ * (((n:ℝ) + (k+1))⁻¹ * r^n)) := by
      funext n
      cases left <;> simp [row, hp, reciprocal ht a k ha h, Value.mul, mul_assoc, mul_left_comm, mul_comm]
    rw [he]
    by_cases hr : |r| < 1
    · have ⟨lo, hi⟩ := abs_lt.mp hr
      by_cases hz : r = 0
      · subst r
        have hs : HasSum (fun n : ℕ => ((n:ℝ) + (k+1))⁻¹ * (0:ℝ)^n) ((k:ℝ)+1)⁻¹ := by
          convert hasSum_ite_eq (0 : ℕ) (((k:ℝ)+1)⁻¹) using 1
          funext n
          cases n <;> simp
        have actual := hs.mul_left (a:ℝ)⁻¹
        rw [of_hasSum _ _ _ _ (fun _ => rfl) actual.summable.norm actual]
        simp [Value.lt, Value.and, Value.nonzero, Binding.guardValue, Binding.conditionalValue,
          Value.mul, Value.inv, calc_.1, hslope, hne, (Nat.cast_add_one_pos (α := ℝ) k).ne']
      obtain ⟨y,hv,hy⟩ := calc_.2 r rfl hr hz
      have actual := hy.mul_left (a:ℝ)⁻¹
      rw [of_hasSum _ _ _ _ (fun _ => rfl) actual.summable.norm actual]
      simp [Value.lt, Value.and, lo, hi, Value.nonzero, Binding.guardValue, Binding.conditionalValue,
        Value.mul, Value.inv, hslope, hv, hne, hz]
    · have hn : ¬ Summable (fun n : ℕ => ‖(a:ℝ)⁻¹ * (((n:ℝ) + (k+1))⁻¹ * r^n)‖) := by
        intro s
        apply divergent hr k
        simpa [norm_mul, norm_inv, ← mul_assoc, hne, ha, mul_inv_cancel₀ (norm_ne_zero_iff.mpr ha)] using s.mul_left ‖(a:ℝ)‖
      simp only [Real.norm_eq_abs] at hn
      rw [abs_lt] at hr
      by_cases lo : -1 < r
      · have hi : ¬ r < 1 := fun hi => hr ⟨lo, hi⟩
        simp [value, hn, Value.lt, Value.and, Binding.guardValue, lo, hi]
      · simp [value, hn, Value.lt, Value.and, Binding.guardValue, lo]

/-- A source expression may take the partial reciprocal before embedding a
rational observation in the real weight. -/
def rowQR (power : ℕ → Option ℝ) (den : ℕ → Option ℚ) (left : Bool) (n : ℕ) : Option ℝ :=
  let t := Functions.castQR.apply (Functions.invQ.apply (den n))
  if left then Value.mul t (power n) else Value.mul (power n) t

private theorem rowQR_eq (power : ℕ → Option ℝ) (den : ℕ → Option ℚ) (left : Bool) :
    rowQR power den left = row power (fun n => Functions.castQR.apply (den n)) left := by
  have cast_inv (v : Option ℚ) : Functions.castQR.apply (Functions.invQ.apply v) =
      Value.inv (Functions.castQR.apply v) := by
    cases v with
    | none => rfl
    | some v =>
      by_cases h : v = 0 <;> simp [Functions.invQ, Functions.castQR, Function1.apply, Value.inv, h]
  funext n
  simp only [rowQR, row, cast_inv]

theorem presentQR {power : ℕ → Option ℝ} {den : ℕ → Option ℚ} {r : Option ℝ} {p : SampledPolynomial}
    (hp : ∀ n, power n = r.map (fun q => q^n))
    (ht : NatTest (fun n => Functions.castQR.apply (den n)) p)
    (a : ℚ) (k : ℕ) (ha : a ≠ 0)
    (h : Newton.sameSamples p (.mul (.constant a) (.add .index (.constant (k+1)))) = true) (left : Bool) (n : ℕ) :
    (rowQR power den left n).isSome = r.isSome := by
  rw [rowQR_eq]
  exact present hp ht a k ha h left n

theorem seriesQR {power : ℕ → Option ℝ} {den : ℕ → Option ℚ} {r : Option ℝ} {p : SampledPolynomial}
    (hp : ∀ n, power n = r.map (fun q => q^n))
    (ht : NatTest (fun n => Functions.castQR.apply (den n)) p)
    (a : ℚ) (k : ℕ) (ha : a ≠ 0)
    (h : Newton.sameSamples p (.mul (.constant a) (.add .index (.constant (k+1)))) = true) (left : Bool)
    (one minus : Option ℝ) (h1 : one = some 1) (hm : minus = some (-1))
    {slope v offset : Option ℝ} (hslope : slope = some (a:ℝ)) (calc_ : At r k v offset) :
    value norm (some (rowQR power den left)) =
      Binding.guardValue (Value.and (Value.lt minus r) (Value.lt r one))
        (Value.mul (Value.inv slope)
          (Binding.conditionalValue (Value.nonzero r) v (Value.inv offset))) := by
  rw [rowQR_eq]
  exact series hp ht a k ha h left one minus h1 hm hslope calc_

#qsym_check_axioms present
#qsym_check_axioms series
#qsym_check_axioms presentQR
#qsym_check_axioms seriesQR

end QSym.GeometricReciprocal
