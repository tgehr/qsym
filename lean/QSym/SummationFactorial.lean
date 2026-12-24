import QSym.GeometricMomentsNewton
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! The series of a polynomial in the index times a power over the factorial of the
index: ∑ P(n)·x^n/n! = (∑ c_j/j!·x^j)·exp(x), for the coefficients c_j of P in the basis
of the binomials, and the sums of such series with factors that do not read the index. -/
noncomputable section
namespace QSym.GeometricMoments.Newton
open Distribution.StepSource Summation Nat

/-- The coefficients of the powers of x from those of the binomials. -/
def factorialChecks : List ℚ → List ℚ → ℕ → Bool
  | [], [], _ => true
  | c :: cs, n :: ns, k => decide (c.num * n.den = n.num * (c.den * k !)) && factorialChecks cs ns (k+1)
  | _, _, _ => false

theorem coefficient_eq {c n : ℚ} {k : ℕ} (h : c.num * n.den = n.num * (c.den * k !)) :
    (n : ℝ) = c / k ! := by
  have hc : (c.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr c.den_nz
  have hn : (n.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.den_nz
  have hk : ((k ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have e : (c.num : ℝ) * n.den = n.num * (c.den * k !) := by exact_mod_cast h
  rw [Rat.cast_def n, Rat.cast_def c, div_div, div_eq_div_iff hn (mul_ne_zero hc hk)]
  linear_combination -e

private theorem choose_series (x : ℝ) (k : ℕ) :
    HasSum (fun n : ℕ => (n.choose k : ℝ) * (x^n * ((n ! : ℕ) : ℝ)⁻¹)) (x^k / k ! * Real.exp x) := by
  have base : HasSum (fun n : ℕ => x^n * ((n ! : ℕ) : ℝ)⁻¹) (Real.exp x) := by
    have := NormedSpace.expSeries_div_hasSum_exp ℝ x
    rw [← Real.exp_eq_exp_ℝ] at this
    simpa [div_eq_mul_inv] using this
  have initial : ∑ i ∈ Finset.range k, (i.choose k : ℝ) * (x^i * ((i ! : ℕ) : ℝ)⁻¹) = 0 := by
    apply Finset.sum_eq_zero; intro i hi; simp [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi)]
  apply (hasSum_nat_add_iff' k).mp
  rw [initial, sub_zero]
  convert base.mul_left (x^k / k !) using 1
  funext n
  have h : ((n+k).choose k : ℝ) * (n ! : ℕ) * (k ! : ℕ) = ((n+k)! : ℕ) := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial n k
  have hn : ((n ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hk : ((k ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hs : (((n+k)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n+k))
  field_simp
  rw [← h, pow_add]; ring

private theorem newton_series (x : ℝ) : ∀ (cs ns : List ℚ) (k : ℕ), factorialChecks cs ns k = true →
    HasSum (fun n : ℕ => newton cs k n * (x^n * ((n ! : ℕ) : ℝ)⁻¹)) (x^k * polyEval ns x * Real.exp x)
  | [], [], k, _ => by simpa [newton, polyEval] using (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℝ)) 0)
  | c :: cs, m :: ns, k, h => by
    simp only [factorialChecks, Bool.and_eq_true, decide_eq_true_eq] at h
    have first := (choose_series x k).mul_left (c : ℝ)
    convert first.add (newton_series x cs ns (k+1) h.2) using 1
    · funext n; simp only [newton]; ring
    · simp only [polyEval, coefficient_eq h.1, pow_succ]; ring
  | [], _ :: _, _, h => by simp [factorialChecks] at h
  | _ :: _, [], _, h => by simp [factorialChecks] at h

/-- The inverse of the factorial as the scalar rules write it. -/
theorem inverse_factorial {one : Option ℕ} (h1 : one = some 1) (n : ℕ) :
    Value.inv (Functions.gammaR.apply (Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply
      (Functions.addN.apply (some n) one))))) = some (((n ! : ℕ) : ℝ)⁻¹) := by
  subst h1
  have hd : ∀ m : ℕ, ((n : ℝ) + 1) ≠ -(m : ℝ) := fun m h => by have := (Nat.cast_nonneg (α := ℝ) n); have := (Nat.cast_nonneg (α := ℝ) m); linarith
  have hn : ((n ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  simp [Function1.apply, Function2.apply, Functions.addN, Functions.castNZ, Functions.castZQ, Functions.castQR, Functions.gammaR, hd,
    Real.Gamma_nat_eq_factorial, Value.inv, hn]

/-- The powers of 1, which are not written, and a product of powers. -/
theorem unit_power {u : Option ℝ} (h : u = some 1) (n : ℕ) : u = u.map (fun q => q^n) := by subst h; simp
theorem product_power {f g : ℕ → Option ℝ} {x y : Option ℝ} (hf : ∀ n, f n = x.map (fun q => q^n)) (hg : ∀ n, g n = y.map (fun q => q^n))
    (n : ℕ) : Value.mul (f n) (g n) = (Value.mul x y).map (fun q => q^n) := by
  rw [hf n, hg n]; cases x <;> cases y <;> simp [Value.mul, mul_pow]

/-- What a series reads; where that is missing, so is a term. -/
def Reads (f : ℕ → Option ℝ) (v : Option ℝ) : Prop := value norm (some f) = v ∧ (v = none → ∃ n, f n = none)

private theorem present {f : ℕ → Option ℝ} {s : ℝ} (h : value norm (some f) = some s) :
    (∀ n, f n = some ((f n).getD 0)) ∧ Summable (fun n => ‖(f n).getD 0‖) ∧ HasSum (fun n => (f n).getD 0) s := by
  classical
  unfold value at h
  simp only [Option.some_bind] at h
  split at h
  · rename_i k
    refine ⟨fun n => ?_, k.2.1, ?_⟩
    · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (k.1 n); rw [ha]; rfl
    · rw [← Option.some.inj h]; exact k.2.2.hasSum
  · exact absurd h (by simp)

theorem Reads.add {f g : ℕ → Option ℝ} {u v : Option ℝ} (hf : Reads f u) (hg : Reads g v) :
    Reads (fun n => Value.add (f n) (g n)) (Value.add u v) := by
  cases u with
  | none => obtain ⟨n, hn⟩ := hf.2 rfl; exact ⟨undefined_term norm _ n (by simp [hn, Value.add]), fun _ => ⟨n, by simp [hn, Value.add]⟩⟩
  | some s => cases v with
    | none =>
      obtain ⟨n, hn⟩ := hg.2 rfl
      have e : Value.add (f n) (g n) = none := by rw [hn]; cases f n <;> rfl
      exact ⟨undefined_term norm _ n e, fun _ => ⟨n, e⟩⟩
    | some t =>
      obtain ⟨af, bf, cf⟩ := present hf.1
      obtain ⟨ag, bg, cg⟩ := present hg.1
      refine ⟨of_hasSum norm _ (fun n => (f n).getD 0 + (g n).getD 0) _ (fun n => ?_) ?_ (cf.add cg), fun h => absurd h (by simp [Value.add])⟩
      · conv_lhs => rw [af n, ag n]
        rfl
      · exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_add_le _ _) (bf.add bg)

theorem Reads.scale {f : ℕ → Option ℝ} {u : Option ℝ} (c : Option ℝ) (hf : Reads f u) :
    Reads (fun n => Value.mul c (f n)) (Value.mul c u) := by
  cases c with
  | none => exact ⟨undefined_term norm _ 0 rfl, fun _ => ⟨0, rfl⟩⟩
  | some c => cases u with
    | none => obtain ⟨n, hn⟩ := hf.2 rfl; exact ⟨undefined_term norm _ n (by simp [hn, Value.mul]), fun _ => ⟨n, by simp [hn, Value.mul]⟩⟩
    | some s =>
      obtain ⟨af, bf, cf⟩ := present hf.1
      refine ⟨of_hasSum norm _ (fun n => c * (f n).getD 0) _ (fun n => ?_) ?_ (cf.mul_left c), fun h => absurd h (by simp [Value.mul])⟩
      · conv_lhs => rw [af n]
        rfl
      · simpa only [norm_mul] using bf.mul_left ‖c‖

/-- The exponential of the language is that of the reals. -/
theorem exp_apply (x : Option ℝ) : Functions.expR.apply x = x.map Real.exp := by
  cases x <;> simp [Function1.apply, Functions.expR]

theorem factorial_reads {p : SampledPolynomial} {cs ns : List ℚ} (h : checks p cs = true) (hf : factorialChecks cs ns 0 = true)
    {test power inverse : ℕ → Option ℝ} (ht : NatTest test p) {x : Option ℝ} (hp : ∀ n, power n = x.map (fun q => q^n))
    (hi : ∀ n, inverse n = some (((n ! : ℕ) : ℝ)⁻¹)) {answer : Option ℝ} (ha : At x ns answer) :
    Reads (fun n => Value.mul (test n) (Value.mul (power n) (inverse n))) (Value.mul answer (Functions.expR.apply x)) := by
  rw [exp_apply]
  cases x with
  | none =>
    have e : Value.mul (test 0) (Value.mul (power 0) (inverse 0)) = none := by rw [hp 0]; cases test 0 <;> rfl
    have v : Value.mul answer ((none : Option ℝ).map Real.exp) = none := by cases answer <;> rfl
    rw [v]; exact ⟨undefined_term norm _ 0 e, fun _ => ⟨0, e⟩⟩
  | some u =>
    rw [ha u rfl]
    have hs := newton_series u cs ns 0 hf
    have hterm : ∀ n, Value.mul (test n) (Value.mul (power n) (inverse n)) = some (newton cs 0 n * (u^n * ((n ! : ℕ) : ℝ)⁻¹)) := by
      intro n; rw [hp n, hi n, ht n, checks_newton h n]; rfl
    refine ⟨(of_hasSum norm _ _ _ hterm ?_ hs).trans ?_, fun k => absurd k (by simp [Value.mul])⟩
    · simpa only [Real.norm_eq_abs] using hs.summable.abs
    · simp [Value.mul, pow_zero, one_mul]

end QSym.GeometricMoments.Newton
