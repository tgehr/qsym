import QSym.Numeric
import QSym.Automaton

/-! Exact finite-state probabilities for rational symbol weights.

Factor out a common denominator before exponentiation, leaving a matrix
of natural weights. For symbolic lengths this gives a matrix power. For
literal lengths the kernel can check even large ratios by binary powering.
-/
noncomputable section
namespace QSym.Distribution.Automaton

variable {k : ℕ}

/-- Weight of each transition, adding both symbols if they reach the same state. -/
def counts (a b : ℕ) (step : Fin k → Bool → Fin k) : Matrix (Fin k) (Fin k) ℕ :=
  Matrix.of fun i j => (if step i false = j then a else 0) + (if step i true = j then b else 0)

/-- The denominator is paid once per input symbol, including for merging edges. -/
theorem probability_ratio (n a b den : ℕ) (step : Fin k → Bool → Fin k)
    (accept : Fin k → Bool) (s : Fin k) :
    probability n (a / den : ℝ) (b / den : ℝ) step accept s =
      (((counts a b step ^ n).mulVec (fun j => if accept j then (1:ℕ) else 0) s : ℕ) : ℝ) /
        (den:ℝ)^n := by
  let f := Nat.castRingHom ℝ
  let v : Fin k → ℕ := fun j => if accept j then 1 else 0
  have h : matrix (a / den : ℝ) (b / den : ℝ) step =
      (den:ℝ)⁻¹ • (counts a b step).map f := by
    ext i j
    simp [matrix, counts, f, div_eq_mul_inv]
    split_ifs <;> ring
  have hv : (fun j => if accept j then (1:ℝ) else 0) = f ∘ v := by
    funext j; simp [v, f]
  rw [probability, score, h, hv, smul_pow,
    ← show (counts a b step ^ n).map f = ((counts a b step).map f) ^ n from
      map_pow f.mapMatrix _ _, Matrix.smul_mulVec_assoc, Pi.smul_apply, smul_eq_mul,
    ← f.map_mulVec (counts a b step ^ n) v s, inv_pow, mul_comm, ← div_eq_mul_inv]
  rfl

/-- Check the transition matrix and final column supplied by a symbolic result. -/
theorem probability_matrix (n a b den : ℕ) (step : Fin k → Bool → Fin k)
    (accept : Fin k → Bool) (s : Fin k) (A : Matrix (Fin k) (Fin k) ℕ) (v : Fin k → ℕ)
    (h : (∀ i j, A i j = counts a b step i j) ∧ (∀ i, v i = if accept i then 1 else 0)) :
    probability n (a / den : ℝ) (b / den : ℝ) step accept s =
      (((A ^ n).mulVec v s : ℕ) : ℝ) / (den:ℝ)^n := by
  rw [probability_ratio, Matrix.ext h.1, funext h.2]

namespace PowerCheck

abbrev Mat (k : ℕ) := Matrix (Fin k) (Fin k) ℕ

/-- A dot product the kernel can reduce without enumerating a Finset. -/
def dot (a b : Fin k → ℕ) : ℕ := Fin.foldr k (fun i x => a i * b i + x) 0

theorem dot_eq (a b : Fin k → ℕ) : dot a b = dotProduct a b := by
  unfold dot dotProduct
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.foldr_succ, Fin.sum_univ_succ]
    exact congrArg (_ + ·) (ih (fun i => a i.succ) (fun i => b i.succ))

def mul (A B : Mat k) : Mat k := Matrix.of fun i j => dot (A i) (fun m => B m j)

theorem mul_eq (A B : Mat k) : mul A B = A * B := by
  ext i j
  exact dot_eq (A i) (fun m => B m j)

/-- Raise `A` to the low `bits` of the exponent by repeated squaring.
The zero test stops reduction as soon as there are no more significant
bits. Thus `n` itself is a safe fuel bound without computing a logarithm. -/
def binary (A : Mat k) : ℕ → ℕ → Mat k
  | 0, _ => 1
  | bits+1, n =>
    if n = 0 then 1 else
    let t := binary A bits (n/2)
    let u := mul t t
    if n%2 = 1 then mul u A else u

theorem binary_eq (A : Mat k) (bits n : ℕ) (h : n < 2^bits) :
    binary A bits n = A^n := by
  induction bits generalizing n with
  | zero =>
    have hn : n = 0 := by simpa using h
    simp [hn, binary]
  | succ bits ih =>
    by_cases hn : n = 0
    · simp [hn, binary]
    rw [pow_succ] at h
    have hhalf := ih (n/2) ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr h)
    have hsum := Nat.div_add_mod n 2
    rw [two_mul] at hsum
    simp only [binary, if_neg hn, hhalf, mul_eq, ← pow_add]
    rcases Nat.mod_two_eq_zero_or_one n with he | ho
    · rw [he, add_zero] at hsum
      simp [he, hsum]
    · rw [ho] at hsum
      simp only [ho, ↓reduceIte, ← pow_succ, hsum]

/-- Compare ratios by cross multiplication, so the emitter can reduce fractions.
Use binary powering on both sides. The term elaborator can reduce this even
when the exponent is above the limit for ordinary natural powers. Compare
the natural products directly to avoid unfolding recursive multiplication. -/
def check (n den : ℕ) (A : Mat k) (accept : Fin k → Bool) (s : Fin k)
    (num denom : ℕ) : Bool :=
  den != 0 && denom != 0 &&
    Nat.beq (dot (binary A n n s) (fun j => if accept j then 1 else 0) * denom)
      (num * Numeric.power n den n)

end PowerCheck

/-- Kernel-check an exact probability for a concrete length. The premise
reduces to a Boolean equality, without a native evaluator. -/
theorem probability_eq (n a b den : ℕ) (step : Fin k → Bool → Fin k)
    (accept : Fin k → Bool) (s : Fin k) (num denom : ℕ)
    (h : PowerCheck.check n den (counts a b step) accept s num denom = true) :
    probability n (a / den : ℝ) (b / den : ℝ) step accept s = (num:ℝ) / denom := by
  simp only [PowerCheck.check, Numeric.power_sound n den n le_rfl, Bool.and_eq_true, bne_iff_ne, Nat.beq_eq,
    PowerCheck.binary_eq _ _ _ Nat.lt_two_pow_self, PowerCheck.dot_eq] at h
  rw [probability_ratio, div_eq_div_iff (pow_ne_zero n (Nat.cast_ne_zero.mpr h.1.1))
    (Nat.cast_ne_zero.mpr h.1.2), ← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_mul]
  exact congrArg (Nat.cast : ℕ → ℝ) h.2

/-- Certify both Boolean masses with a single matrix power. -/
theorem one_sub_ratio (num denom other : ℕ)
    (h : (denom != 0 && other + num == denom) = true) :
    1 - (num:ℝ) / denom = (other:ℝ) / denom := by
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
  rw [sub_eq_iff_eq_add, ← add_div, ← Nat.cast_add, h.2,
    div_self (Nat.cast_ne_zero.mpr h.1)]

/-- Check the common denominator of the two input weights once. -/
theorem ratio_sum (a b den : ℕ) (h : (den != 0 && a + b == den) = true) :
    (a:ℝ) / den + (b:ℝ) / den = 1 :=
  eq_sub_iff_add_eq.mp (one_sub_ratio b den a h).symm

/-- Replace the acceptance probability and its complement together.
The same transport handles both an evaluated ratio and a matrix power. -/
theorem report_probability {d : Option (D Bool)} {p hit miss : ℝ}
    (law : TotalEq d (some (IndependentProduct.two (1 - p) p false true)))
    (weight : p = hit) (complement : 1 - hit = miss) :
    TotalEq d (some (IndependentProduct.two miss hit false true)) :=
  complement ▸ weight ▸ law

#qsym_check_axioms probability_ratio
#qsym_check_axioms probability_matrix
#qsym_check_axioms probability_eq
#qsym_check_axioms one_sub_ratio
#qsym_check_axioms ratio_sum
#qsym_check_axioms report_probability

end QSym.Distribution.Automaton
