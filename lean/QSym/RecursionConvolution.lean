import QSym.RecursionMoving
import QSym.Binomial
import Mathlib.Combinatorics.Enumerative.Catalan

/-! A recursion on the naturals whose value past zero is a multiple of the sum
of the products of two of its values whose arguments add up to the one before:
by the Catalan numbers. -/
namespace QSym.Recursion.Convolution
open Value Summation

private theorem finite_some (s : Finset ℕ) (f : ℕ → ℝ) : finite s (fun k => some (f k)) = some (∑ k ∈ s, f k) := by
  rw [finite, if_pos (fun _ _ => by rfl)]; rfl

private theorem catalan_sum (n : ℕ) : (catalan (n+1) : ℝ) = ∑ k ∈ Finset.range (n+1), (catalan k : ℝ) * (catalan (n-k) : ℝ) := by
  rw [catalan_succ, Nat.cast_sum, Finset.sum_range]
  exact Finset.sum_congr rfl fun i _ => by rw [Nat.cast_mul]

private theorem catalan_choose (n : ℕ) : (catalan n : ℝ) = ((2*n).choose n : ℝ) * ((n+1 : ℕ) : ℝ)⁻¹ := by
  have h := succ_mul_catalan_eq_centralBinom n
  rw [Nat.centralBinom_eq_two_mul_choose] at h
  rw [← h, Nat.cast_mul, mul_right_comm, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)), one_mul]

/-- The recursion with the start A and the factor C, where both are there. -/
theorem solution {F : (ℕ → Option ℝ) → Option (ℕ → Option ℝ)} {G : (ℕ → Option ℝ) → ℕ → Option ℝ} (hF : ∀ g, F g = some (G g))
    {A C : Option ℝ} {two one : Option ℕ} (hA : Binding.definedValue A = some true) (hC : Binding.definedValue C = some true) (h2 : two = some 2) (h1 : one = some 1)
    (start : ∀ g, G g 0 = A)
    (next : ∀ g n, (Functions.addN.apply (some n) one).bind (G g) =
      mul C (rangeValue (some (fun k => mul (g k) ((Functions.subN.apply (some n) (some k)).bind g))) (Functions.addN.apply (some n) one))) :
    fixedValue (some F) = some (fun n => mul (mul A (Functions.powRN.apply (mul C A) (some n)))
      (mul (Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply (Binding.chooseValue (Functions.mulN.apply two (some n)) (some n)))))
        (inv (Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply (Functions.addN.apply (some n) one))))))) := by
  subst h2 h1
  obtain ⟨a, rfl⟩ := Option.isSome_iff_exists.mp (Option.some.inj hA)
  obtain ⟨c, rfl⟩ := Option.isSome_iff_exists.mp (Option.some.inj hC)
  have more (n : ℕ) : Functions.addN.apply (some n) (some 1) = some (n+1) := by simp [Function2.apply, Functions.addN]
  have less {n k : ℕ} (h : k ≤ n) : Functions.subN.apply (some n) (some k) = some (n-k) := by simp [Function2.apply, Functions.subN, h]
  have next : ∀ g n, G g (n+1) = mul (some c) (finite (Finset.range (n+1)) (fun k => mul (g k) (g (n-k)))) := fun g n => by
    have h := next g n
    rw [more] at h
    refine h.trans (congrArg (mul (some c)) (finite_same fun k hk => ?_))
    rw [less (by have := Finset.mem_range.mp hk; omega)]; rfl
  have closed : (fun n : ℕ => mul (mul (some a) (Functions.powRN.apply (mul (some c) (some a)) (some n)))
      (mul (Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply (Binding.chooseValue (Functions.mulN.apply (some 2) (some n)) (some n)))))
        (inv (Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply (Functions.addN.apply (some n) (some 1)))))))) =
      fun n => some (a*(c*a)^n*(catalan n : ℝ)) := by
    funext n
    have h : ((n+1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    rw [more, catalan_choose]
    simp [Function1.apply, Function2.apply, Functions.castNZ, Functions.castZQ, Functions.castQR, Binding.chooseValue, Functions.mulN, Functions.powRN, Value.mul, Value.inv]
    push_cast at h
    rw [if_neg h]
  rw [closed]
  refine fixed_measured id F G hF ?_ _ ?_
  · intro n g g' h
    cases n with
    | zero => rw [start, start]
    | succ n =>
      rw [next, next]
      refine congrArg (mul (some c)) (finite_same fun k hk => ?_)
      have := Finset.mem_range.mp hk
      rw [h k (by show k < n+1; omega), h (n-k) (by show n-k < n+1; omega)]
  · intro n
    cases n with
    | zero => rw [start]; simp
    | succ n =>
      rw [next]
      have e : (fun k => mul (some (a*(c*a)^k*(catalan k : ℝ))) (some (a*(c*a)^(n-k)*(catalan (n-k) : ℝ)))) =
          fun k => some (a*(c*a)^k*(catalan k : ℝ)*(a*(c*a)^(n-k)*(catalan (n-k) : ℝ))) := rfl
      rw [e, finite_some]
      show some _ = some _
      refine congrArg some ?_
      rw [catalan_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have h : n = k + (n-k) := by have := Finset.mem_range.mp hk; omega
      have p : (c*a)^(n+1) = (c*a)*((c*a)^k*(c*a)^(n-k)) := by rw [← pow_add, ← h, pow_succ']
      rw [p]; ring

end QSym.Recursion.Convolution
