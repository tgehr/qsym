import QSym.SummationRealSelector

/-! Absolute summation of the increments of a decreasing real sequence. -/
noncomputable section
namespace QSym.Summation
open Filter
open scoped Topology

/-- Only the increments need to be summable. The survival probability of a
loop can decrease to zero as slowly as the reciprocal of its iteration count. -/
theorem decreasing_tail (f : ℕ → Option ℝ) (g : ℕ → ℝ) (l c : ℝ)
    (decr : ∀ n, g (n+1) ≤ g n) (limit : Tendsto g atTop (𝓝 l))
    (row : ∀ n, f n = some (c * (g n - g (n+1)))) :
    value norm (some f) = some (c * (g 0 - l)) := by
  have nonneg (n : ℕ) := sub_nonneg.mpr (decr n)
  have sum : HasSum (fun n => g n - g (n+1)) (g 0 - l) := by
    apply (hasSum_iff_tendsto_nat_of_nonneg nonneg _).2
    simp_rw [Finset.sum_range_sub']
    exact tendsto_const_nhds.sub limit
  apply of_hasSum _ _ _ _ row _ (sum.mul_left c)
  simpa only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (nonneg _)] using
    sum.summable.mul_left ‖c‖

theorem reciprocal_tail_step (a : ℝ) (ha : 0 < a) (n : ℕ) :
    (((n+1 : ℕ) : ℝ) + a)⁻¹ ≤ ((n : ℝ) + a)⁻¹ := by
  apply inv_anti₀ (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) ha)
  exact add_le_add_right (by exact_mod_cast Nat.le_succ n) _

theorem reciprocal_tail_limit (a : ℝ) : Tendsto (fun n : ℕ => ((n : ℝ) + a)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := a)))

theorem reciprocal_pair (f : ℕ → Option ℝ) (a c : ℝ) (ha : 0 < a)
    (row : ∀ n, f n = some (c * ((n : ℝ) + a)⁻¹ * ((n : ℝ) + a + 1)⁻¹)) :
    value norm (some f) = some (c * a⁻¹) := by
  let g := fun n : ℕ => ((n : ℝ) + a)⁻¹
  have pos (n : ℕ) : 0 < (n : ℝ) + a := add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) ha
  have difference (n : ℕ) : f n = some (c * (g n - g (n+1))) := by
    rw [row]
    congr 1
    dsimp [g]
    rw [Nat.cast_succ, add_right_comm (n : ℝ) 1 a]
    field_simp [(pos n).ne', (show 0 < (n : ℝ) + a + 1 by linarith [pos n]).ne']
  simpa [g] using decreasing_tail f g 0 c (reciprocal_tail_step a ha) (reciprocal_tail_limit a) difference

/-- A rational-valued series has the same value whenever its real image
converges absolutely to a rational. -/
theorem value_rat_of_cast {ι : Type} (f : ι → Option ℚ) (v : ℚ)
    (known : value norm (some (fun n => Functions.castQR.apply (f n))) = some (v : ℝ)) :
    value norm (some f) = some v := by
  classical
  let g := fun n => (f n).getD 0
  have total (n : ι) : f n = some (g n) := by
    cases e : f n with
    | some q => simp [g, e]
    | none =>
      have hole : Functions.castQR.apply (f n) = none := by simp [e, Function1.apply]
      rw [undefined_term norm _ n hole] at known
      contradiction
  have embed : (fun n => Functions.castQR.apply (f n)) = (fun n => some (g n : ℝ)) := by
    funext n
    rw [total n]
    simp [Functions.castQR, Function1.apply]
  rw [embed] at known
  simp only [value, Option.some_bind, Option.getD_some, Option.isSome_some, implies_true, true_and] at known
  split at known
  next ok =>
    have hv := Option.some.inj known
    apply of_hasSum _ _ _ _ total
    · simpa only [Rat.norm_cast_real] using ok.1
    · apply Rat.isEmbedding_coe_real.isInducing.tendsto_nhds_iff.mpr
      change Tendsto (fun s : Finset ι => ((∑ i ∈ s, g i : ℚ) : ℝ)) atTop (𝓝 (v : ℝ))
      simp only [Rat.cast_sum]
      exact hv ▸ ok.2.hasSum
  next => contradiction

def reciprocalPairRow (a c : Option ℝ) (n : Option ℕ) : Option ℝ :=
  let x := Value.add (realIndexN n) a
  Value.mul (Value.mul c (Value.inv x)) (Value.inv (Value.add x (some ((1 : ℤ) : ℝ))))

theorem match_reciprocal_pair (f : ℕ → Option ℝ) (a c output : Option ℝ) (A C V : ℚ)
    (pos : 0 < A) (answer : C * A⁻¹ = V) (ha : a = some (A : ℝ)) (hc : c = some (C : ℝ))
    (out : output = some (V : ℝ))
    (check : ∀ n, realMatch (f n) (reciprocalPairRow a c (some n)) = some true) :
    value norm (some f) = output := by
  subst a c output V
  have hA : 0 < (A : ℝ) := by exact_mod_cast pos
  rw [Rat.cast_mul, Rat.cast_inv]
  apply reciprocal_pair f _ _ hA
  intro n
  have hn : 0 < (n : ℝ) + A := add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) hA
  have hs : 0 < (n : ℝ) + A + 1 := by linarith
  have h := eq_of_realMatch (check n)
  simpa [reciprocalPairRow, realIndexN, realIndexZ, Functions.castNZ, Functions.castZQ, Functions.castQR,
    Function1.apply, Value.add, Value.mul, Value.inv, hn.ne', hs.ne'] using h

theorem match_reciprocal_pair_Q (f : ℕ → Option ℚ) (a c : Option ℝ) (output : Option ℚ) (A C V : ℚ)
    (pos : 0 < A) (answer : C * A⁻¹ = V) (ha : a = some (A : ℝ)) (hc : c = some (C : ℝ))
    (out : output = some V)
    (check : ∀ n, realMatch (Functions.castQR.apply (f n)) (reciprocalPairRow a c (some n)) = some true) :
    value norm (some f) = output :=
  (value_rat_of_cast f V (match_reciprocal_pair _ _ _ _ A C V pos answer ha hc rfl check)).trans out.symm

/-- The narrowed spelling has independently simplified rational offsets. -/
def rationalPairRow (a b c : ℚ) (n : ℕ) : Option ℚ :=
  let i := Functions.castZQ.apply (Functions.castNZ.apply (some n))
  let inverse := fun k => Functions.invQ.apply (Functions.addQ.apply i (some k))
  Functions.mulQ.apply (Functions.mulQ.apply (some c) (inverse a)) (inverse b)

theorem rationalPairRow_some (a b c : ℚ) (n : ℕ) (ha : 0 < a) (hb : 0 < b) :
    rationalPairRow a b c n = some (c * ((n : ℚ)+a)⁻¹ * ((n : ℚ)+b)⁻¹) := by
  have p : 0 < (n : ℚ) + a := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) ha
  have q : 0 < (n : ℚ) + b := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hb
  simp [rationalPairRow, Functions.castZQ, Functions.castNZ, Functions.invQ,
    Functions.addQ, Functions.mulQ, Function1.apply, Function2.apply, p.ne', q.ne']

theorem rationalPairRow_cast (a b c : ℚ) (n : ℕ) (pos : 0 < a) (succ : b = a + 1) :
    Functions.castQR.apply (rationalPairRow a b c n) =
      reciprocalPairRow (some (a : ℝ)) (some (c : ℝ)) (some n) := by
  subst b
  have p : 0 < (n : ℝ) + a := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (by exact_mod_cast pos)
  have q : 0 < (n : ℝ) + a + 1 := by linarith
  rw [rationalPairRow_some a (a+1) c n pos (by linarith)]
  simp [reciprocalPairRow, realIndexN, realIndexZ, Functions.castNZ, Functions.castZQ, Functions.castQR,
    Function1.apply, Value.add, Value.mul, Value.inv, p.ne', q.ne', ← _root_.add_assoc]

theorem match_rational_pair (f : ℕ → Option ℝ) (output : Option ℝ) (a b c v : ℚ)
    (pos : 0 < a) (succ : b = a + 1) (answer : c * a⁻¹ = v) (out : output = some (v : ℝ))
    (check : ∀ n, realMatch (f n) (Functions.castQR.apply (rationalPairRow a b c n)) = some true) :
    value norm (some f) = output :=
  match_reciprocal_pair _ _ _ _ a c v pos answer rfl rfl out
    (fun n => (rationalPairRow_cast a b c n pos succ) ▸ check n)

theorem match_rational_pair_Q (f : ℕ → Option ℚ) (output : Option ℚ) (a b c v : ℚ)
    (pos : 0 < a) (succ : b = a + 1) (answer : c * a⁻¹ = v) (out : output = some v)
    (check : ∀ n, realMatch (Functions.castQR.apply (f n))
      (Functions.castQR.apply (rationalPairRow a b c n)) = some true) :
    value norm (some f) = output :=
  (value_rat_of_cast f v (match_rational_pair _ _ a b c v pos succ answer rfl check)).trans out.symm

end QSym.Summation
