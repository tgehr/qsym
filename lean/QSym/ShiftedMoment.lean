import QSym.GeometricMomentsNewton

/-! Partial sums with a parameter-dependent displacement. In particular a
mean computed elsewhere can occur in every term of a central moment. -/

noncomputable section
namespace QSym.ShiftedMoment
open Summation

/-- Moving a guard out of a sum requires a nonempty index type, but
requires no convergence assumption on the guarded expression. -/
theorem invariant_guard {ι α : Type} [AddCommMonoid α] [TopologicalSpace α] [T2Space α]
    (w : α → ℝ) (i : ι) (p : Option Bool) (f : ι → Option α) :
    value w (some (fun k => Binding.guardValue p (f k))) = Binding.guardValue p (value w (some f)) := by
  by_cases h : p = some true
  · simp [Binding.guardValue, h]
  · rw [undefined_term w _ i (by simp [Binding.guardValue, h])]
    simp [Binding.guardValue, h]

private theorem shifted_sum {r : ℝ} (hr : ‖r‖ < 1) (d : ℝ) :
    HasSum (fun n : ℕ => ((n : ℝ)+d)^2 * r^n)
      ((1-r)⁻¹ * (r * ((1-r)⁻¹)^2 + (d + r * (1-r)⁻¹)^2)) := by
  have h2 : HasSum (fun n : ℕ => (n.choose 2 : ℝ) * r^n) (r^2 / (1-r)^3) := by
    have tail := (hasSum_choose_mul_geometric_of_norm_lt_one 2 hr).mul_right (r^2)
    apply (hasSum_nat_add_iff' 2).mp
    have zero : ∑ i ∈ Finset.range 2, (i.choose 2 : ℝ) * r^i = 0 := by
      apply Finset.sum_eq_zero
      intro i hi; simp [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi)]
    rw [zero, sub_zero]
    simpa [pow_add, mul_assoc, div_eq_mul_inv, mul_comm, mul_left_comm] using tail
  have choose (n : ℕ) : 2 * (n.choose 2 : ℝ) = n * ((n : ℝ)-1) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      push_cast
      linear_combination ih
  have h1 := (hasSum_coe_mul_geometric_of_norm_lt_one hr).mul_left (2*d+1)
  have h0 := (hasSum_geometric_of_norm_lt_one hr).mul_left (d^2)
  convert (h2.mul_left 2).add (h1.add h0) using 1
  · funext n
    dsimp
    linear_combination -(r^n) * choose n
  · have ne : 1-r ≠ 0 := by
      intro e
      have : r = 1 := by linarith
      simp [this] at hr
    field_simp [ne]
    ring

private theorem divergent {r : ℝ} (hr : ¬ ‖r‖ < 1) (d : ℝ) :
    ¬ Summable (fun n : ℕ => ‖((n : ℝ)+d)^2 * r^n‖) := by
  intro hs
  apply hr
  apply summable_geometric_iff_norm_lt_one.mp
  apply Summable.of_norm_bounded_eventually_nat _ hs
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (1-d)] with n hn
  rw [norm_mul, Real.norm_eq_abs (((n : ℝ)+d)^2), abs_of_nonneg (sq_nonneg _)]
  apply le_mul_of_one_le_left (norm_nonneg _)
  have h : 1 ≤ (n : ℝ) + d := by linarith
  nlinarith

def row (power : ℕ → Option ℝ) (d : Option ℝ) (left first : Bool) (n : ℕ) :=
  let i := Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply (some n)))
  let sq := (if first then Value.add i d else Value.add d i).map (fun x => x^2)
  if left then Value.mul sq (power n) else Value.mul (power n) sq

theorem present {power : ℕ → Option ℝ} {r : Option ℝ} (hp : ∀ n, power n = r.map (fun q => q^n))
    (d : Option ℝ) (left first : Bool) (n : ℕ) :
    (row power d left first n).isSome = (Value.add r d).isSome := by
  cases left <;> cases first <;> cases r <;> cases d <;>
    simp [row, hp, Value.add, Value.mul, Functions.castQR, Functions.castZQ, Functions.castNZ, Function1.apply]

private def inverse (r one minus : Option ℝ) := Value.inv (Value.add one (Value.mul minus r))

theorem series {power : ℕ → Option ℝ} {r : Option ℝ} (hp : ∀ n, power n = r.map (fun q => q^n))
    (d : Option ℝ) (left first : Bool) (one minus : Option ℝ) (h1 : one = some 1) (hm : minus = some (-1)) :
    value norm (some (row power d left first)) =
      Binding.guardValue (Value.lt (Value.abs r) one)
        (Value.mul (inverse r one minus)
          (Value.add (Value.mul r ((inverse r one minus).map (fun x => x^2)))
            ((Value.add d (Value.mul r (inverse r one minus))).map (fun x => x^2)))) := by
  subst one minus
  cases r with
  | none =>
    apply undefined_term _ _ 0
    cases left <;> simp [row, hp, Value.mul]
  | some r =>
    cases d with
    | none =>
      rw [undefined_term _ _ 0 (by cases left <;> cases first <;> simp [row, hp, Value.add, Value.mul])]
      simp [Binding.guardValue, Value.mul, Value.add, apply_ite]
    | some d =>
      have hrow : row power (some d) left first = fun n : ℕ => some (((n : ℝ)+d)^2 * r^n) := by
        funext n
        cases left <;> cases first <;> simp [row, hp, Value.add, Value.mul, Functions.castQR,
          Functions.castZQ, Functions.castNZ, Function1.apply, _root_.add_comm, mul_comm]
      rw [hrow]
      by_cases hr : ‖r‖ < 1
      · have ne : 1-r ≠ 0 := by
          intro e
          have : r = 1 := by linarith
          simp [this] at hr
        have hs := shifted_sum hr d
        rw [of_hasSum _ _ _ _ (fun _ => rfl) hs.summable.norm hs]
        simp [Value.abs, Value.lt, Value.mul, Binding.guardValue, ← Real.norm_eq_abs, hr,
          inverse, Value.inv, Value.add, ← sub_eq_add_neg, ne]
      · have h := divergent hr d
        simp only [Real.norm_eq_abs] at hr h
        simp [value, Real.norm_eq_abs, h, Value.abs, Value.lt, Binding.guardValue, hr]
end QSym.ShiftedMoment
