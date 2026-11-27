import QSym.SummationDecreasingTail

/-! Absolute telescoping with a finite natural shift. -/
noncomputable section
namespace QSym.Summation
open Filter
open scoped Topology

/-- The differences `g n - g (n+d)` sum to a boundary term with exactly
`d` summands. The decreasing sequence itself need not be summable. -/
theorem decreasing_shift_tail (f : ℕ → Option ℝ) (g : ℕ → ℝ) (l c : ℝ) (d : ℕ)
    (decr : ∀ n, g (n+1) ≤ g n) (limit : Tendsto g atTop (𝓝 l))
    (row : ∀ n, f n = some (c * (g n - g (n+d)))) :
    value norm (some f) = some (c * ∑ j ∈ Finset.range d, (g j - l)) := by
  let w := fun n : ℕ => ∑ j ∈ Finset.range d, (g (n+j) - l)
  have diff (n : ℕ) : w n - w (n+1) = g n - g (n+d) := by
    simp only [w, ← Finset.sum_sub_distrib]
    calc
      _ = ∑ j ∈ Finset.range d, (g (n+j) - g (n+(j+1))) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [show n+1+j = n+(j+1) by omega]
        ring
      _ = _ := by simpa using Finset.sum_range_sub' (fun j => g (n+j)) d
  have step (n : ℕ) : w (n+1) ≤ w n := by
    rw [← sub_nonneg, diff]
    exact sub_nonneg.mpr (antitone_nat_of_succ_le decr (Nat.le_add_right n d))
  have lim : Tendsto w atTop (𝓝 0) := by
    have h (j : ℕ) : Tendsto (fun n => g (n+j) - l) atTop (𝓝 (l-l)) :=
      (limit.comp (tendsto_add_atTop_nat j)).sub tendsto_const_nhds
    simpa [w] using tendsto_finset_sum (Finset.range d) (fun j _ => h j)
  simpa [w] using decreasing_tail f w 0 c step lim (fun n => (row n).trans (by rw [diff]))

theorem reciprocal_shift (f : ℕ → Option ℝ) (a c : ℝ) (d : ℕ) (ha : 0 < a) (hd : 0 < d)
    (row : ∀ n, f n = some (c * ((n : ℝ) + a)⁻¹ * ((n : ℝ) + a + d)⁻¹)) :
    value norm (some f) = some ((c / d) * ∑ j ∈ Finset.range d, ((j : ℝ) + a)⁻¹) := by
  let g := fun n : ℕ => ((n : ℝ) + a)⁻¹
  have pos (n : ℕ) : 0 < (n : ℝ) + a := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) ha
  have diff (n : ℕ) : f n = some ((c / d) * (g n - g (n+d))) := by
    rw [row]
    congr 1
    simp only [g, Nat.cast_add]
    rw [add_right_comm (n : ℝ) (d : ℝ) a]
    have p : 0 < (n : ℝ) + a + d := add_pos_of_pos_of_nonneg (pos n) (Nat.cast_nonneg _)
    field_simp [(pos n).ne', p.ne', Nat.cast_ne_zero.mpr hd.ne']
  simpa [g] using decreasing_shift_tail f g 0 (c/d) d (reciprocal_tail_step a ha) (reciprocal_tail_limit a) diff

def rationalBoundaryRow (a w : ℚ) (n : ℕ) : Option ℚ :=
  let i := Functions.castZQ.apply (Functions.castNZ.apply (some n))
  Functions.mulQ.apply (some w) (Functions.invQ.apply (Functions.addQ.apply i (some a)))

private theorem rationalBoundaryRow_some (a w : ℚ) (n : ℕ) (ha : 0 < a) :
    rationalBoundaryRow a w n = some (w * ((n : ℚ)+a)⁻¹) := by
  have p : 0 < (n : ℚ) + a := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) ha
  simp [rationalBoundaryRow, Functions.castZQ, Functions.castNZ, Functions.invQ,
    Functions.addQ, Functions.mulQ, Function1.apply, Function2.apply, p.ne']

theorem match_rational_shift (f : ℕ → Option ℝ) (a b c w : ℚ) (d : ℕ)
    (pos : 0 < a) (gap : b = a + d) (hd : 0 < d) (hw : w = c / d)
    (check : ∀ n, realMatch (f n) (Functions.castQR.apply (rationalPairRow a b c n)) = some true) :
    value norm (some f) = rangeValue (some (fun n => Functions.castQR.apply (rationalBoundaryRow a w n))) (some d) := by
  subst b w
  have pr : 0 < (a : ℝ) := by exact_mod_cast pos
  have pb : 0 < a + (d : ℚ) := add_pos_of_pos_of_nonneg pos (Nat.cast_nonneg _)
  have row (n : ℕ) := eq_of_realMatch (check n)
  rw [reciprocal_shift f a c d pr hd (fun n => (row n).trans (by
    simp [rationalPairRow_some _ _ _ _ pos pb, Functions.castQR, Function1.apply, ← _root_.add_assoc]))]
  simp [rangeValue, finite, rationalBoundaryRow_some _ _ _ pos, Functions.castQR,
    Function1.apply, Finset.mul_sum]

theorem match_rational_shift_Q (f : ℕ → Option ℚ) (a b c w : ℚ) (d : ℕ)
    (pos : 0 < a) (gap : b = a + d) (hd : 0 < d) (hw : w = c / d)
    (check : ∀ n, realMatch (Functions.castQR.apply (f n))
      (Functions.castQR.apply (rationalPairRow a b c n)) = some true) :
    value norm (some f) = rangeValue (some (rationalBoundaryRow a w)) (some d) := by
  let v := ∑ j ∈ Finset.range d, w * ((j : ℚ) + a)⁻¹
  have real := match_rational_shift _ a b c w d pos gap hd hw check
  have cast : value norm (some (fun n => Functions.castQR.apply (f n))) = some (v : ℝ) := by
    simpa [v, rangeValue, finite, rationalBoundaryRow_some _ _ _ pos, Functions.castQR, Function1.apply] using real
  simpa [v, rangeValue, finite, rationalBoundaryRow_some _ _ _ pos] using value_rat_of_cast f v cast

end QSym.Summation
