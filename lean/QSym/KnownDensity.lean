import QSym.CylinderLaw
import QSym.DistributionWeightedAffine

/-! The density at a point of a law with one draw. What follows the draw returns
the drawn number, perhaps by way of other laws, and the last result is a line in it. -/
namespace QSym.Known
open Distribution
variable {β γ : Type}

/-- For every number there are a weight and a result. -/
structure Rows (S : Option (D β)) (W : ℝ → Option ℝ) (g : ℝ → β) : Prop where
  total : ∀ r, ∃ y, W r = some y
  shape : S = some (.density W fun r => some (g r)) ∨ S = some (.integral fun r => (scaleValue (W r) (some (.dirac (g r)))).getD .invalid)

theorem rows_draw {W : ℝ → Option ℝ} (hW : ∀ r, ∃ y, W r = some y) : Rows (weightValue (some W) lebesgueValue) W id := by
  refine ⟨hW, .inl ?_⟩
  choose w hw using hW
  show some (Presentation.density (fun r => Value.mul (some 1) (W r)) some) = _
  exact congrArg (fun f => some (Presentation.density f some)) (funext fun r => by rw [hw]; simp [Value.mul])
theorem rows_bind {S : Option (D β)} {W : ℝ → Option ℝ} {g : ℝ → β} {k : β → Option (D γ)} {h : ℝ → γ} (H : Rows S W g) (hk : ∀ r, k (g r) = some (.dirac (h r))) :
    Rows (bindValue S (some k)) W h := by
  refine ⟨H.total, .inr ?_⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ → ℝ, ∀ r, W r = some (w r) := Classical.axiomOfChoice H.total
  rcases H.shape with rfl | rfl
  · show some (Presentation.integral fun r => (scaleValue (W r) (k (g r))).getD .invalid) = _
    simp only [hk]
  · refine congrArg (fun f => some (Presentation.integral f)) (funext fun r => ?_)
    show ((bind ((scaleValue (W r) (some (.dirac (g r)))).getD .invalid) k).getD .invalid) = _
    rw [hw r]
    show ((scaleValue (some (w r)) (k (g r))).getD .invalid) = _
    rw [hk]
theorem rows_true {p : Option Bool} {S S' : Option (D β)} {W : ℝ → Option ℝ} {g : ℝ → β} (hp : p = some true) (H : Rows S W g) : Rows (Binding.conditionalValue p S S') W g := by subst hp; exact H
theorem rows_false {p : Option Bool} {S S' : Option (D β)} {W : ℝ → Option ℝ} {g : ℝ → β} (hp : p = some false) (H : Rows S' W g) : Rows (Binding.conditionalValue p S S') W g := by subst hp; exact H
theorem rows_present {S : Option (D β)} {W : ℝ → Option ℝ} {g : ℝ → β} (H : Rows S W g) : Binding.definedValue S = some true := by
  rcases H.shape with rfl | rfl <;> rfl

/-- The density where the last result is a line in the draw. The number `s` is one over the size of the slope. -/
theorem density_rows {S : Option (D β)} {W : ℝ → Option ℝ} {g : ℝ → β} {k : β → Option (D ℝ)} {x : Option ℝ} (a b c s : ℝ) (H : Rows S W g)
    (hk : ∀ r, k (g r) = some (.dirac (a * r + b))) (hx : x = some c) (hs : 0 < s) (ha : s * a * (s * a) = 1) :
    densityAtValue (GraphFibre.realBindValue S (some k)) x = Value.mul (W ((c - b) / a)) (some s) := by
  obtain ⟨w, hw⟩ : ∃ w : ℝ → ℝ, ∀ r, W r = some (w r) := Classical.axiomOfChoice H.total
  have a0 : a ≠ 0 := fun h => by simp [h] at ha
  have size : s = |a|⁻¹ := by
    have : |s * a| = 1 := by rcases mul_self_eq_one_iff.1 ha with h | h <;> simp [h]
    rw [abs_mul, abs_of_pos hs] at this
    exact eq_inv_of_mul_eq_one_left this
  have key : GraphFibre.realBindValue S (some k) = some (.density (fun y => some (w ((y - b) / a) * |a|⁻¹)) some) := by
    rw [← GraphFibre.affine_weighted_coordinates w a b a0]
    rcases H.shape with rfl | rfl
    · apply congrArg some
      apply GraphFibre.realIntegralRows_of_atoms
      intro r
      show GraphFibre.atomRow ((scaleValue (W r) (k (g r))).getD .invalid) = _
      rw [hw, hk]
      simp [scaleValue, GraphFibre.atomRow]
    · apply congrArg some
      apply GraphFibre.realIntegralRows_of_atoms
      intro r
      show GraphFibre.atomRow ((bind ((scaleValue (W r) (some (.dirac (g r)))).getD .invalid) k).getD .invalid) = _
      rw [hw r]
      show GraphFibre.atomRow ((scaleValue (some (w r)) (k (g r))).getD .invalid) = _
      rw [hk]
      simp [scaleValue, GraphFibre.atomRow]
  rw [key, hx, hw, size]
  simp [densityAtValue, Value.mul]

/-! Laws without a draw, and choices between laws. -/

theorem point_at {S : Option (D ℝ)} {a b : ℝ} (hS : S = some (.dirac a)) (h : some a = some b) : S = some (.dirac b) := by cases h; exact hS
theorem bind_point {S : Option (D β)} {a : β} {k : β → Option (D γ)} {u : Option (D γ)} (hS : S = some (.dirac a)) (h : k a = u) : bindValue S (some k) = u := by subst hS; exact h
theorem bind_empty {S : Option (D β)} {k : β → Option (D γ)} (hS : S = some .zero) : bindValue S (some k) = some .zero := by subst hS; rfl
theorem density_point {S : Option (D β)} {a : β} {k : β → Option (D ℝ)} {x v : Option ℝ} (hS : S = some (.dirac a)) (h : densityAtValue (k a) x = v) :
    densityAtValue (GraphFibre.realBindValue S (some k)) x = v := by subst hS; exact h
theorem density_empty {S : Option (D β)} {k : β → Option (D ℝ)} {x : Option ℝ} {c : ℝ} (hS : S = some .zero) (hx : x = some c) :
    densityAtValue (GraphFibre.realBindValue S (some k)) x = some 0 := by
  subst hS hx
  show densityAt .zero c = _
  simp [densityAt, realFibre, RealDensityFibre.density]
theorem density_away {S : Option (D ℝ)} {x : Option ℝ} {a c : ℝ} (hS : S = some (.dirac a)) (hx : x = some c) (h : c - a ≠ 0) : densityAtValue S x = some 0 := by
  subst hS hx
  show densityAt (.dirac a) c = _
  rw [densityAt_dirac, if_neg (sub_ne_zero.1 h)]
theorem density_void {S : Option (D ℝ)} {x : Option ℝ} {c : ℝ} (hS : S = some .zero) (hx : x = some c) : densityAtValue S x = some 0 := by
  subst hS hx
  show densityAt .zero c = _
  simp [densityAt, realFibre, RealDensityFibre.density]
theorem density_true {p : Option Bool} {S S' : Option (D ℝ)} {x v : Option ℝ} (hp : p = some true) (h : densityAtValue S x = v) : densityAtValue (Binding.conditionalValue p S S') x = v := by subst hp; exact h
theorem density_false {p : Option Bool} {S S' : Option (D ℝ)} {x v : Option ℝ} (hp : p = some false) (h : densityAtValue S' x = v) : densityAtValue (Binding.conditionalValue p S S') x = v := by subst hp; exact h
/-- A density is a function that is integrated. -/
theorem density_function {W : ℝ → Option ℝ} {x : Option ℝ} {c : ℝ} (hx : x = some c) : densityAtValue (weightValue (some W) lebesgueValue) x = W c := by
  subst hx; exact weighted_lebesgue_density W c
theorem density_scale {r : Option ℝ} {S : Option (D ℝ)} {x : Option ℝ} {v : ℝ} (h : densityAtValue S x = some v) : densityAtValue (scaleValue r S) x = Value.mul r (densityAtValue S x) := by
  cases r with
  | none => rfl
  | some r =>
    cases S with
    | none => cases h
    | some S =>
      cases x with
      | none => cases h
      | some c =>
        rw [h]
        have h : (realFibre S c).density = some v := h
        show (RealDensityFibre.scale r (realFibre S c)).density = some (r * v)
        unfold RealDensityFibre.density at h ⊢
        split_ifs at h with q
        simp [RealDensityFibre.scale, q, h, Value.mul]
end QSym.Known
