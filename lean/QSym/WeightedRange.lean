import QSym.DistributionRange
import QSym.DistributionBindObservation
import QSym.Collected

/-! Normalizing finite weighted ranges. Every row is checked before
the common positive constant is canceled. An optional zero-weight
marker is still tested when projecting the successful outcomes. -/
noncomputable section
namespace QSym.Distribution.WeightedRange
open Finset
variable {α : Type} {a b : Option (D α)} {p : Option α} {c r : ℝ}
    {n : ℕ} {w : ℕ → ℝ} {x : ℕ → α}

def Row (d : Option (D α)) (r : ℝ) (x : α) : Prop :=
  ∀ (f : α → Option ℝ) (v : ℝ), f x = some v →
    (d.bind fun m => integrate m f) = some (r * v)

theorem Row.point {t : Option α} {y : α} (h : t = some y) :
    Row (diracValue t) 1 y := by
  subst t
  exact fun f v hv => (show f y = some (1 * v) by rw [one_mul, hv])

theorem Row.tag {t : Option ℝ} {y : ℝ} (h : t = some y) :
    Row (diracValue (diracValue t)) 1 (.dirac y) :=
  Row.point (congrArg diracValue h)

theorem Row.scale {s : Option ℝ} {y : α} (h : s = some c) (g : Row a r y) :
    Row (scaleValue s a) (c * r) y := by
  intro f v hv
  rw [integrate_scaleValue, g f v hv, h, mul_assoc]
  rfl

theorem Row.change {y : α} (g : Row a r y) (h : r = c) : Row a c y := h ▸ g

def Grid (d : Option (D α)) (pad : Option α) (n : ℕ) (c : ℝ) (w : ℕ → ℝ) (x : ℕ → α) : Prop :=
  ∀ (f : α → Option ℝ) (v : ℕ → ℝ), (∀ y ∈ pad, ∃ u, f y = some u) →
    (∀ k, f (x k) = some (v k)) →
    (d.bind fun m => integrate m f) = some (c * ∑ k ∈ range n, w k * v k)

theorem Grid.ofRows {g : ℕ → Option (D α)} (h : ∀ k, Row (g k) (c * w k) (x k)) :
    Grid (rangeValue (some n) (some g)) p n c w x := by
  intro f v _ hv
  change ((rangeRows g n).bind fun m => integrate m f) = _
  rw [pair_range]
  simp_rw [show (fun k => (g k).bind (fun m => integrate m f)) =
    (fun k => some (c * (w k * v k))) from funext fun k => by rw [h k f _ (hv k), mul_assoc]]
  simp [Summation.finite, mul_sum]

theorem Grid.padLeft {y : α} (z : Row a 0 y) (g : Grid b (some y) n c w x) :
    Grid (addValue a b) (some y) n c w x := by
  intro f v ok hv
  obtain ⟨u, hu⟩ := ok y rfl
  rw [integrate_addValue, z f _ hu, g f v ok hv, zero_mul]
  simp [Value.add]

theorem Grid.padRight {y : α} (g : Grid a (some y) n c w x) (z : Row b 0 y) :
    Grid (addValue a b) (some y) n c w x := by
  intro f v ok hv
  obtain ⟨u, hu⟩ := ok y rfl
  rw [integrate_addValue, z f _ hu, g f v ok hv, zero_mul]
  simp [Value.add]

theorem emptyTag {s : Option ℝ} (h : s = some 0) :
    Row (scaleValue s (diracValue (zeroValue (α := ℝ)))) 0 .zero :=
  (Row.scale h (Row.point rfl)).change (zero_mul _)

def law (n : ℕ) (w : ℕ → ℝ) (x : ℕ → α) : Option (D α) :=
  scaleValue (some (∑ k ∈ range n, w k)⁻¹)
    (rangeRows (fun k => some (.scale (w k) (.dirac (x k)))) n)

private theorem law_test (n : ℕ) (w : ℕ → ℝ) (x : ℕ → α) (t : α → ℝ) :
    ((law n w x).bind fun d => integrate d (fun y => some (t y))) =
      some ((∑ k ∈ range n, w k)⁻¹ * ∑ k ∈ range n, w k * t (x k)) := by
  rw [law, integrate_scaleValue, pair_range]
  simp [Summation.finite, integrate, Value.mul]

structure PositiveGrid (d : Option (D α)) (p : Option α) (n : ℕ) (c : ℝ)
    (w : ℕ → ℝ) (x : ℕ → α) : Prop where
  rows : Grid d p n c w x
  count : 0 < n
  common : 0 < c
  weights : ∀ k, 0 < w k

namespace PositiveGrid
variable (h : PositiveGrid a p n c w x)
include h
theorem positive : 0 < ∑ k ∈ range n, w k :=
  Finset.sum_pos (fun k _ => h.weights k) ⟨0, mem_range.2 h.count⟩

theorem total : massValue a = some (c * ∑ k ∈ range n, w k) := by
  simpa using h.rows (fun _ => some 1) (fun _ => 1) (fun _ _ => ⟨1, rfl⟩) (fun _ => rfl)

theorem normalized : Normalized a (law n w x) := by
  refine ⟨_, mul_pos h.common h.positive, h.total, ?_⟩
  intro f
  rw [integrate_scaleValue, h.rows _ (fun k => f (x k)) (fun y _ => ⟨f y, rfl⟩) (fun _ => rfl),
      law_test]
  change some ((_ * _)⁻¹ * (_ * _)) = _
  rw [mul_inv, mul_assoc, mul_left_comm _ c, ← mul_assoc, inv_mul_cancel₀ h.common.ne', one_mul]
end PositiveGrid

private theorem bind_test {β : Type} (d : Option (D α)) (k : α → Option (D β))
    (f : β → Option ℝ) : ((bindValue d (some k)).bind fun m => integrate m f) =
    (d.bind fun m => integrate m fun x => (k x).bind fun m => integrate m f) := by
  cases d with
  | none => rfl
  | some m => exact integrate_bind m k f

variable {d : Option (D (D ℝ))} {u : ℕ → ℝ}
theorem marked (h : PositiveGrid d (some .zero) n c w (fun i => .dirac (u i))) :
    Normalized d (withFailure (law n w u) 0) := by
  obtain ⟨z, hz, hm, he⟩ := h.normalized
  refine ⟨z, hz, hm, fun t => (he t).trans ?_⟩
  rw [withFailure, integrate_addValue, bind_test]
  change _ = Value.add ((law n w u).bind fun m => integrate m fun y => some (t (.dirac y)))
    (some (0 * t .zero))
  rw [zero_mul, Value.add_zero_right, law_test, law_test]

/-- Pairing the reflected indices suffices for a first moment. The
    symmetry identities here are over the real representatives of the
    two expressions, separate from their evaluation at natural indices. -/
def Average (n : ℕ) (w u : ℕ → ℝ) (m : ℝ) : Prop :=
  ∑ k ∈ range n, w k * u k = (∑ k ∈ range n, w k) * m

theorem reflected {last : ℕ} {W U : ℝ → ℝ} {m : ℝ}
    (h : ∀ t : ℝ, W (last - t) = W t) (g : ∀ t : ℝ, U t + U (last - t) = 2 * m) :
    Average (last+1) (fun k => W k) (fun k => U k) m := by
  let f := fun k : ℕ => W k * U k
  have e : (∑ k ∈ range (last+1), f k) + ∑ k ∈ range (last+1), f k =
      (∑ k ∈ range (last+1), W k) * (2 * m) := by
    conv_lhs => rhs; rw [← sum_range_reflect f]
    rw [← sum_add_distrib, sum_mul]
    apply sum_congr rfl
    intro k hk
    have kl : k ≤ last := Nat.le_of_lt_succ (mem_range.mp hk)
    dsimp only [f]
    rw [Nat.add_sub_cancel, Nat.cast_sub kl, h, ← mul_add, g]
  change (∑ k ∈ range (last+1), f k) = (∑ k ∈ range (last+1), W k) * m
  apply mul_left_cancel₀ (two_ne_zero (α := ℝ))
  rw [two_mul, e, mul_left_comm]

theorem ratio {m : ℝ} (z : PositiveGrid a p n c w x)
    (hm : (∑ k ∈ range n, w k * u k) * (∑ k ∈ range n, w k)⁻¹ = m) :
    Average n w u m := by
  subst m
  rw [Average, mul_left_comm, mul_inv_cancel₀ z.positive.ne', mul_one]

theorem mean {a : Option (D ℝ)} {m : ℝ}
    (h : PositiveGrid a none n c w u) (hm : Average n w u m) :
    ConditionalMean a id m := by
  refine ⟨_, mul_pos h.common h.positive, h.total, ?_⟩
  rw [h.rows (fun y => some (id y)) u (fun _ hx => by cases hx) (fun _ => rfl), hm, mul_assoc]

theorem markedMean {m : ℝ}
    (h : PositiveGrid d (some .zero) n c w (fun i => .dirac (u i))) (hm : Average n w u m) :
    ConditionalMean (bindValue d (some some)) id m := by
  refine ⟨_, mul_pos h.common h.positive, ?_, ?_⟩
  · unfold massValue
    rw [bind_test, h.rows _ (fun _ => 1) (fun y hy => ?_) (fun _ => rfl)]
    · simp
    · cases hy
      exact ⟨0, rfl⟩
  · rw [bind_test, h.rows _ u (fun y hy => ?_) (fun _ => rfl), hm, mul_assoc]
    cases hy
    exact ⟨0, rfl⟩

end QSym.Distribution.WeightedRange
