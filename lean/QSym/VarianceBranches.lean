import QSym.ConditionalVariance

/-! A checked Gaussian can simplify its two branches independently.
The point value is only read at zero variance. A guard on the
continuous density need only hold at positive variance. -/
noncomputable section
namespace QSym.Distribution.ConditionalVariance
open Gaussian

theorem positiveGuard (s : ℝ) (hs : 0 < s) {p q : Option ℝ} {a b v : ℝ}
    (hp : p = some a) (hq : q = some b) (he : s*(b-a) = v) (hv : 0 < v)
    {r : Option ℝ} {c : ℝ} (hr : r = some c) :
    Binding.guardValue (Value.lt p q) r = some c := by
  subst p q v r
  have h := sub_pos.mp ((mul_pos_iff_of_pos_left hs).mp hv)
  simp [Binding.guardValue, Value.lt, h]

theorem scaledPrecision (c : ℝ) (hc : c ≠ 0) {p : Option ℝ} {v : ℝ}
    (hv : 0 < v) (h : p = some (c * (2*v))) :
    Value.inv p = some (c⁻¹ * (2*v)⁻¹) := by
  rw [Known.inv h (mul_ne_zero hc (by positivity)),mul_inv]

theorem chooseAtZero (m w d : ℝ) {u : Option ℝ} {p q : Option Bool} {k : ℝ → Option ℝ}
    (hu : u = some (m + d*w)) (hp : p = some (decide (0 ≤ w))) (hq : q = some (decide (w = 0)))
    (hk : 0 < w → ∀ z, k z = some (pdf m w z)) :
    Binding.conditionalValue p
      (bindValue (Binding.conditionalValue q (diracValue u) (weightValue (some k) lebesgueValue))
        (some fun y => some (.dirac (.dirac y)))) (some (.dirac .zero)) = draw m w := by
  by_cases h : w = 0
  · rw [h, mul_zero, add_zero] at hu
    rw [hu]
    exact choose m w p q k hp hq hk
  have hq' : q = some false := by simpa [h] using hq
  simpa only [hq', Binding.conditionalValue] using choose m w p q k hp hq hk

end QSym.Distribution.ConditionalVariance
