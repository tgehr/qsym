import QSym.ConditionalUniform

/-! A positive rescaling may disappear from a comparison with zero,
and a nonzero rescaling from a zero test. Neither operation changes
the upper endpoint that determines the actual conditional law. -/
noncomputable section
namespace QSym.Distribution.Uniform.Mellin.Conditional

theorem sourceOf (x a b c : ℝ) {l h z p : Option ℝ} {w : ℝ → Option ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : c ≠ 0)
    (hl : l = some 0) (hh : h = some (b*x)) (hz : z = some (c*x)) (hp : p = some 0)
    (hw : a*x ≠ 0 → ∀ t, w t = some (Uniform.pdf 0 (a*x) t)) :
    Binding.conditionalValue (Value.le l h)
      (bindValue (Binding.conditionalValue (Value.not (Value.nonzero z)) (diracValue p)
          (weightValue (some w) lebesgueValue))
        (some fun y => some (.dirac (.dirac y))))
      (some (.dirac .zero)) = source (a*x) := by
  subst l h z p
  have hx : (0 ≤ b*x) ↔ (0 ≤ a*x) :=
    (mul_nonneg_iff_of_pos_left hb).trans (mul_nonneg_iff_of_pos_left ha).symm
  have h0 : (c*x = 0) ↔ (a*x = 0) := by simp [mul_eq_zero, hc, ha.ne']
  by_cases hy : 0 ≤ a*x
  · by_cases he : a*x = 0
    · simp [source, Binding.conditionalValue, Value.le, Value.nonzero, Value.not, diracValue,
        hx.mp, hx.mpr hy, h0.mpr he, he]
    · rw [Convolution.weight_law (hw he)]
      simp [source, Binding.conditionalValue, Value.le, Value.nonzero, Value.not,
        hx.mpr hy, mt h0.mp he, hy, he]
  · simp [source, Binding.conditionalValue, Value.le, mt hx.mp hy, hy]

theorem weight (t s : ℝ) {l h d : Option ℝ}
    (hl : l = some 0) (hh : h = some s) (hd : d = some s) (hs : s ≠ 0) :
    Value.mask (Value.and (Value.le l (some t)) (Value.le (some t) h)) (Value.inv d) =
      some (Uniform.pdf 0 s t) := by
  subst l h d
  by_cases ht : 0 ≤ t <;> by_cases hu : t ≤ s <;>
    simp [Value.mask, Value.le, Value.and, Value.inv, Uniform.pdf, Set.indicator, ht, hu, hs]

theorem weightRev (t s : ℝ) {l h d : Option ℝ}
    (hl : l = some 0) (hh : h = some s) (hd : d = some s) (hs : s ≠ 0) :
    Value.mask (Value.and (Value.le (some t) h) (Value.le l (some t))) (Value.inv d) =
      some (Uniform.pdf 0 s t) := by
  rw [← weight t s hl hh hd hs, hl, hh]
  by_cases ht : 0 ≤ t <;> by_cases hu : t ≤ s <;> simp [Value.le, Value.and, ht, hu]

theorem result (c x : ℝ) {y : Option ℝ} (h : y = some (c*x)) :
    run 0 c x (diracValue (diracValue y)) := by
  subst y
  exact done c x _ rfl

#qsym_check_axioms sourceOf
#qsym_check_axioms weight
#qsym_check_axioms weightRev
#qsym_check_axioms result
end QSym.Distribution.Uniform.Mellin.Conditional
