import QSym.Parametric

/-! Checked uniform draws with a strict width test. Endpoint comparisons
and the density are certified separately. The density, including its
guards and its reciprocal, is used only on a positive-width interval. -/
noncomputable section
namespace QSym.Distribution.Parametric

section
variable {a b c k w : Option ℝ} {l u x y z : ℝ} {p q : Option Bool}

/-- Positivity of the difference also covers translated endpoints. -/
theorem strictLT (l u : ℝ) (ha : a = some x) (hb : b = some y) (hd : y-x = u-l) :
    Value.lt a b = Value.lt (some l) (some u) := by
  have iff : x < y ↔ l < u := by rw [← sub_pos, hd, sub_pos]
  simp [ha, hb, Value.lt, iff]

theorem reverseLE (l u : ℝ) (ha : a = some x) (hb : b = some y) (hd : x-y = u-l) :
    Value.le a b = Value.le (some u) (some l) := by
  have iff : x ≤ y ↔ u ≤ l := by rw [← sub_nonpos, hd, sub_nonpos]
  simp [ha, hb, Value.le, iff]

theorem strictHolds (h : l < u) (ha : a = some l) (hb : b = some u) :
    Value.lt a b = some true := by simp [ha, hb, Value.lt, h]

theorem widthNZ (h : l < u) (ha : a = some (u-l)) : Value.nonzero a = some true := by
  simp [ha, Value.nonzero, (sub_pos.mpr h).ne']

theorem widthNZRev (h : l < u) (ha : a = some (l-u)) : Value.nonzero a = some true := by
  simp [ha, Value.nonzero, sub_ne_zero.mpr h.ne]

theorem strictNot (h : p = some true) : Value.not p = some false :=
  congrArg Value.not h

theorem orLT (ha : a = some x) (hb : b = some y) (hq : q = some true) :
    Value.or (Value.lt a b) q = some true := by
  by_cases h : x < y <;> simp [ha, hb, hq, Value.lt, Value.or, h]

theorem orNZ (ha : a = some x) (hq : q = some true) :
    Value.or (Value.nonzero a) q = some true := by
  by_cases h : x = 0 <;> simp [ha, hq, Value.nonzero, Value.or, h]

theorem strictGuard (hp : p = some true) (hw : w = some z) :
    Binding.guardValue p w = some z := by
  rw [hp, hw]; rfl

theorem strictInv (h : l < u) (ha : a = some (u-l)) :
    Value.inv a = some (u-l)⁻¹ := by
  simp [ha, Value.inv, (sub_pos.mpr h).ne']

theorem strictNegInv (h : l < u) (hc : c = some (-1 : ℝ)) (ha : a = some (l-u)) :
    Value.mul c (Value.inv a) = some (u-l)⁻¹ := by
  simp [hc, ha, Value.mul, Value.inv, sub_ne_zero.mpr h.ne, ← inv_neg, neg_sub]

theorem strictPdf (x : ℝ) (hl : a = some l) (hu : b = some u) (hk : k = some (u-l)⁻¹) :
    Value.mask (Value.and (Value.le a (some x)) (Value.le (some x) b)) k =
      some (Uniform.pdf l u x) := by
  by_cases hx : l ≤ x <;> by_cases hy : x ≤ u <;>
    simp [hl, hu, hk, Value.mask, Value.le, Value.and, Uniform.pdf, Set.indicator, hx, hy]

end

theorem strictUniform (l u : ℝ) {p : Option Bool} {e : Option Bool}
    {d : Option (D ℝ)} {w : ℝ → Option ℝ}
    (hp : p = Value.lt (some l) (some u))
    (he : l < u → e = some false)
    (hw : l < u → ∀ x, w x = some (Uniform.pdf l u x)) :
    Observed (if l < u then 0 else 1) (if l < u then (l+u)/2 else 0)
      (if l < u then uniformCDF l u else fun _ => 0)
      (Binding.conditionalValue p
        (bindValue (Binding.conditionalValue e d (weightValue (some w) lebesgueValue))
          (some fun x => some (.dirac (.dirac x))))
        (some (.dirac .zero)))
      (if l < u then Convolution.law (Uniform.pdf l u) else zeroValue) := by
  by_cases h : l < u
  · have ht : p = some true := by simp [hp, Value.lt, h]
    rw [if_pos h, if_pos h, if_pos h, if_pos h, ht, he h]
    exact uniform l u h rfl (draw (hw h))
  · have hf : p = some false := by simp [hp, Value.lt, h]
    rw [if_neg h, if_neg h, if_neg h, if_neg h, hf]
    exact reject rfl

theorem reverseUniform (l u : ℝ) {p : Option Bool} {e : Option Bool}
    {d : Option (D ℝ)} {w : ℝ → Option ℝ}
    (hp : p = Value.le (some u) (some l))
    (he : l < u → e = some false)
    (hw : l < u → ∀ x, w x = some (Uniform.pdf l u x)) :
    Observed (if l < u then 0 else 1) (if l < u then (l+u)/2 else 0)
      (if l < u then uniformCDF l u else fun _ => 0)
      (Binding.conditionalValue p (some (.dirac .zero))
        (bindValue (Binding.conditionalValue e d (weightValue (some w) lebesgueValue))
          (some fun x => some (.dirac (.dirac x)))))
      (if l < u then Convolution.law (Uniform.pdf l u) else zeroValue) := by
  have flip (a b : Option (D (D ℝ))) :
      Binding.conditionalValue p b a =
      Binding.conditionalValue (Value.lt (some l) (some u)) a b := by
    by_cases h : l < u
    · simp [hp, Value.le, Value.lt, not_le.mpr h, h, Binding.conditionalValue]
    · simp [hp, Value.le, Value.lt, le_of_not_gt h, h, Binding.conditionalValue]
  rw [flip]
  exact strictUniform l u rfl he hw

#qsym_check_axioms strictLT
#qsym_check_axioms reverseLE
#qsym_check_axioms strictHolds
#qsym_check_axioms reverseUniform
#qsym_check_axioms widthNZ
#qsym_check_axioms widthNZRev
#qsym_check_axioms strictNot
#qsym_check_axioms orLT
#qsym_check_axioms orNZ
#qsym_check_axioms strictGuard
#qsym_check_axioms strictInv
#qsym_check_axioms strictNegInv
#qsym_check_axioms strictPdf
#qsym_check_axioms strictUniform
end QSym.Distribution.Parametric
