import QSym.Statistics
import QSym.AxiomCheck

/-! Two atoms selected by the same event and given the same positive
weight have a single coefficient. Outside the event that coefficient is
zero. Combining scales here only concerns observations by total tests. -/

namespace QSym.Distribution.CommonAtoms

theorem eqLE {a b : Option ℝ} {x y : ℝ} (ha : a = some x) (hb : b = some y) :
    Value.le a b = some (decide (x ≤ y)) := by
  subst a b
  rfl

theorem eqLT {a b : Option ℝ} {x y : ℝ} (ha : a = some x) (hb : b = some y) :
    Value.lt a b = some (decide (x < y)) := by
  subst a b
  rfl

theorem dirac {a : Option ℝ} {x : ℝ} (ha : a = some x) :
    diracValue a = some (δᵐ x) :=
  congrArg diracValue ha

private theorem masked (support : Prop) [Decidable support]
    {s : Option Bool} {weight : Option ℝ} {r : ℝ}
    (hs : s = some (decide support)) (hw : weight = some r) (hr : 0 < r) :
    ∃ w : ℝ, (if support then 0 < w else w = 0) ∧ Value.mask s weight = some w := by
  refine ⟨if support then r else 0, ?_⟩
  by_cases h : support <;> simp [h, hs, hw, hr, Value.mask]

theorem pairBare (support : Prop) [Decidable support] {x y : ℝ}
    {s : Option Bool} {weight : Option ℝ} {a b : Option (D ℝ)} {r : ℝ}
    (hs : s = some (decide support)) (hw : weight = some r) (hr : 0 < r)
    (ha : a = some (δᵐ x)) (hb : b = some (δᵐ y)) :
    ∃ w : ℝ, (if support then 0 < w else w = 0) ∧
      TotalEq (scaleValue (Value.mask s weight) a) (some (w •ᵐ δᵐ x)) ∧
      TotalEq (scaleValue (Value.mask s weight) b) (some (w •ᵐ δᵐ y)) := by
  obtain ⟨w, h, hmask⟩ := masked support hs hw hr
  rw [hmask, ha, hb]
  exact ⟨w, h, fun _ => rfl, fun _ => rfl⟩

theorem pair (support : Prop) [Decidable support] {x y : ℝ}
    {s : Option Bool} {weight k : Option ℝ} {a b : Option (D ℝ)} {r q : ℝ}
    (hs : s = some (decide support)) (hw : weight = some r) (hr : 0 < r)
    (hk : k = some q) (hq : 0 < q)
    (ha : a = some (δᵐ x)) (hb : b = some (δᵐ y)) :
    ∃ w : ℝ, (if support then 0 < w else w = 0) ∧
      TotalEq (scaleValue (Value.mask s weight) (scaleValue k a)) (some (w •ᵐ δᵐ x)) ∧
      TotalEq (scaleValue (Value.mask s weight) (scaleValue k b)) (some (w •ᵐ δᵐ y)) := by
  obtain ⟨w, h, hmask⟩ := masked support hs hw hr
  rw [hmask, hk, ha, hb]
  refine ⟨w*q, ?_, fun f => congrArg some (mul_assoc w q (f x)).symm,
    fun f => congrArg some (mul_assoc w q (f y)).symm⟩
  split at h
  · rw [if_pos ‹support›]
    exact mul_pos h hq
  · rw [if_neg ‹¬support›, h, zero_mul]

#qsym_check_axioms eqLE
#qsym_check_axioms eqLT
#qsym_check_axioms dirac
#qsym_check_axioms pairBare
#qsym_check_axioms pair

end QSym.Distribution.CommonAtoms
