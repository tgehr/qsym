import QSym.RefinementBase

/-!
A strict comparison joined with the equation of its two sides is the weak
comparison: `l<r ∨ l=r` is `l≤r`. The equation stands as a difference `d`
of the two sides that is zero, in either order, and on either side of the
comparison; behind the two there may be more of the disjunction. Where the
equation comes first the two sides have to be defined: the equation could
hold of a difference that is written without them.

The statements are those of the rules `real_interval_join` and its
variants, as the rule compiler writes them.
-/

namespace QSym.Value

private theorem join_decide {l r d : ℝ} (h : d = l - r ∨ d = r - l) :
    (decide (l < r) || !decide (d ≠ 0)) = decide (l ≤ r) := by
  have hd : d = 0 ↔ l = r := by
    rcases h with h | h <;> rw [h, sub_eq_zero]
    exact eq_comm
  by_cases h1 : l < r
  · simp [h1, h1.le]
  · by_cases h2 : l = r
    · simp [h2, hd.mpr h2]
    · have h3 : ¬ l ≤ r := fun h3 => h1 (lt_of_le_of_ne h3 h2)
      have h4 : d ≠ 0 := fun h4 => h2 (hd.mp h4)
      simp [h1, h3, h4]

private theorem lt_some (l r : ℝ) : lt (some l) (some r) = some (decide (l < r)) := rfl
private theorem le_some (l r : ℝ) : le (some l) (some r) = some (decide (l ≤ r)) := rfl
private theorem zero_some (d : ℝ) : not (nonzero (some d)) = some (!decide (d ≠ 0)) := by
  simp [not, nonzero]
private theorem or_or_some (a b : Bool) (p : Option Bool) :
    or (some a) (or (some b) p) = or (some (a || b)) p := by
  cases a <;> cases b <;> rfl

/-- What the premise of the rules says of three numbers. -/
private theorem difference {l r d : ℝ}
    (h : Refines (not (nonzero (add (some d) (mul (some (((-1) : Int) : ℝ))
      (add (some l) (mul (some (((-1) : Int) : ℝ)) (some r))))))) (some true)) :
    d = l - r := by
  have := h (!decide (d + (((-1) : Int) : ℝ) * (l + (((-1) : Int) : ℝ) * r) ≠ 0))
    (by simp [not, nonzero, add, mul])
  simp at this
  linarith

/-- The comparison first. -/
private theorem join_some (l r : ℝ) (v_d : Option ℝ) (v_p : Option Bool)
    (h : ∀ d, v_d = some d → d = l - r ∨ d = r - l) :
    Refines (or (lt (some l) (some r)) (not (nonzero v_d))) (le (some l) (some r)) ∧
      Refines (or (lt (some l) (some r)) (or (not (nonzero v_d)) v_p))
        (or (le (some l) (some r)) v_p) := by
  cases v_d with
  | none =>
    rw [lt_some, le_some]
    by_cases h1 : l < r
    · constructor <;> intro v hv <;> simp_all [or, h1.le]
    · constructor <;> intro v hv <;> simp [or, not, nonzero, h1] at hv
  | some d =>
    rw [lt_some, le_some, zero_some, or_or_some, or_some, join_decide (h d rfl)]
    exact ⟨refines_refl _, refines_refl _⟩

/-- The equation first. -/
private theorem point_join_some (l r : ℝ) (v_d : Option ℝ) (v_p : Option Bool)
    (h : ∀ d, v_d = some d → d = l - r ∨ d = r - l) :
    Refines (or (not (nonzero v_d)) (lt (some l) (some r))) (le (some l) (some r)) ∧
      Refines (or (not (nonzero v_d)) (or (lt (some l) (some r)) v_p))
        (or (le (some l) (some r)) v_p) := by
  cases v_d with
  | none => constructor <;> intro v hv <;> simp [or, not, nonzero] at hv
  | some d =>
    rw [lt_some, le_some, zero_some, or_or_some, or_some, Bool.or_comm, join_decide (h d rfl)]
    exact ⟨refines_refl _, refines_refl _⟩

theorem refines_interval_join (v_l : Option (Ty.denote .real)) (v_r : Option (Ty.denote .real)) (v_d : Option (Ty.denote .real))
    (hp0 : Value.Refines (Value.not (Value.nonzero (Value.add v_d (Value.mul (some (((-1) : Int) : ℝ)) (Value.add v_l (Value.mul (some (((-1) : Int) : ℝ)) v_r)))))) (some true)) :
    Value.Refines (Value.or (Value.lt v_l v_r) (Value.not (Value.nonzero v_d))) (Value.le v_l v_r) := by
  cases v_l with
  | none => intro v hv; cases hv
  | some l => cases v_r with
    | none => intro v hv; cases hv
    | some r => exact (join_some l r v_d none fun d hd => by subst hd; exact Or.inl (difference hp0)).1

theorem refines_interval_join_opposite (v_l : Option (Ty.denote .real)) (v_r : Option (Ty.denote .real)) (v_d : Option (Ty.denote .real))
    (hp0 : Value.Refines (Value.not (Value.nonzero (Value.add v_d (Value.mul (some (((-1) : Int) : ℝ)) (Value.add v_r (Value.mul (some (((-1) : Int) : ℝ)) v_l)))))) (some true)) :
    Value.Refines (Value.or (Value.lt v_l v_r) (Value.not (Value.nonzero v_d))) (Value.le v_l v_r) := by
  cases v_l with
  | none => intro v hv; cases hv
  | some l => cases v_r with
    | none => intro v hv; cases hv
    | some r => exact (join_some l r v_d none fun d hd => by subst hd; exact Or.inr (difference hp0)).1

theorem refines_interval_join_more (v_l : Option (Ty.denote .real)) (v_r : Option (Ty.denote .real)) (v_d : Option (Ty.denote .real)) (v_p : Option (Ty.denote .bool))
    (hp0 : Value.Refines (Value.not (Value.nonzero (Value.add v_d (Value.mul (some (((-1) : Int) : ℝ)) (Value.add v_l (Value.mul (some (((-1) : Int) : ℝ)) v_r)))))) (some true)) :
    Value.Refines (Value.or (Value.lt v_l v_r) (Value.or (Value.not (Value.nonzero v_d)) v_p)) (Value.or (Value.le v_l v_r) v_p) := by
  cases v_l with
  | none => intro v hv; cases hv
  | some l => cases v_r with
    | none => intro v hv; cases hv
    | some r => exact (join_some l r v_d v_p fun d hd => by subst hd; exact Or.inl (difference hp0)).2

theorem refines_interval_join_opposite_more (v_l : Option (Ty.denote .real)) (v_r : Option (Ty.denote .real)) (v_d : Option (Ty.denote .real)) (v_p : Option (Ty.denote .bool))
    (hp0 : Value.Refines (Value.not (Value.nonzero (Value.add v_d (Value.mul (some (((-1) : Int) : ℝ)) (Value.add v_r (Value.mul (some (((-1) : Int) : ℝ)) v_l)))))) (some true)) :
    Value.Refines (Value.or (Value.lt v_l v_r) (Value.or (Value.not (Value.nonzero v_d)) v_p)) (Value.or (Value.le v_l v_r) v_p) := by
  cases v_l with
  | none => intro v hv; cases hv
  | some l => cases v_r with
    | none => intro v hv; cases hv
    | some r => exact (join_some l r v_d v_p fun d hd => by subst hd; exact Or.inr (difference hp0)).2

theorem refines_interval_point_join (v_l : Option (Ty.denote .real)) (v_r : Option (Ty.denote .real)) (v_d : Option (Ty.denote .real))
    (hp0 : Value.Refines (Value.not (Value.nonzero (Value.add v_d (Value.mul (some (((-1) : Int) : ℝ)) (Value.add v_l (Value.mul (some (((-1) : Int) : ℝ)) v_r)))))) (some true))
    (hp1 : Value.Defined v_l)
    (hp2 : Value.Defined v_r) :
    Value.Refines (Value.or (Value.not (Value.nonzero v_d)) (Value.lt v_l v_r)) (Value.le v_l v_r) := by
  obtain ⟨l, rfl⟩ := hp1
  obtain ⟨r, rfl⟩ := hp2
  exact (point_join_some l r v_d none fun d hd => by subst hd; exact Or.inl (difference hp0)).1

theorem refines_interval_point_join_opposite (v_l : Option (Ty.denote .real)) (v_r : Option (Ty.denote .real)) (v_d : Option (Ty.denote .real))
    (hp0 : Value.Refines (Value.not (Value.nonzero (Value.add v_d (Value.mul (some (((-1) : Int) : ℝ)) (Value.add v_r (Value.mul (some (((-1) : Int) : ℝ)) v_l)))))) (some true))
    (hp1 : Value.Defined v_l)
    (hp2 : Value.Defined v_r) :
    Value.Refines (Value.or (Value.not (Value.nonzero v_d)) (Value.lt v_l v_r)) (Value.le v_l v_r) := by
  obtain ⟨l, rfl⟩ := hp1
  obtain ⟨r, rfl⟩ := hp2
  exact (point_join_some l r v_d none fun d hd => by subst hd; exact Or.inr (difference hp0)).1

theorem refines_interval_point_join_more (v_l : Option (Ty.denote .real)) (v_r : Option (Ty.denote .real)) (v_d : Option (Ty.denote .real)) (v_p : Option (Ty.denote .bool))
    (hp0 : Value.Refines (Value.not (Value.nonzero (Value.add v_d (Value.mul (some (((-1) : Int) : ℝ)) (Value.add v_l (Value.mul (some (((-1) : Int) : ℝ)) v_r)))))) (some true))
    (hp1 : Value.Defined v_l)
    (hp2 : Value.Defined v_r) :
    Value.Refines (Value.or (Value.not (Value.nonzero v_d)) (Value.or (Value.lt v_l v_r) v_p)) (Value.or (Value.le v_l v_r) v_p) := by
  obtain ⟨l, rfl⟩ := hp1
  obtain ⟨r, rfl⟩ := hp2
  exact (point_join_some l r v_d v_p fun d hd => by subst hd; exact Or.inl (difference hp0)).2

theorem refines_interval_point_join_opposite_more (v_l : Option (Ty.denote .real)) (v_r : Option (Ty.denote .real)) (v_d : Option (Ty.denote .real)) (v_p : Option (Ty.denote .bool))
    (hp0 : Value.Refines (Value.not (Value.nonzero (Value.add v_d (Value.mul (some (((-1) : Int) : ℝ)) (Value.add v_r (Value.mul (some (((-1) : Int) : ℝ)) v_l)))))) (some true))
    (hp1 : Value.Defined v_l)
    (hp2 : Value.Defined v_r) :
    Value.Refines (Value.or (Value.not (Value.nonzero v_d)) (Value.or (Value.lt v_l v_r) v_p)) (Value.or (Value.le v_l v_r) v_p) := by
  obtain ⟨l, rfl⟩ := hp1
  obtain ⟨r, rfl⟩ := hp2
  exact (point_join_some l r v_d v_p fun d hd => by subst hd; exact Or.inr (difference hp0)).2

end QSym.Value
