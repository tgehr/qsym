import QSym.FlooredTests

/-! A choice between two numbers by their order is their minimum or their
maximum, also between naturals and integers, whose tests beside a literal name
the two numbers around it, and the tests of the minimum or the maximum of two
naturals or integers are tests of these. -/
namespace QSym.Value
open OrderArithmetic Functions FlooredExtremes

namespace ChoiceExtremes

theorem choice {p q : Prop} {dp : Decidable p} {dq : Decidable q} (h : q ↔ ¬p) (a b : ℝ) :
    add (mask (some (@decide p dp)) (some a)) (mask (some (@decide q dq)) (some b)) = some (@ite _ p dp a b) := by
  by_cases k : p <;> simp [mask, add, h, k]
theorem choiceN {p q : Prop} {dp : Decidable p} {dq : Decidable q} (h : q ↔ ¬p) (a b : ℕ) :
    addN.apply (mask (some (@decide p dp)) (some a)) (mask (some (@decide q dq)) (some b)) = some (@ite _ p dp a b) := by
  by_cases k : p <;> simp [mask, addN, Function2.apply, h, k]
theorem choiceZ {p q : Prop} {dp : Decidable p} {dq : Decidable q} (h : q ↔ ¬p) (a b : ℤ) :
    addZ.apply (mask (some (@decide p dp)) (some a)) (mask (some (@decide q dq)) (some b)) = some (@ite _ p dp a b) := by
  by_cases k : p <;> simp [mask, addZ, Function2.apply, h, k]

theorem lesser {p : Prop} {dp : Decidable p} {x y : ℝ} (h : p → x ≤ y) (k : ¬p → y ≤ x) : @ite _ p dp x y = min x y := by
  by_cases c : p
  · rw [if_pos c, min_eq_left (h c)]
  · rw [if_neg c, min_eq_right (k c)]
theorem greater {p : Prop} {dp : Decidable p} {x y : ℝ} (h : p → x ≤ y) (k : ¬p → y ≤ x) : @ite _ p dp y x = max x y := by
  by_cases c : p
  · rw [if_pos c, max_eq_right (h c)]
  · rw [if_neg c, max_eq_left (k c)]
theorem lesserN {p : Prop} {dp : Decidable p} {x y : ℕ} (h : p → x ≤ y) (k : ¬p → y ≤ x) : @ite _ p dp x y = ⌊min (x : ℝ) y⌋₊ := by
  rw [← Nat.cast_min, Nat.floor_natCast]
  by_cases c : p
  · rw [if_pos c, min_eq_left (h c)]
  · rw [if_neg c, min_eq_right (k c)]
theorem greaterN {p : Prop} {dp : Decidable p} {x y : ℕ} (h : p → x ≤ y) (k : ¬p → y ≤ x) : @ite _ p dp y x = ⌊max (x : ℝ) y⌋₊ := by
  rw [← Nat.cast_max, Nat.floor_natCast]
  by_cases c : p
  · rw [if_pos c, max_eq_right (h c)]
  · rw [if_neg c, max_eq_left (k c)]
theorem lesserZ {p : Prop} {dp : Decidable p} {x y : ℤ} (h : p → x ≤ y) (k : ¬p → y ≤ x) : @ite _ p dp x y = ⌊min (x : ℝ) y⌋ := by
  rw [← Int.cast_min, Int.floor_intCast]
  by_cases c : p
  · rw [if_pos c, min_eq_left (h c)]
  · rw [if_neg c, min_eq_right (k c)]
theorem greaterZ {p : Prop} {dp : Decidable p} {x y : ℤ} (h : p → x ≤ y) (k : ¬p → y ≤ x) : @ite _ p dp y x = ⌊max (x : ℝ) y⌋ := by
  rw [← Int.cast_max, Int.floor_intCast]
  by_cases c : p
  · rw [if_pos c, max_eq_right (h c)]
  · rw [if_neg c, max_eq_left (k c)]
theorem floorZ_some (r : ℝ) : floorR.apply (some r) = some ⌊r⌋ := by simp [floorR, Function1.apply]

/-- The next natural and the next integer, as the rules write them. -/
theorem next {a b : ℕ} (h : Refines (not (nonzeroZ.apply (addZ.apply (castNZ.apply (some b)) (mulZ.apply (some ((-1) : ℤ)) (castNZ.apply (addN.apply (some a) (some ((1) : ℕ)))))))) (some true)) : b = a+1 := by
  have e : addZ.apply (castNZ.apply (some b)) (mulZ.apply (some ((-1) : ℤ)) (castNZ.apply (addN.apply (some a) (some ((1) : ℕ))))) = some ((b : ℤ) + -1 * ((a+1 : ℕ) : ℤ)) := by
    simp [addZ, mulZ, castNZ, addN, Function1.apply, Function2.apply]
  rw [e, zero_some] at h; have := of_true h; push_cast at this; omega
theorem nextZ {a b : ℤ} (h : Refines (not (nonzeroZ.apply (addZ.apply (some b) (mulZ.apply (some ((-1) : ℤ)) (addZ.apply (some a) (some ((1) : ℤ))))))) (some true)) : b = a+1 := by
  have e : addZ.apply (some b) (mulZ.apply (some ((-1) : ℤ)) (addZ.apply (some a) (some ((1) : ℤ)))) = some (b + -1 * (a+1)) := by
    simp [addZ, mulZ, Function2.apply]
  rw [e, zero_some] at h; have := of_true h; omega
theorem upto {a : ℕ} {c : ℝ} (h : Refines (Value.le (realN (some a)) (some c)) (some true)) : (a : ℝ) ≤ c := by rw [realN_some] at h; exact of_true h
theorem from_ {a : ℕ} {c : ℝ} (h : Refines (Value.le (some c) (realN (some a))) (some true)) : c ≤ (a : ℝ) := by rw [realN_some] at h; exact of_true h
theorem uptoZ {a : ℤ} {c : ℝ} (h : Refines (Value.le (realZ (some a)) (some c)) (some true)) : (a : ℝ) ≤ c := by rw [realZ_some] at h; exact of_true h
theorem fromZ {a : ℤ} {c : ℝ} (h : Refines (Value.le (some c) (realZ (some a))) (some true)) : c ≤ (a : ℝ) := by rw [realZ_some] at h; exact of_true h
theorem within {a c : ℕ} (h : Refines (leN.apply (some a) (some c)) (some true)) : a ≤ c := by rw [leN_some] at h; exact of_true h
theorem withinZ {a c : ℤ} (h : Refines (leZ.apply (some a) (some c)) (some true)) : a ≤ c := by rw [leZ_some] at h; exact of_true h

end ChoiceExtremes
open ChoiceExtremes

theorem refines_real_choice_minimum (x y : Option ℝ) : Refines (add (mask (Value.lt x y) x) (mask (Value.le y x) y)) (minR.apply x y) := by
  rcases x with _ | x
  · exact missing _
  rcases y with _ | y
  · exact missing _
  rw [min_some]; exact refines_of_eq ((choice not_lt.symm x y).trans (congrArg some (lesser le_of_lt not_lt.mp)))
theorem refines_real_choice_maximum (x y : Option ℝ) : Refines (add (mask (Value.lt x y) y) (mask (Value.le y x) x)) (maxR.apply x y) := by
  rcases x with _ | x
  · exact missing _
  rcases y with _ | y
  · exact missing _
  rw [max_some]; exact refines_of_eq ((choice not_lt.symm y x).trans (congrArg some (greater le_of_lt not_lt.mp)))
theorem refines_real_choice_minimum_naturals (m n : Option ℕ) :
    Refines (add (mask (ltN.apply m n) (realN m)) (mask (leN.apply n m) (realN n))) (minR.apply (realN m) (realN n)) := by
  rcases m with _ | m
  · exact missing _
  rcases n with _ | n
  · exact missing _
  rw [ltN_some, leN_some, realN_some, realN_some, min_some]
  exact refines_of_eq ((choice not_lt.symm _ _).trans (congrArg some (lesser (fun h => Nat.cast_le.mpr h.le) (fun h => Nat.cast_le.mpr (not_lt.mp h)))))
theorem refines_real_choice_maximum_naturals (m n : Option ℕ) :
    Refines (add (mask (ltN.apply m n) (realN n)) (mask (leN.apply n m) (realN m))) (maxR.apply (realN m) (realN n)) := by
  rcases m with _ | m
  · exact missing _
  rcases n with _ | n
  · exact missing _
  rw [ltN_some, leN_some, realN_some, realN_some, max_some]
  exact refines_of_eq ((choice not_lt.symm _ _).trans (congrArg some (greater (fun h => Nat.cast_le.mpr h.le) (fun h => Nat.cast_le.mpr (not_lt.mp h)))))
theorem refines_real_choice_minimum_integers (m n : Option ℤ) :
    Refines (add (mask (ltZ.apply m n) (realZ m)) (mask (leZ.apply n m) (realZ n))) (minR.apply (realZ m) (realZ n)) := by
  rcases m with _ | m
  · exact missing _
  rcases n with _ | n
  · exact missing _
  rw [ltZ_some, leZ_some, realZ_some, realZ_some, min_some]
  exact refines_of_eq ((choice not_lt.symm _ _).trans (congrArg some (lesser (fun h => Int.cast_le.mpr h.le) (fun h => Int.cast_le.mpr (not_lt.mp h)))))
theorem refines_real_choice_maximum_integers (m n : Option ℤ) :
    Refines (add (mask (ltZ.apply m n) (realZ n)) (mask (leZ.apply n m) (realZ m))) (maxR.apply (realZ m) (realZ n)) := by
  rcases m with _ | m
  · exact missing _
  rcases n with _ | n
  · exact missing _
  rw [ltZ_some, leZ_some, realZ_some, realZ_some, max_some]
  exact refines_of_eq ((choice not_lt.symm _ _).trans (congrArg some (greater (fun h => Int.cast_le.mpr h.le) (fun h => Int.cast_le.mpr (not_lt.mp h)))))
theorem refines_real_choice_minimum_natural (n a b : Option ℕ) (c : Option ℝ)
    (h : Refines (not (nonzeroZ.apply (addZ.apply (castNZ.apply b) (mulZ.apply (some ((-1) : ℤ)) (castNZ.apply (addN.apply a (some ((1) : ℕ)))))))) (some true)) (h1 : Refines (Value.le (realN a) c) (some true)) (h2 : Refines (Value.le c (realN b)) (some true)) (h3 : Defined c) :
    Refines (add (mask (leN.apply n a) (realN n)) (mask (leN.apply b n) c)) (minR.apply (realN n) c) := by
  rcases n with _ | n
  · exact missing _
  rcases a with _ | a
  · exact missing _
  rcases b with _ | b
  · rw [leN_some, realN_some]; cases c <;> cases (decide (n ≤ a)) <;> exact missing _
  rcases c with _ | c
  · obtain ⟨v, e⟩ := h3; cases e
  have e := next h; subst e
  have h1 := upto h1; have h2 := from_ h2; push_cast at h2
  rw [leN_some, leN_some, realN_some, min_some]
  refine refines_of_eq ((choice (by omega) _ _).trans (congrArg some (lesser (fun k => le_trans (Nat.cast_le.mpr k) h1) (fun k => le_trans h2 ?_))))
  have : a+1 ≤ n := by omega
  exact_mod_cast this
theorem refines_real_choice_maximum_natural (n a b : Option ℕ) (c : Option ℝ)
    (h : Refines (not (nonzeroZ.apply (addZ.apply (castNZ.apply b) (mulZ.apply (some ((-1) : ℤ)) (castNZ.apply (addN.apply a (some ((1) : ℕ)))))))) (some true)) (h1 : Refines (Value.le (realN a) c) (some true)) (h2 : Refines (Value.le c (realN b)) (some true)) (h3 : Defined c) :
    Refines (add (mask (leN.apply n a) c) (mask (leN.apply b n) (realN n))) (maxR.apply (realN n) c) := by
  rcases n with _ | n
  · exact missing _
  rcases a with _ | a
  · exact missing _
  rcases b with _ | b
  · rw [leN_some, realN_some]; cases c <;> cases (decide (n ≤ a)) <;> exact missing _
  rcases c with _ | c
  · obtain ⟨v, e⟩ := h3; cases e
  have e := next h; subst e
  have h1 := upto h1; have h2 := from_ h2; push_cast at h2
  rw [leN_some, leN_some, realN_some, max_some]
  refine refines_of_eq ((choice (by omega) _ _).trans (congrArg some (greater (fun k => le_trans (Nat.cast_le.mpr k) h1) (fun k => le_trans h2 ?_))))
  have : a+1 ≤ n := by omega
  exact_mod_cast this
theorem refines_real_choice_minimum_integer (n a b : Option ℤ) (c : Option ℝ)
    (h : Refines (not (nonzeroZ.apply (addZ.apply b (mulZ.apply (some ((-1) : ℤ)) (addZ.apply a (some ((1) : ℤ))))))) (some true)) (h1 : Refines (Value.le (realZ a) c) (some true)) (h2 : Refines (Value.le c (realZ b)) (some true)) (h3 : Defined c) :
    Refines (add (mask (leZ.apply n a) (realZ n)) (mask (leZ.apply b n) c)) (minR.apply (realZ n) c) := by
  rcases n with _ | n
  · exact missing _
  rcases a with _ | a
  · exact missing _
  rcases b with _ | b
  · rw [leZ_some, realZ_some]; cases c <;> cases (decide (n ≤ a)) <;> exact missing _
  rcases c with _ | c
  · obtain ⟨v, e⟩ := h3; cases e
  have e := nextZ h; subst e
  have h1 := uptoZ h1; have h2 := fromZ h2; push_cast at h2
  rw [leZ_some, leZ_some, realZ_some, min_some]
  refine refines_of_eq ((choice (by omega) _ _).trans (congrArg some (lesser (fun k => le_trans (Int.cast_le.mpr k) h1) (fun k => le_trans h2 ?_))))
  have : a+1 ≤ n := by omega
  exact_mod_cast this
theorem refines_real_choice_maximum_integer (n a b : Option ℤ) (c : Option ℝ)
    (h : Refines (not (nonzeroZ.apply (addZ.apply b (mulZ.apply (some ((-1) : ℤ)) (addZ.apply a (some ((1) : ℤ))))))) (some true)) (h1 : Refines (Value.le (realZ a) c) (some true)) (h2 : Refines (Value.le c (realZ b)) (some true)) (h3 : Defined c) :
    Refines (add (mask (leZ.apply n a) c) (mask (leZ.apply b n) (realZ n))) (maxR.apply (realZ n) c) := by
  rcases n with _ | n
  · exact missing _
  rcases a with _ | a
  · exact missing _
  rcases b with _ | b
  · rw [leZ_some, realZ_some]; cases c <;> cases (decide (n ≤ a)) <;> exact missing _
  rcases c with _ | c
  · obtain ⟨v, e⟩ := h3; cases e
  have e := nextZ h; subst e
  have h1 := uptoZ h1; have h2 := fromZ h2; push_cast at h2
  rw [leZ_some, leZ_some, realZ_some, max_some]
  refine refines_of_eq ((choice (by omega) _ _).trans (congrArg some (greater (fun k => le_trans (Int.cast_le.mpr k) h1) (fun k => le_trans h2 ?_))))
  have : a+1 ≤ n := by omega
  exact_mod_cast this
theorem refines_natural_choice_minimum (m n : Option ℕ) :
    Refines (addN.apply (mask (ltN.apply m n) m) (mask (leN.apply n m) n)) (floorN.apply (minR.apply (realN m) (realN n))) := by
  rcases m with _ | m
  · exact missing _
  rcases n with _ | n
  · exact missing _
  rw [ltN_some, leN_some, realN_some, realN_some, min_some, floor_some]
  exact refines_of_eq ((choiceN not_lt.symm _ _).trans (congrArg some (lesserN le_of_lt not_lt.mp)))
theorem refines_natural_choice_maximum (m n : Option ℕ) :
    Refines (addN.apply (mask (ltN.apply m n) n) (mask (leN.apply n m) m)) (floorN.apply (maxR.apply (realN m) (realN n))) := by
  rcases m with _ | m
  · exact missing _
  rcases n with _ | n
  · exact missing _
  rw [ltN_some, leN_some, realN_some, realN_some, max_some, floor_some]
  exact refines_of_eq ((choiceN not_lt.symm _ _).trans (congrArg some (greaterN le_of_lt not_lt.mp)))
theorem refines_natural_choice_minimum_literal (n a b c : Option ℕ)
    (h : Refines (not (nonzeroZ.apply (addZ.apply (castNZ.apply b) (mulZ.apply (some ((-1) : ℤ)) (castNZ.apply (addN.apply a (some ((1) : ℕ)))))))) (some true)) (h1 : Refines (leN.apply a c) (some true)) (h2 : Refines (leN.apply c b) (some true)) (h3 : Defined c) :
    Refines (addN.apply (mask (leN.apply n a) n) (mask (leN.apply b n) c)) (floorN.apply (minR.apply (realN n) (realN c))) := by
  rcases n with _ | n
  · exact missing _
  rcases a with _ | a
  · exact missing _
  rcases b with _ | b
  · rw [leN_some]; cases c <;> cases (decide (n ≤ a)) <;> exact missing _
  rcases c with _ | c
  · obtain ⟨v, e⟩ := h3; cases e
  have e := next h; subst e
  have h1 := within h1; have h2 := within h2
  rw [leN_some, leN_some, realN_some, realN_some, min_some, floor_some]
  exact refines_of_eq ((choiceN (by omega) _ _).trans (congrArg some (lesserN (fun k => by omega) (fun k => by omega))))
theorem refines_natural_choice_maximum_literal (n a b c : Option ℕ)
    (h : Refines (not (nonzeroZ.apply (addZ.apply (castNZ.apply b) (mulZ.apply (some ((-1) : ℤ)) (castNZ.apply (addN.apply a (some ((1) : ℕ)))))))) (some true)) (h1 : Refines (leN.apply a c) (some true)) (h2 : Refines (leN.apply c b) (some true)) (h3 : Defined c) :
    Refines (addN.apply (mask (leN.apply n a) c) (mask (leN.apply b n) n)) (floorN.apply (maxR.apply (realN n) (realN c))) := by
  rcases n with _ | n
  · exact missing _
  rcases a with _ | a
  · exact missing _
  rcases b with _ | b
  · rw [leN_some]; cases c <;> cases (decide (n ≤ a)) <;> exact missing _
  rcases c with _ | c
  · obtain ⟨v, e⟩ := h3; cases e
  have e := next h; subst e
  have h1 := within h1; have h2 := within h2
  rw [leN_some, leN_some, realN_some, realN_some, max_some, floor_some]
  exact refines_of_eq ((choiceN (by omega) _ _).trans (congrArg some (greaterN (fun k => by omega) (fun k => by omega))))
theorem refines_integer_choice_minimum (m n : Option ℤ) :
    Refines (addZ.apply (mask (ltZ.apply m n) m) (mask (leZ.apply n m) n)) (floorR.apply (minR.apply (realZ m) (realZ n))) := by
  rcases m with _ | m
  · exact missing _
  rcases n with _ | n
  · exact missing _
  rw [ltZ_some, leZ_some, realZ_some, realZ_some, min_some, floorZ_some]
  exact refines_of_eq ((choiceZ not_lt.symm _ _).trans (congrArg some (lesserZ le_of_lt not_lt.mp)))
theorem refines_integer_choice_maximum (m n : Option ℤ) :
    Refines (addZ.apply (mask (ltZ.apply m n) n) (mask (leZ.apply n m) m)) (floorR.apply (maxR.apply (realZ m) (realZ n))) := by
  rcases m with _ | m
  · exact missing _
  rcases n with _ | n
  · exact missing _
  rw [ltZ_some, leZ_some, realZ_some, realZ_some, max_some, floorZ_some]
  exact refines_of_eq ((choiceZ not_lt.symm _ _).trans (congrArg some (greaterZ le_of_lt not_lt.mp)))
theorem refines_integer_choice_minimum_literal (n a b c : Option ℤ)
    (h : Refines (not (nonzeroZ.apply (addZ.apply b (mulZ.apply (some ((-1) : ℤ)) (addZ.apply a (some ((1) : ℤ))))))) (some true)) (h1 : Refines (leZ.apply a c) (some true)) (h2 : Refines (leZ.apply c b) (some true)) (h3 : Defined c) :
    Refines (addZ.apply (mask (leZ.apply n a) n) (mask (leZ.apply b n) c)) (floorR.apply (minR.apply (realZ n) (realZ c))) := by
  rcases n with _ | n
  · exact missing _
  rcases a with _ | a
  · exact missing _
  rcases b with _ | b
  · rw [leZ_some]; cases c <;> cases (decide (n ≤ a)) <;> exact missing _
  rcases c with _ | c
  · obtain ⟨v, e⟩ := h3; cases e
  have e := nextZ h; subst e
  have h1 := withinZ h1; have h2 := withinZ h2
  rw [leZ_some, leZ_some, realZ_some, realZ_some, min_some, floorZ_some]
  exact refines_of_eq ((choiceZ (by omega) _ _).trans (congrArg some (lesserZ (fun k => by omega) (fun k => by omega))))
theorem refines_integer_choice_maximum_literal (n a b c : Option ℤ)
    (h : Refines (not (nonzeroZ.apply (addZ.apply b (mulZ.apply (some ((-1) : ℤ)) (addZ.apply a (some ((1) : ℤ))))))) (some true)) (h1 : Refines (leZ.apply a c) (some true)) (h2 : Refines (leZ.apply c b) (some true)) (h3 : Defined c) :
    Refines (addZ.apply (mask (leZ.apply n a) c) (mask (leZ.apply b n) n)) (floorR.apply (maxR.apply (realZ n) (realZ c))) := by
  rcases n with _ | n
  · exact missing _
  rcases a with _ | a
  · exact missing _
  rcases b with _ | b
  · rw [leZ_some]; cases c <;> cases (decide (n ≤ a)) <;> exact missing _
  rcases c with _ | c
  · obtain ⟨v, e⟩ := h3; cases e
  have e := nextZ h; subst e
  have h1 := withinZ h1; have h2 := withinZ h2
  rw [leZ_some, leZ_some, realZ_some, realZ_some, max_some, floorZ_some]
  exact refines_of_eq ((choiceZ (by omega) _ _).trans (congrArg some (greaterZ (fun k => by omega) (fun k => by omega))))

namespace ChoiceExtremes
theorem turnedN (x y : Option ℕ) : addN.apply x y = addN.apply y x := by
  cases x <;> cases y <;> simp [addN, Function2.apply, Nat.add_comm]
theorem turnedZ (x y : Option ℤ) : addZ.apply x y = addZ.apply y x := by
  cases x <;> cases y <;> simp [addZ, Function2.apply, Int.add_comm]
end ChoiceExtremes
theorem refines_natural_choice_minimum_turned (m n : Option ℕ) :
    Refines (addN.apply (mask (leN.apply n m) n) (mask (ltN.apply m n) m)) (floorN.apply (minR.apply (realN m) (realN n))) := by
  rw [turnedN]; exact refines_natural_choice_minimum m n
theorem refines_natural_choice_maximum_turned (m n : Option ℕ) :
    Refines (addN.apply (mask (leN.apply n m) m) (mask (ltN.apply m n) n)) (floorN.apply (maxR.apply (realN m) (realN n))) := by
  rw [turnedN]; exact refines_natural_choice_maximum m n
theorem refines_natural_choice_minimum_literal_turned (n a b c : Option ℕ)
    (h : Refines (not (nonzeroZ.apply (addZ.apply (castNZ.apply b) (mulZ.apply (some ((-1) : ℤ)) (castNZ.apply (addN.apply a (some ((1) : ℕ)))))))) (some true)) (h1 : Refines (leN.apply a c) (some true)) (h2 : Refines (leN.apply c b) (some true)) (h3 : Defined c) :
    Refines (addN.apply (mask (leN.apply b n) c) (mask (leN.apply n a) n)) (floorN.apply (minR.apply (realN n) (realN c))) := by
  rw [turnedN]; exact refines_natural_choice_minimum_literal n a b c h h1 h2 h3
theorem refines_natural_choice_maximum_literal_turned (n a b c : Option ℕ)
    (h : Refines (not (nonzeroZ.apply (addZ.apply (castNZ.apply b) (mulZ.apply (some ((-1) : ℤ)) (castNZ.apply (addN.apply a (some ((1) : ℕ)))))))) (some true)) (h1 : Refines (leN.apply a c) (some true)) (h2 : Refines (leN.apply c b) (some true)) (h3 : Defined c) :
    Refines (addN.apply (mask (leN.apply b n) n) (mask (leN.apply n a) c)) (floorN.apply (maxR.apply (realN n) (realN c))) := by
  rw [turnedN]; exact refines_natural_choice_maximum_literal n a b c h h1 h2 h3
theorem refines_integer_choice_minimum_turned (m n : Option ℤ) :
    Refines (addZ.apply (mask (leZ.apply n m) n) (mask (ltZ.apply m n) m)) (floorR.apply (minR.apply (realZ m) (realZ n))) := by
  rw [turnedZ]; exact refines_integer_choice_minimum m n
theorem refines_integer_choice_maximum_turned (m n : Option ℤ) :
    Refines (addZ.apply (mask (leZ.apply n m) m) (mask (ltZ.apply m n) n)) (floorR.apply (maxR.apply (realZ m) (realZ n))) := by
  rw [turnedZ]; exact refines_integer_choice_maximum m n
theorem refines_integer_choice_minimum_literal_turned (n a b c : Option ℤ)
    (h : Refines (not (nonzeroZ.apply (addZ.apply b (mulZ.apply (some ((-1) : ℤ)) (addZ.apply a (some ((1) : ℤ))))))) (some true)) (h1 : Refines (leZ.apply a c) (some true)) (h2 : Refines (leZ.apply c b) (some true)) (h3 : Defined c) :
    Refines (addZ.apply (mask (leZ.apply b n) c) (mask (leZ.apply n a) n)) (floorR.apply (minR.apply (realZ n) (realZ c))) := by
  rw [turnedZ]; exact refines_integer_choice_minimum_literal n a b c h h1 h2 h3
theorem refines_integer_choice_maximum_literal_turned (n a b c : Option ℤ)
    (h : Refines (not (nonzeroZ.apply (addZ.apply b (mulZ.apply (some ((-1) : ℤ)) (addZ.apply a (some ((1) : ℤ))))))) (some true)) (h1 : Refines (leZ.apply a c) (some true)) (h2 : Refines (leZ.apply c b) (some true)) (h3 : Defined c) :
    Refines (addZ.apply (mask (leZ.apply b n) n) (mask (leZ.apply n a) c)) (floorR.apply (maxR.apply (realZ n) (realZ c))) := by
  rw [turnedZ]; exact refines_integer_choice_maximum_literal n a b c h h1 h2 h3

namespace ChoiceExtremes
theorem lost {α β γ : Type} (f : Function2 α β γ) (x : Option α) (y : Option γ) : Refines (f.apply x none) y := by
  cases x <;> exact missing _
theorem both {p q r : Prop} {dp : Decidable p} {dq : Decidable q} {dr : Decidable r} (h : p ↔ q ∧ r) :
    Refines (some (@decide p dp)) (and (some (@decide q dq)) (some (@decide r dr))) := by
  refine refines_of_eq ?_
  by_cases hq : q <;> by_cases hr : r <;> simp [and, h, hq, hr]
theorem either {p q r : Prop} {dp : Decidable p} {dq : Decidable q} {dr : Decidable r} (h : p ↔ q ∨ r) :
    Refines (some (@decide p dp)) (or (some (@decide q dq)) (some (@decide r dr))) := by
  refine refines_of_eq ?_
  by_cases hq : q <;> by_cases hr : r <;> simp [or, h, hq, hr]
theorem minN (m n : ℕ) : floorN.apply (minR.apply (realN (some m)) (realN (some n))) = some (min m n) := by
  rw [realN_some, realN_some, min_some, floor_some, ← Nat.cast_min, Nat.floor_natCast]
theorem maxN (m n : ℕ) : floorN.apply (maxR.apply (realN (some m)) (realN (some n))) = some (max m n) := by
  rw [realN_some, realN_some, max_some, floor_some, ← Nat.cast_max, Nat.floor_natCast]
theorem minZ (m n : ℤ) : floorR.apply (minR.apply (realZ (some m)) (realZ (some n))) = some (min m n) := by
  rw [realZ_some, realZ_some, min_some, floorZ_some, ← Int.cast_min, Int.floor_intCast]
theorem maxZ (m n : ℤ) : floorR.apply (maxR.apply (realZ (some m)) (realZ (some n))) = some (max m n) := by
  rw [realZ_some, realZ_some, max_some, floorZ_some, ← Int.cast_max, Int.floor_intCast]
end ChoiceExtremes
open ChoiceExtremes
theorem refines_natural_floored_minimum_at_most (m n k : Option ℕ) : Refines (leN.apply (floorN.apply (minR.apply (realN m) (realN n))) k) (or (leN.apply m k) (leN.apply n k)) := by
  rcases k with _ | k
  · exact lost _ _ _
  rcases m with _ | m
  · exact missing _
  rcases n with _ | n
  · rw [show realN (some m) = some (m : ℝ) from realN_some m]; exact missing _
  rw [minN, leN_some, leN_some, leN_some]; exact either min_le_iff
theorem refines_natural_floored_minimum_at_least (m n k : Option ℕ) : Refines (leN.apply k (floorN.apply (minR.apply (realN m) (realN n)))) (and (leN.apply k m) (leN.apply k n)) := by
  rcases k with _ | k
  · exact missing _
  rcases m with _ | m
  · exact missing _
  rcases n with _ | n
  · rw [show realN (some m) = some (m : ℝ) from realN_some m]; exact missing _
  rw [minN, leN_some, leN_some, leN_some]; exact both le_min_iff
theorem refines_natural_floored_minimum_at_most_strict (m n k : Option ℕ) : Refines (ltN.apply (floorN.apply (minR.apply (realN m) (realN n))) k) (or (ltN.apply m k) (ltN.apply n k)) := by
  rcases k with _ | k
  · exact lost _ _ _
  rcases m with _ | m
  · exact missing _
  rcases n with _ | n
  · rw [show realN (some m) = some (m : ℝ) from realN_some m]; exact missing _
  rw [minN, ltN_some, ltN_some, ltN_some]; exact either min_lt_iff
theorem refines_natural_floored_minimum_at_least_strict (m n k : Option ℕ) : Refines (ltN.apply k (floorN.apply (minR.apply (realN m) (realN n)))) (and (ltN.apply k m) (ltN.apply k n)) := by
  rcases k with _ | k
  · exact missing _
  rcases m with _ | m
  · exact missing _
  rcases n with _ | n
  · rw [show realN (some m) = some (m : ℝ) from realN_some m]; exact missing _
  rw [minN, ltN_some, ltN_some, ltN_some]; exact both lt_min_iff
theorem refines_natural_floored_maximum_at_most (m n k : Option ℕ) : Refines (leN.apply (floorN.apply (maxR.apply (realN m) (realN n))) k) (and (leN.apply m k) (leN.apply n k)) := by
  rcases k with _ | k
  · exact lost _ _ _
  rcases m with _ | m
  · exact missing _
  rcases n with _ | n
  · rw [show realN (some m) = some (m : ℝ) from realN_some m]; exact missing _
  rw [maxN, leN_some, leN_some, leN_some]; exact both max_le_iff
theorem refines_natural_floored_maximum_at_least (m n k : Option ℕ) : Refines (leN.apply k (floorN.apply (maxR.apply (realN m) (realN n)))) (or (leN.apply k m) (leN.apply k n)) := by
  rcases k with _ | k
  · exact missing _
  rcases m with _ | m
  · exact missing _
  rcases n with _ | n
  · rw [show realN (some m) = some (m : ℝ) from realN_some m]; exact missing _
  rw [maxN, leN_some, leN_some, leN_some]; exact either le_max_iff
theorem refines_natural_floored_maximum_at_most_strict (m n k : Option ℕ) : Refines (ltN.apply (floorN.apply (maxR.apply (realN m) (realN n))) k) (and (ltN.apply m k) (ltN.apply n k)) := by
  rcases k with _ | k
  · exact lost _ _ _
  rcases m with _ | m
  · exact missing _
  rcases n with _ | n
  · rw [show realN (some m) = some (m : ℝ) from realN_some m]; exact missing _
  rw [maxN, ltN_some, ltN_some, ltN_some]; exact both max_lt_iff
theorem refines_natural_floored_maximum_at_least_strict (m n k : Option ℕ) : Refines (ltN.apply k (floorN.apply (maxR.apply (realN m) (realN n)))) (or (ltN.apply k m) (ltN.apply k n)) := by
  rcases k with _ | k
  · exact missing _
  rcases m with _ | m
  · exact missing _
  rcases n with _ | n
  · rw [show realN (some m) = some (m : ℝ) from realN_some m]; exact missing _
  rw [maxN, ltN_some, ltN_some, ltN_some]; exact either lt_max_iff
theorem refines_integer_floored_minimum_at_most (m n k : Option ℤ) : Refines (leZ.apply (floorR.apply (minR.apply (realZ m) (realZ n))) k) (or (leZ.apply m k) (leZ.apply n k)) := by
  rcases k with _ | k
  · exact lost _ _ _
  rcases m with _ | m
  · exact missing _
  rcases n with _ | n
  · rw [show realZ (some m) = some (m : ℝ) from realZ_some m]; exact missing _
  rw [minZ, leZ_some, leZ_some, leZ_some]; exact either min_le_iff
theorem refines_integer_floored_minimum_at_least (m n k : Option ℤ) : Refines (leZ.apply k (floorR.apply (minR.apply (realZ m) (realZ n)))) (and (leZ.apply k m) (leZ.apply k n)) := by
  rcases k with _ | k
  · exact missing _
  rcases m with _ | m
  · exact missing _
  rcases n with _ | n
  · rw [show realZ (some m) = some (m : ℝ) from realZ_some m]; exact missing _
  rw [minZ, leZ_some, leZ_some, leZ_some]; exact both le_min_iff
theorem refines_integer_floored_minimum_at_most_strict (m n k : Option ℤ) : Refines (ltZ.apply (floorR.apply (minR.apply (realZ m) (realZ n))) k) (or (ltZ.apply m k) (ltZ.apply n k)) := by
  rcases k with _ | k
  · exact lost _ _ _
  rcases m with _ | m
  · exact missing _
  rcases n with _ | n
  · rw [show realZ (some m) = some (m : ℝ) from realZ_some m]; exact missing _
  rw [minZ, ltZ_some, ltZ_some, ltZ_some]; exact either min_lt_iff
theorem refines_integer_floored_minimum_at_least_strict (m n k : Option ℤ) : Refines (ltZ.apply k (floorR.apply (minR.apply (realZ m) (realZ n)))) (and (ltZ.apply k m) (ltZ.apply k n)) := by
  rcases k with _ | k
  · exact missing _
  rcases m with _ | m
  · exact missing _
  rcases n with _ | n
  · rw [show realZ (some m) = some (m : ℝ) from realZ_some m]; exact missing _
  rw [minZ, ltZ_some, ltZ_some, ltZ_some]; exact both lt_min_iff
theorem refines_integer_floored_maximum_at_most (m n k : Option ℤ) : Refines (leZ.apply (floorR.apply (maxR.apply (realZ m) (realZ n))) k) (and (leZ.apply m k) (leZ.apply n k)) := by
  rcases k with _ | k
  · exact lost _ _ _
  rcases m with _ | m
  · exact missing _
  rcases n with _ | n
  · rw [show realZ (some m) = some (m : ℝ) from realZ_some m]; exact missing _
  rw [maxZ, leZ_some, leZ_some, leZ_some]; exact both max_le_iff
theorem refines_integer_floored_maximum_at_least (m n k : Option ℤ) : Refines (leZ.apply k (floorR.apply (maxR.apply (realZ m) (realZ n)))) (or (leZ.apply k m) (leZ.apply k n)) := by
  rcases k with _ | k
  · exact missing _
  rcases m with _ | m
  · exact missing _
  rcases n with _ | n
  · rw [show realZ (some m) = some (m : ℝ) from realZ_some m]; exact missing _
  rw [maxZ, leZ_some, leZ_some, leZ_some]; exact either le_max_iff
theorem refines_integer_floored_maximum_at_most_strict (m n k : Option ℤ) : Refines (ltZ.apply (floorR.apply (maxR.apply (realZ m) (realZ n))) k) (and (ltZ.apply m k) (ltZ.apply n k)) := by
  rcases k with _ | k
  · exact lost _ _ _
  rcases m with _ | m
  · exact missing _
  rcases n with _ | n
  · rw [show realZ (some m) = some (m : ℝ) from realZ_some m]; exact missing _
  rw [maxZ, ltZ_some, ltZ_some, ltZ_some]; exact both max_lt_iff
theorem refines_integer_floored_maximum_at_least_strict (m n k : Option ℤ) : Refines (ltZ.apply k (floorR.apply (maxR.apply (realZ m) (realZ n)))) (or (ltZ.apply k m) (ltZ.apply k n)) := by
  rcases k with _ | k
  · exact missing _
  rcases m with _ | m
  · exact missing _
  rcases n with _ | n
  · rw [show realZ (some m) = some (m : ℝ) from realZ_some m]; exact missing _
  rw [maxZ, ltZ_some, ltZ_some, ltZ_some]; exact either lt_max_iff

end QSym.Value
