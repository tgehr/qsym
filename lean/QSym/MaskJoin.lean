import QSym.RefinementBase
import QSym.Functions

/-! Two terms under tests that rule each other out, as one term under either
test, where the second test holds only where both have one value. -/
namespace QSym.Value
open Functions

private theorem refuted {p : Prop} (h : Refines (some false) (some true)) : p := by simpa using h _ rfl
private theorem agree_integer {a b : ℤ}
    (h : Refines (or (not (some true)) (not (nonzeroZ.apply (addZ.apply (some a) (mulZ.apply (some (-1)) (some b)))))) (some true)) : a = b := by
  by_contra n
  have k : a + -1*b ≠ 0 := fun c => n (by omega)
  have e : nonzeroZ.apply (addZ.apply (some a) (mulZ.apply (some (-1)) (some b))) = some true := by
    simp only [Function1.apply, Function2.apply, nonzeroZ, addZ, mulZ, Option.some_bind, if_true]
    exact congrArg some (decide_eq_true k)
  rw [e] at h; exact refuted h
private theorem agree_rational {a b : ℚ}
    (h : Refines (or (not (some true)) (not (nonzeroQ.apply (addQ.apply (some a) (mulQ.apply (some ((-1)/1 : ℚ)) (some b)))))) (some true)) : a = b := by
  by_contra n
  have k : a + ((-1)/1 : ℚ)*b ≠ 0 := fun c => n (by linarith)
  have e : nonzeroQ.apply (addQ.apply (some a) (mulQ.apply (some ((-1)/1 : ℚ)) (some b))) = some true := by
    simp only [Function1.apply, Function2.apply, nonzeroQ, addQ, mulQ, Option.some_bind, if_true]
    exact congrArg some (decide_eq_true k)
  rw [e] at h; exact refuted h
private theorem cast_some (a : ℕ) : castNZ.apply (some a) = some (a : ℤ) := by simp [castNZ, Function1.apply]

theorem refines_natural_mask_extended (p q : Option Bool) (x y : Option ℕ) (h : Refines (not (and p q)) (some true))
    (h' : Refines (or (not q) (not (nonzeroZ.apply (addZ.apply (castNZ.apply x) (mulZ.apply (some ((-1) : ℤ)) (castNZ.apply y)))))) (some true)) (known : Defined x) :
    Refines (addN.apply (mask p x) (mask q y)) (mask (or p q) x) := by
  obtain ⟨a, rfl⟩ := known
  rcases p with _ | _ | _ <;> rcases q with _ | _ | _ <;> rcases y with _ | b
  all_goals first
    | (refine fun w hw => ?_; simp [mask, Function2.apply] at hw; done)
    | exact refuted h
    | (refine refines_of_eq ?_; simp [mask, or, Function2.apply, addN]; done)
    | (rw [cast_some, cast_some] at h'
       have e : a = b := by exact_mod_cast agree_integer h'
       subst e; refine refines_of_eq ?_; simp [mask, or, Function2.apply, addN])

theorem refines_natural_mask_extended_reversed (p q : Option Bool) (x y : Option ℕ) (h : Refines (not (and p q)) (some true))
    (h' : Refines (or (not q) (not (nonzeroZ.apply (addZ.apply (castNZ.apply x) (mulZ.apply (some ((-1) : ℤ)) (castNZ.apply y)))))) (some true)) (known : Defined x) :
    Refines (addN.apply (mask q y) (mask p x)) (mask (or p q) x) := by
  obtain ⟨a, rfl⟩ := known
  rcases p with _ | _ | _ <;> rcases q with _ | _ | _ <;> rcases y with _ | b
  all_goals first
    | (refine fun w hw => ?_; simp [mask, Function2.apply] at hw; done)
    | exact refuted h
    | (refine refines_of_eq ?_; simp [mask, or, Function2.apply, addN]; done)
    | (rw [cast_some, cast_some] at h'
       have e : a = b := by exact_mod_cast agree_integer h'
       subst e; refine refines_of_eq ?_; simp [mask, or, Function2.apply, addN])

theorem refines_integer_mask_extended (p q : Option Bool) (x y : Option ℤ) (h : Refines (not (and p q)) (some true))
    (h' : Refines (or (not q) (not (nonzeroZ.apply (addZ.apply x (mulZ.apply (some ((-1) : ℤ)) y))))) (some true)) (known : Defined x) :
    Refines (addZ.apply (mask p x) (mask q y)) (mask (or p q) x) := by
  obtain ⟨a, rfl⟩ := known
  rcases p with _ | _ | _ <;> rcases q with _ | _ | _ <;> rcases y with _ | b
  all_goals first
    | (refine fun w hw => ?_; simp [mask, Function2.apply] at hw; done)
    | exact refuted h
    | (refine refines_of_eq ?_; simp [mask, or, Function2.apply, addZ]; done)
    | (have e : a = b := agree_integer h'
       subst e; refine refines_of_eq ?_; simp [mask, or, Function2.apply, addZ])

theorem refines_integer_mask_extended_reversed (p q : Option Bool) (x y : Option ℤ) (h : Refines (not (and p q)) (some true))
    (h' : Refines (or (not q) (not (nonzeroZ.apply (addZ.apply x (mulZ.apply (some ((-1) : ℤ)) y))))) (some true)) (known : Defined x) :
    Refines (addZ.apply (mask q y) (mask p x)) (mask (or p q) x) := by
  obtain ⟨a, rfl⟩ := known
  rcases p with _ | _ | _ <;> rcases q with _ | _ | _ <;> rcases y with _ | b
  all_goals first
    | (refine fun w hw => ?_; simp [mask, Function2.apply] at hw; done)
    | exact refuted h
    | (refine refines_of_eq ?_; simp [mask, or, Function2.apply, addZ]; done)
    | (have e : a = b := agree_integer h'
       subst e; refine refines_of_eq ?_; simp [mask, or, Function2.apply, addZ])

theorem refines_rational_mask_extended (p q : Option Bool) (x y : Option ℚ) (h : Refines (not (and p q)) (some true))
    (h' : Refines (or (not q) (not (nonzeroQ.apply (addQ.apply x (mulQ.apply (some ((-1)/1 : ℚ)) y))))) (some true)) (known : Defined x) :
    Refines (addQ.apply (mask p x) (mask q y)) (mask (or p q) x) := by
  obtain ⟨a, rfl⟩ := known
  rcases p with _ | _ | _ <;> rcases q with _ | _ | _ <;> rcases y with _ | b
  all_goals first
    | (refine fun w hw => ?_; simp [mask, Function2.apply] at hw; done)
    | exact refuted h
    | (refine refines_of_eq ?_; simp [mask, or, Function2.apply, addQ]; done)
    | (have e : a = b := agree_rational h'
       subst e; refine refines_of_eq ?_; simp [mask, or, Function2.apply, addQ])

theorem refines_rational_mask_extended_reversed (p q : Option Bool) (x y : Option ℚ) (h : Refines (not (and p q)) (some true))
    (h' : Refines (or (not q) (not (nonzeroQ.apply (addQ.apply x (mulQ.apply (some ((-1)/1 : ℚ)) y))))) (some true)) (known : Defined x) :
    Refines (addQ.apply (mask q y) (mask p x)) (mask (or p q) x) := by
  obtain ⟨a, rfl⟩ := known
  rcases p with _ | _ | _ <;> rcases q with _ | _ | _ <;> rcases y with _ | b
  all_goals first
    | (refine fun w hw => ?_; simp [mask, Function2.apply] at hw; done)
    | exact refuted h
    | (refine refines_of_eq ?_; simp [mask, or, Function2.apply, addQ]; done)
    | (have e : a = b := agree_rational h'
       subst e; refine refines_of_eq ?_; simp [mask, or, Function2.apply, addQ])

end QSym.Value
