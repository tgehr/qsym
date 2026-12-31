import QSym.MaskMap

/-! Expose decisions nested inside a natural-valued condition. The
selection rules work for arbitrary naturals. Recovering a value from
its nonzero test requires evidence that it is a bit. -/
namespace QSym.WalkSelect
open TrialPath

/-- Shannon expansion of a finite observation, with the same sampled
bit at every occurrence. The two cofactors are ordinary expressions. -/
theorem split (f : Bool → ℕ) (b : Bool) :
    f b = select b.toNat (f true) (f false) := by
  cases b <;> rfl

theorem equal (b : Bool) (x : ℕ) :
    b.toNat * x + (!b).toNat * x = x := by
  cases b <;> simp

theorem distrib (t a b x y : ℕ) :
    select (select t a b) x y = select t (select a x y) (select b x y) := by
  by_cases h : t ≠ 0
  · simp only [select, if_pos h]
  · simp only [select, if_neg h]

theorem product (a b x y : ℕ) :
    select (a*b) x y = select a (select b x y) y := by
  by_cases ha : a = 0
  · simp [select,ha]
  · simp [select,ha]

theorem sum (a b x y : ℕ) :
    select (a+b) x y = select a x (select b x y) := by
  by_cases ha : a = 0
  · simp [select,ha]
  · simp [select,ha]

theorem yes {t : ℕ} (h : decide (t ≠ 0) = true) (x y : ℕ) :
    select t x y = x :=
  if_pos (of_decide_eq_true h)

theorem no {t : ℕ} (h : decide (t ≠ 0) = false) (x y : ℕ) :
    select t x y = y :=
  if_neg (of_decide_eq_false h)

def Bit (x : ℕ) : Prop := x = 0 ∨ x = 1

theorem Bit.zero : Bit 0 := Or.inl rfl
theorem Bit.one : Bit 1 := Or.inr rfl

theorem Bit.coin (b : Bool) : Bit b.toNat := by
  cases b
  · exact Bit.zero
  · exact Bit.one

theorem Bit.branch (t : ℕ) {x y : ℕ} (h : Bit x) (g : Bit y) :
    Bit (select t x y) := by
  unfold select
  split <;> assumption

theorem boolean {x y : ℕ} (_p : Bit x) (h : x = y) :
    decide (x ≠ 0) = decide (y ≠ 0) :=
  congrArg (fun t : ℕ => decide (t ≠ 0)) h

theorem indicator {x y : ℕ} (p : Bit x) (h : x = y) :
    (decide (y ≠ 0)).toNat = y := by
  subst y
  rcases p with rfl | rfl <;> rfl

theorem castBool {x y : ℕ} (p : Bit x) (h : x = y) :
    ((decide (y ≠ 0)).toNat : ℝ) = (y : ℝ) :=
  congrArg (fun n : ℕ => (n : ℝ)) (indicator p h)

#qsym_check_axioms split
#qsym_check_axioms equal
#qsym_check_axioms distrib
#qsym_check_axioms product
#qsym_check_axioms sum
#qsym_check_axioms yes
#qsym_check_axioms no
#qsym_check_axioms Bit.zero
#qsym_check_axioms Bit.one
#qsym_check_axioms Bit.coin
#qsym_check_axioms Bit.branch
#qsym_check_axioms boolean
#qsym_check_axioms indicator
#qsym_check_axioms castBool

end QSym.WalkSelect
