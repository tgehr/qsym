import QSym.Functions

/-! A multiple of a number D beside a term over D: where D is zero, the inverse of it is
missing on both sides, so that the multiple reads without it. -/

noncomputable section
namespace QSym.QuotientsApart

theorem real (d y r : Option ℝ) : Value.add (Value.mul (Value.mul d (Value.inv d)) y) (Value.mul r (Value.inv d)) = Value.add y (Value.mul r (Value.inv d)) := by
  classical
  cases d with
  | none => cases r <;> cases y <;> simp [Value.inv, Value.mul, Value.add]
  | some d =>
    by_cases h : d = 0
    · cases r <;> cases y <;> simp [Value.inv, Value.mul, Value.add, h]
    · cases r <;> cases y <;> simp [Value.inv, Value.mul, Value.add, h]

theorem embedded (d : Option ℚ) (y r : Option ℝ) :
    Value.add (Value.mul (Value.mul (Functions.castQR.apply d) (Functions.castQR.apply (Functions.invQ.apply d))) y) (Value.mul r (Functions.castQR.apply (Functions.invQ.apply d))) =
      Value.add y (Value.mul r (Functions.castQR.apply (Functions.invQ.apply d))) := by
  cases d with
  | none => cases r <;> cases y <;> simp [Function1.apply, Value.mul, Value.add]
  | some d =>
    by_cases h : d = 0
    · cases r <;> cases y <;> simp [Function1.apply, Functions.invQ, Value.mul, Value.add, h]
    · cases r <;> cases y <;> simp [Function1.apply, Functions.invQ, Functions.castQR, Value.mul, Value.add, h]

private theorem add_assoc (x y z : Option ℝ) : Value.add (Value.add x y) z = Value.add x (Value.add y z) := by
  cases x <;> cases y <;> cases z <;> simp [Value.add, _root_.add_assoc]

theorem real_beside (d y r o : Option ℝ) : Value.add (Value.mul (Value.mul d (Value.inv d)) y) (Value.add (Value.mul r (Value.inv d)) o) =
    Value.add y (Value.add (Value.mul r (Value.inv d)) o) := by
  rw [← add_assoc, real, add_assoc]

theorem embedded_beside (d : Option ℚ) (y r o : Option ℝ) :
    Value.add (Value.mul (Value.mul (Functions.castQR.apply d) (Functions.castQR.apply (Functions.invQ.apply d))) y) (Value.add (Value.mul r (Functions.castQR.apply (Functions.invQ.apply d))) o) =
      Value.add y (Value.add (Value.mul r (Functions.castQR.apply (Functions.invQ.apply d))) o) := by
  rw [← add_assoc, embedded, add_assoc]

end QSym.QuotientsApart
