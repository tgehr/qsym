import QSym.DistributionCoordinateDomain

/-! The test that a product is not zero, where one of its factors is not zero
by its form: that factor is present, and the other one is not zero. -/

namespace QSym.Distribution.GraphFibre.Coordinates.Grid.Nonzero

theorem test_left (c u : Option ℝ) (h : Nonzero (fun _ => c)) :
    Value.nonzero (Value.mul c u) = c.bind (fun _ => Value.nonzero u) := by
  cases c with
  | none => rfl
  | some v =>
    have hv : v ≠ 0 := h 0 v rfl
    cases u with
    | none => rfl
    | some w => simp [Value.nonzero, Value.mul, hv]

theorem test_right (c u : Option ℝ) (h : Nonzero (fun _ => c)) :
    Value.nonzero (Value.mul u c) = c.bind (fun _ => Value.nonzero u) := by
  rw [← test_left c u h]
  cases c <;> cases u <;> simp [Value.mul, mul_comm]

end QSym.Distribution.GraphFibre.Coordinates.Grid.Nonzero
