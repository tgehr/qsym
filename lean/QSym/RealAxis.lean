import QSym.Value

/-! A partial real coordinate built from translations and reflections.
Offsets may be undefined. The inverse must recover exactly the graph of
the written coordinate, including the empty graph in that case. -/
namespace QSym
noncomputable section

inductive RealAxis where
  | output
  | neg (x : RealAxis)
  | add (x : RealAxis) (offset : Option ℝ)
  | addLeft (offset : Option ℝ) (x : RealAxis)
  | sub (x : RealAxis) (offset : Option ℝ)
  | subFrom (offset : Option ℝ) (x : RealAxis)

namespace RealAxis

private def minus (x : Option ℝ) := Value.mul (some ((-1 : ℤ) : ℝ)) x
private def diff (x y : Option ℝ) := Value.add x (minus y)

/-- The input syntax, read from the output variable to the outermost map. -/
def forward (x : Option ℝ) : RealAxis → Option ℝ
  | .output => x
  | .neg a => minus (forward x a)
  | .add a c => Value.add (forward x a) c
  | .addLeft c a => Value.add c (forward x a)
  | .sub a c => diff (forward x a) c
  | .subFrom c a => diff c (forward x a)

/-- Pull a target value back through a composition, in reverse order. -/
def inverse (y : Option ℝ) : RealAxis → Option ℝ
  | .output => y
  | .neg a => inverse (minus y) a
  | .add a c | .addLeft c a => inverse (diff y c) a
  | .sub a c => inverse (Value.add y c) a
  | .subFrom c a => inverse (diff c y) a

@[simp] theorem inverse_none (a : RealAxis) : inverse none a = none := by
  induction a <;> simp [inverse, diff, minus, Value.mul, Value.add, *]

theorem inverse_iff (a : RealAxis) (x y : ℝ) :
    inverse (some y) a = some x ↔ forward (some x) a = some y := by
  induction a generalizing y with
  | output => exact eq_comm
  | neg a ih =>
    simp only [inverse, forward, minus, Value.mul, ih]
    cases forward (some x) a <;> simp [Value.mul]
    constructor <;> intro h <;> linarith
  | add a c ih | addLeft c a ih | sub a c ih | subFrom c a ih =>
    cases c <;> simp only [inverse, forward, diff, minus, Value.add, Value.mul, inverse_none, ih] <;>
      cases forward (some x) a <;> simp [Value.mul, Value.add]
    constructor <;> intro h <;> linarith

/-- The unique partial preimage of a point. A caller can use the first
    projection as a value and the second as the exact graph specification. -/
def preimage (y : Option ℝ) (a : RealAxis) :
    { v : Option ℝ // ∀ x, v = some x ↔ ∃ z, y = some z ∧ forward (some x) a = some z } :=
  ⟨inverse y a, by
    intro x
    cases y <;> simp [inverse_iff]⟩

end RealAxis
end
end QSym
