import QSym.ConstantKernel

/- A continuation that returns only the argument it was passed can
   change the weight at that argument. This is an observation theorem
   for total tests. Replacing such a bind beneath a partial test could
   change its definedness. -/
noncomputable section
namespace QSym.Distribution

def SupportedAt (x : α) (d : Option (D α)) : Prop :=
  ∀ f : α → ℝ, (d.bind fun a => integrate a (fun t => some (f t))) =
    Value.mul (massValue d) (some (f x))

namespace SupportedAt
variable {x : α} {a b : Option (D α)}

theorem self (x : α) : SupportedAt x (diracValue (some x)) := by
  intro f
  exact (Value.mul_one_left (some (f x))).symm

theorem reject : SupportedAt x zeroValue := by
  intro f
  change some (0 : ℝ) = some (0 * f x)
  rw [zero_mul]

theorem branch (p : Option Bool) (ha : SupportedAt x a) (hb : SupportedAt x b) :
    SupportedAt x (Binding.conditionalValue p a b) := by
  cases p with
  | none => intro f; rfl
  | some p => cases p; exact hb; exact ha

theorem scale (r : Option ℝ) (ha : SupportedAt x a) :
    SupportedAt x (scaleValue r a) := by
  intro f
  cases r with
  | none => rfl
  | some r =>
    cases a with
    | none => rfl
    | some a =>
      change Value.mul (some r) (integrate a (fun y => some (f y))) =
        Value.mul (Value.mul (some r) (massValue (some a))) (some (f x))
      have h : integrate a (fun y => some (f y)) = Value.mul (massValue (some a)) (some (f x)) := ha f
      rw [h]
      cases massValue (some a) <;> simp [Value.mul, mul_assoc]

theorem add (ha : SupportedAt x a) (hb : SupportedAt x b) :
    SupportedAt x (addValue a b) := by
  intro f
  cases a with
  | none => rfl
  | some a =>
    cases b with
    | none => rfl
    | some b =>
      change Value.add (integrate a (fun y => some (f y))) (integrate b (fun y => some (f y))) =
        Value.mul (Value.add (massValue (some a)) (massValue (some b))) (some (f x))
      have h (d : D α) (hd : SupportedAt x (some d)) :
          integrate d (fun y => some (f y)) = Value.mul (massValue (some d)) (some (f x)) := hd f
      rw [h a ha, h b hb]
      cases massValue (some a) <;> cases massValue (some b) <;> simp [Value.mul, Value.add, add_mul]

theorem filter (w : ℝ → Option ℝ) (k : ℝ → Option (D ℝ)) (h : ∀ t, SupportedAt t (k t)) :
    TotalEq (GraphFibre.realBindValue (weightValue (some w) lebesgueValue) (some k))
      (weightValue (some fun x => massValue (k x)) (weightValue (some w) lebesgueValue)) := by
  intro f
  refine (GraphFibre.realBind_total _ _ f).trans ?_
  simp only [weightValue, weight, lebesgueValue, densityValue, Option.map_some, Option.some_bind,
    Value.mul_one_left, bindValue, bind, integrate]
  apply congrArg (partialIntegral MeasureTheory.volume)
  funext x
  simp only [Option.some_bind, Value.mul_one_left]
  specialize h x f
  cases hw : w x with
  | none => rfl
  | some r =>
    cases hk : k x with
    | none => rfl
    | some a =>
      rw [hk] at h
      change Value.mul (some r) (integrate a (fun y => some (f y))) =
        Value.mul (Value.mul (some r) (massValue (some a))) (some (f x))
      change integrate a _ = _ at h
      rw [h]
      cases massValue (some a) <;> simp [Value.mul, mul_assoc]

end SupportedAt
end QSym.Distribution
