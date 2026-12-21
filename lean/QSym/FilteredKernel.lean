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

/-- Only the test value at x can affect the result. This property
    composes even when a row has no finite mass of its own. -/
def TestsAt (x : α) (d : Option (D α)) : Prop :=
  ∀ f g : α → ℝ, f x = g x →
    (d.bind fun a => integrate a (fun y => some (f y))) =
    (d.bind fun a => integrate a (fun y => some (g y)))

namespace TestsAt
variable {x : α} {a b : Option (D α)}

theorem point {y : Option α} (e : y = some x) : TestsAt x (diracValue y) := by
  subst y
  exact fun f g h => congrArg some h

theorem reject : TestsAt x zeroValue := fun _ _ _ => rfl

theorem branch (p : Option Bool) (ha : TestsAt x a) (hb : TestsAt x b) :
    TestsAt x (Binding.conditionalValue p a b) := by
  cases p with
  | none => exact fun _ _ _ => rfl
  | some p => cases p; exact hb; exact ha

theorem scale (r : Option ℝ) (ha : TestsAt x a) : TestsAt x (scaleValue r a) := by
  intro f g e
  rw [integrate_scaleValue, integrate_scaleValue, ha f g e]

theorem add (ha : TestsAt x a) (hb : TestsAt x b) : TestsAt x (addValue a b) := by
  intro f g e
  rw [integrate_addValue, integrate_addValue, ha f g e, hb f g e]

theorem bindRows (d : Option (D β)) (k : β → Option (D α)) (h : ∀ t, TestsAt x (k t)) :
    TestsAt x (bindValue d (some k)) := by
  intro f g e
  cases d with
  | none => rfl
  | some d =>
    change (bind d k).bind _ = (bind d k).bind _
    rw [integrate_bind, integrate_bind]
    exact congrArg (integrate d) (funext fun t => h t f g e)

theorem realRows {x : ℝ} (d : Option (D β)) (k : β → Option (D ℝ)) (h : ∀ t, TestsAt x (k t)) :
    TestsAt x (GraphFibre.realBindValue d (some k)) := by
  intro f g e
  rw [GraphFibre.realBind_total, GraphFibre.realBind_total]
  exact bindRows d k h f g e

theorem raw (x : α) (z : ℝ) (hm : massValue a = some z) (h : TestsAt x a) :
    TotalEq a (some (.scale z (.dirac x))) := by
  intro f
  refine (h f (fun _ => f x) rfl).trans ?_
  cases a with
  | none => contradiction
  | some d =>
    change integrate d (fun _ => some 1) = some z at hm
    change integrate d (fun _ => some (f x)) = some (z * f x)
    rw [integrate_constant_defined d (f x) ⟨z,hm⟩, hm]
    simp [Value.mul, mul_comm]

theorem normalized (x : α) (z : ℝ) (hz : 0 < z) (hm : massValue a = some z) (h : TestsAt x a) :
    Normalized a (some (.dirac x)) := by
  refine ⟨z, hz, hm, fun f => ?_⟩
  rw [integrate_scaleValue, raw x z hm h f]
  change some (z⁻¹ * (z * f x)) = some (f x)
  rw [← mul_assoc, inv_mul_cancel₀ hz.ne', one_mul]

/-- A common return value under any number of draws can itself be
computed. Its definedness and the mass of the full law are separate
premises, so this also covers partial computations and filtering. -/
theorem common {x : Option α} {z : ℝ} (hm : massValue a = some z) (hz : 0 < z)
    (hx : massValue (diracValue x) = some 1)
    (hs : ∀ y, x = some y → TestsAt y a) :
    Normalized a (diracValue x) ∧ TotalEq a (scaleValue (some z) (diracValue x)) := by
  cases x with
  | none => contradiction
  | some y => exact ⟨normalized y z hz hm (hs y rfl), raw y z hm (hs y rfl)⟩

/-- Zero weight erases a point for every total test. For an undefined
    payload both sides stay undefined. This does not erase a general
    kernel, whose integral can have a test-dependent domain. -/
theorem zeroPoint {r : Option ℝ} (hr : r = some 0) (y : Option α) :
    TestsAt x (scaleValue r (diracValue y)) := by
  subst r
  intro f g _
  cases y with
  | none => rfl
  | some y =>
    change some ((0 : ℝ) * f y) = some (0 * g y)
    rw [zero_mul, zero_mul]

/-- When every reachable marker carries the same payload, expose the
    payload with zero error probability. The unit mass is checked across
    all branches, including the markers whose weight vanishes. -/
theorem checkedCommon {a : Option (D (D α))} {x : Option α}
    (hm : massValue a = some 1) (hx : massValue (diracValue x) = some 1)
    (hs : ∀ y, x = some y → TestsAt (.dirac y) a) :
    Normalized a (withFailure (diracValue x) 0) ∧ TotalEq a (withFailure (diracValue x) 0) := by
  cases x with
  | none => contradiction
  | some y =>
    have eq : TotalEq a (some (.dirac (.dirac y))) := by
      intro f
      rw [raw (.dirac y) 1 hm (hs y rfl) f]
      change some ((1 : ℝ) * f (.dirac y)) = some (f (.dirac y))
      rw [one_mul]
    have h := checkedPoint (x := some y) rfl
    exact ⟨transfer_normalized eq h.1, transfer_raw eq h.2⟩

/-- For a supported row, a finite mass is enough to pull out its single
    score. Without finiteness a zero test might conceal a divergent row. -/
theorem supported (h : TestsAt x a) (hm : Value.Defined (massValue a)) : SupportedAt x a := by
  obtain ⟨z, hz⟩ := hm
  intro f
  rw [raw x z hz h f, hz]
  rfl

/-- The strict source integral forces each tested row to have finite mass,
    including at source points of weight zero. Nested draws, observations
    and partial intermediate kernels may all contribute to that mass. -/
theorem filter {w : ℝ → Option ℝ} {k : ℝ → Option (D ℝ)}
    (hm : Value.Defined (massValue (GraphFibre.realBindValue
      (weightValue (some w) lebesgueValue) (some k)))) (rows : ∀ t, TestsAt t (k t)) :
    TotalEq (GraphFibre.realBindValue (weightValue (some w) lebesgueValue) (some k))
      (weightValue (some fun x => massValue (k x)) (weightValue (some w) lebesgueValue)) := by
  apply SupportedAt.filter
  intro t
  apply (rows t).supported
  have hw : weightValue (some w) lebesgueValue = some (.density w some) := by
    simp [weightValue, weight, lebesgueValue, densityValue, Value.mul_one_left]
  rw [GraphFibre.realBind_mass, hw] at hm
  have h : Value.Defined (partialIntegral MeasureTheory.volume
      (fun x => Value.mul (w x) (massValue (k x)))) := by
    change Value.Defined ((bind (.density w some) k).bind fun d => integrate d (fun _ => some 1)) at hm
    rw [integrate_bind] at hm
    exact hm
  exact ((Value.defined_mul ..).mp (((partialIntegral_defined_iff _ _).mp h).1 t)).2

/-- Normalize underneath the density by a nonzero constant. This step
    keeps the integrability requirement even for unbounded total tests. -/
theorem normalized_filter {w : ℝ → Option ℝ} {k : ℝ → Option (D ℝ)}
    (z : ℝ) {q : Option ℝ} (hz : 0 < z) (hq : q = some z⁻¹)
    (hm : massValue (GraphFibre.realBindValue
      (weightValue (some w) lebesgueValue) (some k)) = some z)
    (rows : ∀ t, TestsAt t (k t)) :
    Normalized (GraphFibre.realBindValue (weightValue (some w) lebesgueValue) (some k))
      (weightValue (some fun x => Value.mul (Value.mul (w x) (massValue (k x))) q) lebesgueValue) := by
  subst q
  refine ⟨z, hz, hm, fun f => ?_⟩
  rw [integrate_scaleValue, filter ⟨z, hm⟩ rows f]
  have weight_eq (g : ℝ → Option ℝ) : weightValue (some g) lebesgueValue = some (.density g some) := by
    simp [weightValue, weight, lebesgueValue, densityValue, Value.mul_one_left]
  rw [weight_weight_lebesgue, weight_eq, weight_eq]
  simp only [Option.some_bind, integrate]
  rw [← partialIntegral_scale_nonzero _ _ (inv_ne_zero hz.ne')]
  apply congrArg (partialIntegral MeasureTheory.volume)
  funext t
  cases w t <;> cases massValue (k t) <;> simp [Value.mul, mul_comm, mul_left_comm, mul_assoc]

end TestsAt
end QSym.Distribution
