import QSym.DistributionWeightObservation
import QSym.DistributionSum
import QSym.SummationLinearity

noncomputable section
namespace QSym.Distribution

/-- A nonzero signed scalar preserves and reflects existence of all the
integrals and absolutely convergent sums in an observation. -/
theorem integrate_scale_test (d : D α) (c : ℝ) (hc : c ≠ 0) (f : α → Option ℝ) :
    integrate d (fun x => Value.mul (some c) (f x)) = Value.mul (some c) (integrate d f) := by
  induction d with
  | invalid | dirac => rfl
  | zero => simp [integrate, Value.mul]
  | density w v =>
    refine Eq.trans ?_ (partialIntegral_scale_nonzero MeasureTheory.volume c hc _)
    apply congrArg (partialIntegral MeasureTheory.volume)
    funext r
    cases hv : v r with
    | none => cases w r <;> rfl
    | some x => exact Value.mul_left_comm (w r) (some c) (f x)
  | add a b ha hb =>
    change Value.add _ _ = Value.mul (some c) (Value.add (integrate a f) (integrate b f))
    rw [ha, hb]
    cases integrate a f <;> cases integrate b f <;> simp [Value.add, Value.mul, mul_add]
  | scale r a ih =>
    change Value.mul (some r) _ = Value.mul (some c) (Value.mul (some r) (integrate a f))
    rw [ih, Value.mul_left_comm]
  | integral k ih =>
    exact (congrArg (partialIntegral MeasureTheory.volume) (funext ih)).trans
      (partialIntegral_scale_nonzero MeasureTheory.volume c hc _)
  | sum k ih =>
    refine (congrArg partialSum (funext ih)).trans ?_
    simpa only [partialSum_eq_value] using SummationLinearity.scale_nonzero c hc (fun i => integrate (k i) f)

theorem mass_weight_one (d : Option (D α)) (c : Option ℝ) (h : c = some 1) :
    massValue (weightValue (some (fun _ => c)) d) = massValue d := by
  subst c
  exact mass_weight_test _ _

/-- A weight that does not depend on its point, and is defined and nonzero
there: the mass scaled by it. -/
theorem mass_weight_nonzero (d : Option (D α)) (c : Option ℝ) (hc : Value.nonzero c = some true) :
    massValue (weightValue (some (fun _ => c)) d) = Value.mul c (massValue d) := by
  cases c with
  | none => simp [Value.nonzero] at hc
  | some r =>
    have hr : r ≠ 0 := by simpa [Value.nonzero] using hc
    rw [mass_weight_test]
    cases d with
    | none => rfl
    | some d =>
      simpa only [Value.mul_one_right] using integrate_scale_test d r hr (fun _ => some 1)

/-- In the active branch of a mask whose test implies that a weight that does
not depend on its point is nonzero, the mass under that weight is the mass
scaled by it. -/
theorem mask_weight_active {ι γ : Type} (p : ι → Option Bool) (c : ι → Option ℝ) (d : ι → Option (D γ))
    (h : some (fun x => Value.or (Value.not (p x)) (Value.nonzero (c x))) = some (fun _ : ι => some true)) (x : ι) :
    Value.mask (p x) (massValue (weightValue (some (fun _ => c x)) (d x))) =
      Value.mask (p x) (Value.mul (c x) (massValue (d x))) := by
  apply Value.UnderMask.sound
  intro active
  apply mass_weight_nonzero
  simpa [active, Value.not, Value.or] using congrFun (Option.some.inj h) x

theorem mask_weight_implication {ι γ : Type} (p : ι → Option Bool) (c : ι → Option ℝ) (d : ι → Option (D γ))
    (h : some (fun x => Value.or (Value.not (p x)) (Value.nonzero (c x))) = some (fun _ : ι => some true)) :
    some (fun x => Value.mask (p x) (massValue (weightValue (some (fun _ => c x)) (d x)))) =
      some (fun x => Value.mask (p x) (Value.mul (c x) (massValue (d x)))) :=
  congrArg some (funext (mask_weight_active p c d h))

theorem mask_weight_implication_left {ι γ : Type} (o : ι → Option ℝ) (p : ι → Option Bool) (c : ι → Option ℝ)
    (d : ι → Option (D γ))
    (h : some (fun x => Value.or (Value.not (p x)) (Value.nonzero (c x))) = some (fun _ : ι => some true)) :
    some (fun x => Value.add (Value.mask (p x) (massValue (weightValue (some (fun _ => c x)) (d x)))) (o x)) =
      some (fun x => Value.add (Value.mask (p x) (Value.mul (c x) (massValue (d x)))) (o x)) :=
  congrArg some (funext fun x => congrArg (fun y => Value.add y (o x)) (mask_weight_active p c d h x))

theorem mask_weight_implication_right {ι γ : Type} (o : ι → Option ℝ) (p : ι → Option Bool) (c : ι → Option ℝ)
    (d : ι → Option (D γ))
    (h : some (fun x => Value.or (Value.not (p x)) (Value.nonzero (c x))) = some (fun _ : ι => some true)) :
    some (fun x => Value.add (o x) (Value.mask (p x) (massValue (weightValue (some (fun _ => c x)) (d x))))) =
      some (fun x => Value.add (o x) (Value.mask (p x) (Value.mul (c x) (massValue (d x))))) :=
  congrArg some (funext fun x => congrArg (Value.add (o x)) (mask_weight_active p c d h x))

theorem mass_weight_constant (d : Option (D α)) (q : ℚ) (hq : q ≠ 0)
    (c : Option ℝ) (h : c = some (q : ℝ)) :
    massValue (weightValue (some (fun _ => c)) d) = Value.mul c (massValue d) := by
  subst c
  rw [mass_weight_test]
  cases d with
  | none => rfl
  | some d =>
    have hn : (q : ℝ) ≠ 0 := by exact_mod_cast hq
    simpa only [Value.mul_one_right] using integrate_scale_test d (q : ℝ) hn (fun _ => some 1)

end QSym.Distribution
