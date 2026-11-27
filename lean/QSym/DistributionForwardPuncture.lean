import QSym.DistributionOrbitDensity

/-! A silent real translation fails exactly when its orbit reaches the point
excluded by its guard. The inverse-index test also admits partial, captured
strides and a stationary orbit. -/
noncomputable section
namespace QSym.Distribution.Atomic
open scoped Classical

def puncturedStep (hole delta : Option ℝ) (x : ℝ) :=
  Binding.guardValue (awayFromAtom hole (some x)) (Value.add (some x) delta)

theorem punctured_step_form (reverse : Bool) (hole delta : Option ℝ) (x : ℝ) :
    Binding.guardValue (if reverse then awayFromAtom (some x) hole else awayFromAtom hole (some x))
      (Value.add (some x) delta) = puncturedStep hole delta x := by
  cases reverse with
  | false => rfl
  | true =>
    cases hole with
    | none => rfl
    | some h =>
      by_cases eq : h=x <;> simp [puncturedStep, awayFromAtom, Value.nonzero, Value.add, Value.mul,
        ← sub_eq_add_neg, sub_eq_zero, eq, Ne.symm]

def avoidsPuncture (hole delta x : Option ℝ) :=
  Binding.conditionalValue (Value.nonzero delta) (offRealRay x hole (Value.inv delta)) (awayFromAtom hole x)

private theorem avoids_ray (x h d : ℝ) (hd : d ≠ 0) :
    offRealRay (some x) (some h) (some d⁻¹) = some true ↔ ∀ n, h ≠ realRay d x n := by
  have eq := density_real_ray_guard x h d hd
  by_cases avoid : ∀ n, h ≠ realRay d x n <;> by_cases test : offRealRay (some x) (some h) (some d⁻¹) = some true <;>
    simp_all [Binding.guardValue]

theorem functionValue_forward_puncture (hole delta : Option ℝ)
    {f : (ℝ → Option (D α)) → Option (ℝ → Option (D α))}
    (source : ∀ k, f k = some (fun x => (puncturedStep hole delta x).bind k)) :
    functionValue (some f) = some (fun x => Binding.guardValue (avoidsPuncture hole delta (some x)) zeroValue) := by
  have absent (failure : ∀ x, puncturedStep hole delta x = none) (out : ∀ x, avoidsPuncture hole delta (some x) ≠ some true) :
      functionValue (some f) = some (fun x => Binding.guardValue (avoidsPuncture hole delta (some x)) zeroValue) := by
    rw [functionValue_forward_fails _ (fun x => ⟨1, by simp [followInput, failure]⟩) source]
    apply congrArg some; funext x; simp [Binding.guardValue, out x]
  rcases delta with _ | d
  · apply absent _ (fun _ => by simp [avoidsPuncture, Value.nonzero, Binding.conditionalValue])
    intro x
    simp [puncturedStep, Value.add, Binding.guardValue]
  rcases hole with _ | h
  · apply absent (fun _ => rfl)
    intro x
    by_cases hz : d=0 <;> simp [avoidsPuncture, hz, Value.nonzero, Binding.conditionalValue, offRealRay, awayFromAtom,
      Value.add, Value.mul, Value.inv, Summation.realIndexN, Summation.realIndexZ, Functions.floorN, Function1.apply]
  have step (x : ℝ) : puncturedStep (some h) (some d) x = if h ≠ x then some (x+d) else none := by
    by_cases eq : x=h <;> simp [puncturedStep, awayFromAtom, Binding.guardValue, Value.add, Value.mul, Value.nonzero,
      ← sub_eq_add_neg, sub_eq_zero, eq, Ne.symm]
  rw [functionValue_forward_guarded (· + d) (fun x => h ≠ x) (fun x => (step x).trans (by split_ifs <;> rfl)) source]
  apply congrArg some
  funext x
  have iter (n : ℕ) : (· + d : ℝ → ℝ)^[n] x = realRay d x n := by
    induction n with
    | zero => simp [realRay]
    | succ n ih => rw [Function.iterate_succ_apply', ih]; simp [realRay, Nat.cast_succ, add_mul, add_assoc]
  simp_rw [iter]
  by_cases hz : d = 0
  · subst d
    by_cases eq : x=h <;> simp [avoidsPuncture, awayFromAtom, Binding.conditionalValue, Value.nonzero, Binding.guardValue,
      Value.add, Value.mul, realRay, ← sub_eq_add_neg, sub_eq_zero, eq, Ne.symm]
  · simp [avoidsPuncture, Value.nonzero, Value.inv, hz, Binding.conditionalValue, Binding.guardValue,
      ← avoids_ray x h d hz]

/-- The two source reductions certify the recognizer's proposed excluded
point and translation against the user's actual partial state update. -/
theorem reduce_forward_puncture {b : Binding.Ty}
    (src : Binding.Expr (.arrow (.scalar .real) (.distribution b) :: Γ) (.arrow (.scalar .real) (.distribution b)))
    (hole delta : Binding.Expr Γ (.scalar .real)) (step candidate : Binding.Expr (.scalar .real :: Γ) (.scalar .real))
    (normal : Binding.Expr Γ (.arrow (.scalar .real) (.scalar .real))) (out : Binding.Expr (.scalar .real :: Γ) (.distribution b))
    (checked : Binding.Reduction (.lam step) normal) (proposed : Binding.Reduction (.lam candidate) normal)
    (source : ∀ ξ (ρ : Binding.Env Γ) k, src.eval ξ (ρ.cons (some k)) = some (fun x => (step.eval ξ (ρ.cons (some x))).bind k))
    (form : ∀ ξ (ρ : Binding.Env Γ) x, candidate.eval ξ (ρ.cons (some x)) = puncturedStep (hole.eval ξ ρ) (delta.eval ξ ρ) x)
    (result : ∀ ξ (ρ : Binding.Env Γ) x, out.eval ξ (ρ.cons (some x)) = Binding.guardValue
      (avoidsPuncture (hole.eval ξ ρ) (delta.eval ξ ρ) (some x)) zeroValue) :
    Binding.Reduction (.unary (a := .arrow (.arrow (.scalar .real) (.distribution b)) (.arrow (.scalar .real) (.distribution b)))
      (b := .arrow (.scalar .real) (.distribution b)) functionValue (.lam src)) (.lam out) := by
  apply reduceFunction src out functionValue (fun ξ ρ x => Binding.guardValue
    (avoidsPuncture (hole.eval ξ ρ) (delta.eval ξ ρ) (some x)) zeroValue) _ result
  intro ξ ρ
  apply functionValue_forward_puncture
  intro k
  rw [source]
  have same := Option.some.inj ((checked.sound ξ ρ).trans (proposed.sound ξ ρ).symm)
  exact congrArg some (funext fun x => congrArg (·.bind k) ((congrFun same x).trans (form ξ ρ x)))

end QSym.Distribution.Atomic
