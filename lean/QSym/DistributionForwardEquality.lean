import QSym.DistributionForwardPoint

/-! Returning at a captured point, including a missing point supplied by a partial function. -/
noncomputable section
namespace QSym.Distribution.Atomic

def counterDifferent (cut : Option ℕ) (x : ℕ) : Option Bool :=
  cut.map fun c => decide (x ≠ c)

/-- The scalar frontend tests natural equality by subtracting its operands in ℤ. -/
theorem point_difference (reverse : Bool) (cut : Option ℕ) (x : ℕ) :
    let a := Functions.castNZ.apply (some x)
    let b := Functions.castNZ.apply cut
    let diff (u v : Option ℤ) := Functions.addZ.apply u (Functions.mulZ.apply (some (-1)) v)
    Functions.nonzeroZ.apply (if reverse then diff b a else diff a b) = counterDifferent cut x := by
  cases cut <;> cases reverse <;>
    simp [counterDifferent, Functions.castNZ, Functions.mulZ, Functions.addZ, Functions.nonzeroZ, Function1.apply,
      Function2.apply, ← sub_eq_add_neg, sub_eq_zero, eq_comm]

/-- Closed integer literals may already contain the minus sign or retain their multiplication by −1. -/
theorem point_difference_literal (reverse product : Bool) (cut x : ℕ) :
    let a := Functions.castNZ.apply (some x)
    let c : Option ℤ := some (cut : ℤ)
    let neg := Functions.mulZ.apply (some (-1))
    let delta := if reverse then Functions.addZ.apply c (neg a)
      else Functions.addZ.apply a (if product then neg c else some (-(cut : ℤ)))
    Functions.nonzeroZ.apply delta = counterDifferent (some cut) x := by
  cases reverse <;> cases product <;> simp [counterDifferent, Functions.castNZ, Functions.mulZ,
    Functions.addZ, Functions.nonzeroZ, Function1.apply, Function2.apply, ← sub_eq_add_neg, sub_eq_zero, eq_comm]

theorem point_difference_zero (x : ℕ) :
    Functions.nonzeroZ.apply (Functions.castNZ.apply (some x)) = counterDifferent (some 0) x := by
  simp [counterDifferent, Functions.nonzeroZ, Functions.castNZ, Function1.apply]

theorem point_unit_input (cut : Option ℕ) (x : ℕ) :
    Functions.leN.apply (some x) cut = pointInput cut 1 x := by
  cases cut with
  | none => rfl
  | some c => rw [pointInput_eq _ _ _ (by decide)]; simp [reachesPoint_iff c 1 x (by decide), Functions.leN, Function2.apply]

theorem point_return_row (onTrue : Bool) {p q : Option Bool} (different : p = q) (done recur : Option β) :
    returnChoice onTrue (if onTrue then Value.not p else p) done recur = Binding.conditionalValue q recur done := by
  subst q
  cases p with
  | none => cases onTrue <;> rfl
  | some b => cases b <;> cases onTrue <;> rfl

theorem point_hole_row {p q : Option Bool} (different : p = q) (step : Option ι) (k : ι → Option β) :
    (Binding.guardValue p step).bind k = Binding.conditionalValue q (step.bind k) none := by
  subst q
  cases p with
  | none => rfl
  | some b => cases b <;> rfl

theorem functionValue_captured_point (cut : Option ℕ) (stride : ℕ) (pos : 0 < stride)
    (done : Option ℕ → Option (D α))
    {f : (ℕ → Option (D α)) → Option (ℕ → Option (D α))}
    (source : ∀ k, f k = some (fun x => Binding.conditionalValue (counterDifferent cut x) (k (x+stride)) (done (some x)))) :
    functionValue (some f) = some (fun x => Binding.conditionalValue (pointInput cut stride x) (done cut) zeroValue) := by
  cases cut with
  | none =>
    apply functionValue_forward_return false (fun _ => none) (fun x => done (some x)) (fun x => some (x+stride))
      (fun _ h => nomatch h)
    exact source
  | some c =>
    apply functionValue_forward_singleton c stride pos (fun x => done (some x))
    intro k
    rw [source]
    apply congrArg some
    funext x
    by_cases h : x = c <;> simp [counterDifferent, h, Binding.conditionalValue]

theorem reduce_forward_equality {b : Binding.Ty} (strideLeft : Bool) (stride : ℕ) (pos : 0 < stride)
    (src : Binding.Expr (.arrow (.scalar .natural) (.distribution b) :: Γ) (.arrow (.scalar .natural) (.distribution b)))
    (cut : Binding.Expr Γ (.scalar .natural)) (reach : Binding.Expr (.scalar .natural :: Γ) (.scalar .bool))
    (done sample : Binding.Expr (.scalar .natural :: Γ) (.distribution b))
    (reached : ∀ ξ (ρ : Binding.Env Γ) (x : ℕ), reach.eval ξ (ρ.cons (some x)) = pointInput (cut.eval ξ ρ) stride x)
    (sampled : ∀ ξ (ρ : Binding.Env Γ) (x : ℕ), sample.eval ξ (ρ.cons (some x)) = done.eval ξ (ρ.cons (cut.eval ξ ρ)))
    (source : ∀ ξ (ρ : Binding.Env Γ) k, src.eval ξ (ρ.cons (some k)) = some (fun x =>
      Binding.conditionalValue (counterDifferent (cut.eval ξ ρ) x) ((shiftInput strideLeft stride x).bind k) (done.eval ξ (ρ.cons (some x))))) :
    Binding.Reduction (.unary (a := .arrow (.arrow (.scalar .natural) (.distribution b)) (.arrow (.scalar .natural) (.distribution b)))
      (b := .arrow (.scalar .natural) (.distribution b)) functionValue (.lam src))
      (.lam (.conditional reach sample (.constant zeroValue))) := by
  apply reduceFunction src _ functionValue (fun ξ ρ x => Binding.conditionalValue (pointInput (cut.eval ξ ρ) stride x)
    (done.eval ξ (ρ.cons (cut.eval ξ ρ))) zeroValue)
  · intro ξ ρ
    apply functionValue_captured_point (cut.eval ξ ρ) stride pos (fun arg => done.eval ξ (ρ.cons arg))
    intro k
    simpa only [shiftInput_add, Option.some_bind] using source ξ ρ k
  · intro ξ ρ x
    change Binding.conditionalValue _ _ zeroValue = _
    rw [reached, sampled]

end QSym.Distribution.Atomic
