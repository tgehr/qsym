import QSym.DistributionForwardEquality

/-! Descending counters return at an exact reachable point. If they skip it,
strict natural subtraction eventually fails. -/
noncomputable section
namespace QSym.Distribution.Atomic
open scoped Classical

private theorem reaches_decrement {cut stride x : ℕ} (away : x ≠ cut) :
    ReachesPoint x stride cut ↔ stride ≤ x ∧ ReachesPoint (x-stride) stride cut := by
  constructor
  · rintro ⟨i, land⟩
    cases i with
    | zero => simp at land; exact (away land.symm).elim
    | succ i =>
      rw [Nat.succ_mul] at land
      exact ⟨by omega, i, by omega⟩
  · rintro ⟨le, i, land⟩
    exact ⟨i+1, by rw [Nat.succ_mul]; omega⟩

def downInput (cut : Option ℕ) (stride x : ℕ) : Option Bool :=
  let gap := Functions.subN.apply (some x) cut
  let rounded := Functions.mulN.apply (Functions.divN.apply gap (some stride)) (some stride)
  Value.and (Functions.leN.apply cut (some x)) (Functions.leN.apply gap rounded)

theorem downInput_eq (cut stride x : ℕ) (pos : 0 < stride) :
    downInput (some cut) stride x = some (decide (ReachesPoint x stride cut)) :=
  pointInput_eq x stride cut pos

theorem down_unit_input (cut : Option ℕ) (x : ℕ) :
    Functions.leN.apply cut (some x) = downInput cut 1 x := by
  cases cut with
  | none => rfl
  | some c => exact point_unit_input (some x) c

theorem functionValue_descending_point (cut : Option ℕ) (stride : ℕ) (pos : 0 < stride)
    (done : Option ℕ → Option (D α))
    {f : (ℕ → Option (D α)) → Option (ℕ → Option (D α))}
    (source : ∀ k, f k = some (fun x => Binding.conditionalValue (counterDifferent cut x)
      ((Functions.subN.apply (some x) (some stride)).bind k) (done (some x)))) :
    functionValue (some f) = some (fun x => Binding.guardValue (downInput cut stride x) (done cut)) := by
  let next (x : ℕ) := Functions.subN.apply (some x) (some stride)
  obtain ⟨value, hv, row⟩ := functionValue_forward_equation false (counterDifferent cut) (fun x => done (some x)) next source
  rw [hv]
  apply congrArg some
  funext x
  cases cut with
  | none => exact row x
  | some c =>
    rw [downInput_eq c stride x pos]
    induction x using Nat.strong_induction_on with
    | h x ih =>
      rw [row x]
      by_cases atCut : x = c
      · subst x
        have hit : ReachesPoint c stride c := ⟨0, by simp⟩
        simp [counterDifferent, returnChoice, Binding.conditionalValue, Binding.guardValue, hit]
      · have forwards : counterDifferent (some c) x = some true := by simp [counterDifferent, atCut]
        rw [forwards]
        change (next x).bind value = Binding.guardValue (some (decide (ReachesPoint x stride c))) (done (some c))
        rw [reaches_decrement (stride := stride) atCut]
        by_cases le : stride ≤ x
        · have nx : next x = some (x-stride) := by simp [next, Functions.subN, Function2.apply, le]
          rw [nx, Option.some_bind, ih (x-stride) (by omega)]
          simp [le]
        · have nx : next x = none := by simp [next, Functions.subN, Function2.apply, le]
          simp [nx, le, Binding.guardValue]

theorem reduce_descending_equality {b : Binding.Ty} (stride : ℕ) (pos : 0 < stride)
    (src : Binding.Expr (.arrow (.scalar .natural) (.distribution b) :: Γ) (.arrow (.scalar .natural) (.distribution b)))
    (cut : Binding.Expr Γ (.scalar .natural)) (reach : Binding.Expr (.scalar .natural :: Γ) (.scalar .bool))
    (done sample : Binding.Expr (.scalar .natural :: Γ) (.distribution b))
    (reached : ∀ ξ (ρ : Binding.Env Γ) (x : ℕ), reach.eval ξ (ρ.cons (some x)) = downInput (cut.eval ξ ρ) stride x)
    (sampled : ∀ ξ (ρ : Binding.Env Γ) (x : ℕ), sample.eval ξ (ρ.cons (some x)) = done.eval ξ (ρ.cons (cut.eval ξ ρ)))
    (source : ∀ ξ (ρ : Binding.Env Γ) k, src.eval ξ (ρ.cons (some k)) = some (fun x =>
      Binding.conditionalValue (counterDifferent (cut.eval ξ ρ) x) ((Functions.subN.apply (some x) (some stride)).bind k)
        (done.eval ξ (ρ.cons (some x))))) :
    Binding.Reduction (.unary (a := .arrow (.arrow (.scalar .natural) (.distribution b)) (.arrow (.scalar .natural) (.distribution b)))
      (b := .arrow (.scalar .natural) (.distribution b)) functionValue (.lam src))
      (.lam (.guard reach sample)) := by
  apply reduceFunction src _ functionValue (fun ξ ρ x => Binding.guardValue (downInput (cut.eval ξ ρ) stride x)
    (done.eval ξ (ρ.cons (cut.eval ξ ρ))))
  · intro ξ ρ
    exact functionValue_descending_point (cut.eval ξ ρ) stride pos (fun arg => done.eval ξ (ρ.cons arg)) (source ξ ρ)
  · intro ξ ρ x
    change Binding.guardValue _ _ = _
    rw [reached, sampled]

end QSym.Distribution.Atomic
