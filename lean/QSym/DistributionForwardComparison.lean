import QSym.DistributionForwardStride

/-! Counter thresholds with captured, possibly missing endpoints. -/
noncomputable section
namespace QSym.Distribution.Atomic

/-- Exactly the states below the first returning counter advance when
`belowReturns` is false. The boundary itself may be missing. -/
theorem functionValue_forward_threshold (belowReturns : Bool) (cut : Option ℕ) (stride : ℕ)
    (allowed : (belowReturns || stride == 1) = true) (done : ℕ → Option (D α))
    {f : (ℕ → Option (D α)) → Option (ℕ → Option (D α))}
    (source : ∀ k, f k = some (fun x => returnChoice belowReturns (cut.map (fun c => decide (x < c))) (done x) (k (x+stride)))) :
    functionValue (some f) = some (fun x => returnChoice belowReturns (cut.map (fun c => decide (x < c)))
      (done x) (if belowReturns then zeroValue else cut.bind done)) := by
  cases cut with
  | none =>
    rw [functionValue_forward_return belowReturns (fun _ => none) done (fun x => some (x+stride))
      (fun _ h => nomatch h) source]
    cases belowReturns <;> rfl
  | some c =>
    cases belowReturns with
    | true =>
      apply functionValue_forward_return true (fun x => some (decide (x < c))) done (fun x => some (x+stride)) _ source
      intro x hx
      have ge : c ≤ x := by simpa using hx
      exact ⟨x+stride, rfl, by simp [Nat.not_lt.mpr (ge.trans (Nat.le_add_right _ _))]⟩
    | false =>
      have unit : stride = 1 := by simpa using allowed
      subst stride
      rw [functionValue_forward_cut false true c (fun x => some (decide (x < c))) done
        (fun _ h => by simp [h]) (by simp) (fun _ h => by simp [Nat.not_lt.mpr h.le]) source]
      apply congrArg some
      funext x
      by_cases less : x < c
      · simp [returnChoice, Binding.conditionalValue, less, less.le]
      · by_cases eq : x = c
        · subst x; simp [returnChoice, Binding.conditionalValue]
        · simp [returnChoice, Binding.conditionalValue, less, show ¬ x ≤ c by omega]

def counterComparison (variableLeft strict : Bool) (bound : Option ℕ) (x : ℕ) : Option Bool :=
  let cmp := if strict then Functions.ltN.apply else Functions.leN.apply
  if variableLeft then cmp (some x) bound else cmp bound (some x)

def comparisonCut (variableLeft strict : Bool) (bound : Option ℕ) : Option ℕ :=
  if variableLeft == strict then bound else Functions.addN.apply bound (some 1)

private theorem comparisonCut_eq (left strict : Bool) (bound : Option ℕ) :
    comparisonCut left strict bound = bound.map (fun n => if left == strict then n else n+1) := by
  cases left <;> cases strict <;> cases bound <;> simp [comparisonCut, Functions.addN, Function2.apply]

private theorem comparison_eval (left strict : Bool) (bound : Option ℕ) (x : ℕ) :
    counterComparison left strict bound x =
      let below := (comparisonCut left strict bound).map (fun c => decide (x < c))
      if left then below else Value.not below := by
  rw [comparisonCut_eq]
  cases bound <;> cases left <;> cases strict <;>
    simp [counterComparison, Functions.ltN, Functions.leN, Function2.apply, Value.not, Nat.lt_succ_iff] <;> rw [← decide_not] <;> simp

private theorem comparison_choice (onTrue left strict : Bool) (bound : Option ℕ) (x : ℕ) (d k : Option (D α)) :
    returnChoice onTrue (counterComparison left strict bound x) d k =
      returnChoice (onTrue == left) ((comparisonCut left strict bound).map (fun c => decide (x < c))) d k := by
  rw [comparison_eval]
  generalize (comparisonCut left strict bound).map (fun c => decide (x < c)) = test
  cases test with
  | none => cases onTrue <;> cases left <;> rfl
  | some b => cases b <;> cases onTrue <;> cases left <;> rfl

theorem functionValue_forward_comparison (onTrue left strict : Bool) (bound : Option ℕ) (stride : ℕ)
    (allowed : ((onTrue == left) || stride == 1) = true) (done : ℕ → Option (D α))
    {f : (ℕ → Option (D α)) → Option (ℕ → Option (D α))}
    (source : ∀ k, f k = some (fun x => returnChoice onTrue (counterComparison left strict bound x) (done x) (k (x+stride)))) :
    functionValue (some f) = some (fun x => returnChoice onTrue (counterComparison left strict bound x)
      (done x) (if onTrue == left then zeroValue else (comparisonCut left strict bound).bind done)) := by
  simpa only [comparison_choice] using functionValue_forward_threshold (onTrue == left) (comparisonCut left strict bound) stride
    allowed done (f := f) (by intro k; simpa only [comparison_choice] using source k)

theorem reduce_forward_comparison {b : Binding.Ty} (onTrue left strict strideLeft : Bool) (stride : ℕ)
    (allowed : ((onTrue == left) || stride == 1) = true)
    (src : Binding.Expr (.arrow (.scalar .natural) (.distribution b) :: Γ) (.arrow (.scalar .natural) (.distribution b)))
    (bound : Binding.Expr Γ (.scalar .natural)) (test : Binding.Expr (.scalar .natural :: Γ) (.scalar .bool))
    (done replacement : Binding.Expr (.scalar .natural :: Γ) (.distribution b))
    (cmp : ∀ ξ (ρ : Binding.Env Γ) x, test.eval ξ (ρ.cons (some x)) = counterComparison left strict (bound.eval ξ ρ) x)
    (replaced : ∀ ξ (ρ : Binding.Env Γ) (x : ℕ), replacement.eval ξ (ρ.cons (some x)) =
      if onTrue == left then zeroValue else done.eval ξ (ρ.cons (comparisonCut left strict (bound.eval ξ ρ))))
    (source : ∀ ξ (ρ : Binding.Env Γ) k, src.eval ξ (ρ.cons (some k)) = some (fun x =>
      returnChoice onTrue (test.eval ξ (ρ.cons (some x))) (done.eval ξ (ρ.cons (some x))) ((shiftInput strideLeft stride x).bind k))) :
    Binding.Reduction (.unary (a := .arrow (.arrow (.scalar .natural) (.distribution b)) (.arrow (.scalar .natural) (.distribution b)))
      (b := .arrow (.scalar .natural) (.distribution b)) functionValue (.lam src))
      (.lam (if onTrue then .conditional test done replacement else .conditional test replacement done)) := by
  apply reduceFunction src _ functionValue (fun ξ ρ x => returnChoice onTrue (test.eval ξ (ρ.cons (some x)))
    (done.eval ξ (ρ.cons (some x))) (replacement.eval ξ (ρ.cons (some x))))
  · intro ξ ρ
    have model := functionValue_forward_comparison onTrue left strict (bound.eval ξ ρ) stride allowed
      (fun x => done.eval ξ (ρ.cons (some x))) (f := fun k => src.eval ξ (ρ.cons (some k)))
      (fun k => by simpa only [cmp, shiftInput_add, Option.some_bind] using source ξ ρ k)
    apply model.trans
    apply congrArg some
    funext x
    rw [cmp, replaced, comparisonCut_eq]
    cases hb : bound.eval ξ ρ with
    | none =>
      cases onTrue <;> cases left <;> cases strict <;>
        simp [counterComparison, returnChoice, Binding.conditionalValue, Functions.ltN, Functions.leN, Function2.apply]
    | some n => rfl
  · intro ξ ρ x
    cases onTrue <;> rfl

theorem reduce_forward_stride_comparison {b : Binding.Ty} (onTrue left strict strideLeft : Bool)
    (forwardsBelow : (onTrue == left) = false) (stride : ℕ) (pos : 0 < stride)
    (src : Binding.Expr (.arrow (.scalar .natural) (.distribution b) :: Γ) (.arrow (.scalar .natural) (.distribution b)))
    (bound : Binding.Expr Γ (.scalar .natural)) (test : Binding.Expr (.scalar .natural :: Γ) (.scalar .bool))
    (done replacement : Binding.Expr (.scalar .natural :: Γ) (.distribution b))
    (cmp : ∀ ξ (ρ : Binding.Env Γ) x, test.eval ξ (ρ.cons (some x)) = counterComparison left strict (bound.eval ξ ρ) x)
    (replaced : ∀ ξ (ρ : Binding.Env Γ) (x : ℕ), replacement.eval ξ (ρ.cons (some x)) =
      done.eval ξ (ρ.cons (crossingInput (comparisonCut left strict (bound.eval ξ ρ)) stride x)))
    (source : ∀ ξ (ρ : Binding.Env Γ) k, src.eval ξ (ρ.cons (some k)) = some (fun x =>
      returnChoice onTrue (test.eval ξ (ρ.cons (some x))) (done.eval ξ (ρ.cons (some x))) ((shiftInput strideLeft stride x).bind k))) :
    Binding.Reduction (.unary (a := .arrow (.arrow (.scalar .natural) (.distribution b)) (.arrow (.scalar .natural) (.distribution b)))
      (b := .arrow (.scalar .natural) (.distribution b)) functionValue (.lam src))
      (.lam (if onTrue then .conditional test done replacement else .conditional test replacement done)) := by
  apply reduceFunction src _ functionValue (fun ξ ρ x => returnChoice onTrue (test.eval ξ (ρ.cons (some x)))
    (done.eval ξ (ρ.cons (some x))) (replacement.eval ξ (ρ.cons (some x))))
  · intro ξ ρ
    simp only [cmp, comparison_choice, forwardsBelow]
    apply functionValue_forward_strided_threshold _ stride pos
    · intro x y h
      rw [replaced, h]
    · intro k
      simpa only [cmp, comparison_choice, forwardsBelow, shiftInput_add, Option.some_bind] using source ξ ρ k
  · intro ξ ρ x
    cases onTrue <;> rfl

end QSym.Distribution.Atomic
