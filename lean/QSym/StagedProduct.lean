import QSym.RowProduct
import QSym.DistributionRankedInspection

/-!
A finite recursion can carry a preallocated output as well as a growing prefix.
Only the transition on reachable states matters. The state representation,
choice of seed and behavior on an out-of-range state are immaterial.
-/
noncomputable section
namespace QSym.Distribution.IndependentProduct

variable {S α β : Type}

theorem staged (n : ℕ) (q p : ℝ) (a b : α) (σ : List α → S) (v : List α → β)
    (seed : S → Option (D β)) (step : (S → Option (D β)) → S → Option (D β))
    (finish : ∀ g (xs : List α), xs.length = n → step g (σ xs) = some (.dirac (v xs)))
    (advance : ∀ g (xs : List α), xs.length < n → step g (σ xs) =
      addValue (scaleValue (some q) (g (σ (xs ++ [a]))))
               (scaleValue (some p) (g (σ (xs ++ [b]))))) :
    step^[n+1] seed (σ []) = product n q p a b v := by
  have aux (k : ℕ) (xs : List α) (h : xs.length + k = n) :
      step^[k+1] seed (σ xs) = some (tree q p a b v k xs) := by
    induction k generalizing xs with
    | zero => exact finish seed xs h
    | succ k ih =>
      rw [Function.iterate_succ_apply', advance _ _ (by omega), ih _ (by simp; omega),
          ih _ (by simp; omega)]
      rfl
  exact (aux n [] (by simp)).trans (product_eq n q p a b v).symm

/-- Resolve the finite callback iterator without unfolding the body. -/
theorem callback (step : S → S) (seed : S) :
    Recursion.fixedValue (some fun prev => some fun i =>
      Binding.conditionalValue (Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply (some i))))
        (Option.map Presentation.dirac (some seed))
        (bindValue ((Functions.subN.apply (some i) (some 1)).bind prev)
          (some fun x => Option.map Presentation.dirac (some (step x))))) =
    some (fun n => some (.dirac (step^[n] seed))) := by
  rw [← Atomic.stage_fixed step seed]
  congr 2
  funext prev
  congr 1
  funext i
  cases i with
  | zero => simp [Atomic.stageStep, Value.not, Functions.nonzeroZ, Functions.castNZ, Function1.apply, Binding.conditionalValue]
  | succ i =>
    simp [Atomic.stageStep, Value.not, Functions.nonzeroZ, Functions.castNZ, Functions.subN,
      Function1.apply, Function2.apply, Binding.conditionalValue]
    omega

theorem staged_bind (n : ℕ) (q p : ℝ) (a b : α) (σ : List α → S) (v : List α → β)
    {seed : S → Option (D β)} {step : (S → Option (D β)) → S → Option (D β)}
    (finish : ∀ g (xs : List α), xs.length = n → step g (σ xs) = some (.dirac (v xs)))
    (advance : ∀ g (xs : List α), xs.length < n → step g (σ xs) =
      addValue (scaleValue (some q) (g (σ (xs ++ [a]))))
               (scaleValue (some p) (g (σ (xs ++ [b]))))) :
    bindValue (step^[n+1] seed (σ [])) (some fun x => some (.dirac x)) = product n q p a b v := by
  rw [staged n q p a b σ v seed step finish advance, product_eq]
  exact tree_bind n q p a b v v _ (by intros; rfl) _ [] (by simp)

abbrev Buffer := ℕ × (Fin 1 → Row)
def buffer (n : ℕ) (xs : List Bool) : Buffer :=
  (xs.length, Fin.cases (motive := fun _ : Fin 1 => Row) (n, (row xs).2) Fin.elim0)

theorem applyStage (k : S → Option (D β)) (arg : Option S) :
    bindValue (some (.dirac k)) (some fun f => arg.bind f) = arg.bind k := rfl

theorem applyStageAt (k : S → Option (D β)) (arg : S) :
    bindValue (some (.dirac k)) (some fun f => f arg) = k arg := rfl

theorem mapSome (f : α → β) (x : α) : Option.map f (some x) = some (f x) := rfl

theorem stagedAnd (p q : Bool) : Value.and (some p) (some q) = some (p && q) := by
  cases p <;> rfl

theorem put (n : ℕ) (xs : List Bool) (h : xs.length < n) (v : Bool) (i : ℕ) :
    (if i < n then Value.or
      (some (decide (i = xs.length) && v))
      (Value.and (some !decide (i = xs.length)) xs[i]?)
    else none) = (xs ++ [v])[i]? := by
  by_cases hi : i < n
  · rcases lt_trichotomy i xs.length with h'|h'|h'
    · simp [hi, ne_of_lt h', List.getElem?_append_left h', Value.and, Value.or]
    · subst i
      cases v <;> simp [hi, List.getElem?_append, Value.and, Value.or]
    · simp [hi, ne_of_gt h', List.getElem?_eq_none (Nat.le_of_lt h'),
        List.getElem?_eq_none (show (xs ++ [v]).length ≤ i by simp; omega), Value.and, Value.or]
  · simp [hi, List.getElem?_eq_none (show (xs ++ [v]).length ≤ i by simp; omega)]

theorem normalized_staged (n : ℕ) (q p : ℝ) (a b : α) (v : List α → β)
    {d : Option (D β)} (sum : q+p = 1) (h : d = product n q p a b v) :
    Normalized d (product n q p a b v) := by
  rw [h, product_eq]
  exact BinaryWalk.normalize (fun _ => rfl) (tree_mass q p a b v sum n [])

theorem raw_staged (n : ℕ) (q p : ℝ) (a b : α) (v : List α → β)
    {d : Option (D β)} (h : d = product n q p a b v) :
    TotalEq d (product n q p a b v) := by rw [h]; intro; rfl

#qsym_check_axioms staged_bind
#qsym_check_axioms normalized_staged
#qsym_check_axioms raw_staged
#qsym_check_axioms callback
#qsym_check_axioms put

/-- Resolve the common callback iterator before checking a row step.
The checked variant keeps the sampled value inside a success marker. -/
macro "qsym_stage_open" : tactic => `(tactic| (
  simp only [Option.map_some, Option.some_bind, Tensor.pairValue, consSome, Tensor.nilValue]
  rw [callback]
  simp only [Option.some_bind, mapSome, consSome, applyStage, applyStageAt]
))

theorem two_bind (a b : α) (q p : ℝ) (k : α → Option (D β)) :
    bindValue (addValue (scaleValue (some q) (some (.dirac a)))
                       (scaleValue (some p) (some (.dirac b)))) (some k) =
      addValue (scaleValue (some q) (k a)) (scaleValue (some p) (k b)) := rfl

macro "qsym_stage_steps" : tactic => `(tactic| (
  all_goals
    intro g xs h
    norm_num [buffer, row, consSome, Tensor.getValue, Tensor.nilValue, Tensor.pairValue,
      Value.mask, Function1.apply, Function2.apply, Functions.floorN, Functions.castNZ,
      Functions.castZQ, Functions.castQR, Functions.maxR, Functions.addZ, Functions.mulZ,
      Functions.ltN, Functions.addN, Functions.mulN, Binding.conditionalValue, Value.not,
      Functions.nonzeroZ, h, max_eq_right, Nat.cast_nonneg]
    all_goals simp [add_neg_eq_zero, stagedAnd, put _ _ h, two_bind, massValue, integrate,
        Value.nonzero, Value.not, Binding.conditionalValue, BinaryWalk.point_bind] <;> rfl
))

macro "qsym_staged_product " n:term:max q:term:max p:term:max : tactic => `(tactic| (
  qsym_loop_evaluate
  first
  | refine normalized_staged $n $q $p false true row (by norm_num) ?_
  | refine raw_staged $n $q $p false true row ?_
  qsym_stage_open
  refine staged_bind $n $q $p false true (buffer $n) row ?_ ?_
  qsym_stage_steps
))

end QSym.Distribution.IndependentProduct
