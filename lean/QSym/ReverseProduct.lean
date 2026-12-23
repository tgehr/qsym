import QSym.RowProduct
import QSym.DistributionMixture

noncomputable section
namespace QSym.Distribution.IndependentProduct

/-! A countdown that appends an independent value to a recursively
generated prefix. Only reachable rows of the step kernel are constrained. -/
variable {α β γ : Type}

theorem tree_snoc (n : ℕ) (q p : ℝ) (a b : α) (v : List α → β)
    (k : β → Option (D β))
    (draw : ∀ xs : List α, xs.length = n →
      k (v xs) = some (.add (.scale q (.dirac (v (xs ++ [a]))))
                            (.scale p (.dirac (v (xs ++ [b]))))))
    (r : ℕ) (xs : List α) (len : xs.length + r = n) :
    bind (tree q p a b v r xs) k = some (tree q p a b v (r+1) xs) := by
  induction r generalizing xs with
  | zero => exact draw xs len
  | succ r ih =>
    simp only [tree, bind]
    rw [ih (xs ++ [a]) (by simp; omega), ih (xs ++ [b]) (by simp; omega)]
    rfl

def SnocStep (F : BinaryWalk.Body ℕ β) (q p : ℝ) (a b : α) (v : List α → β)
    (i : ℕ) : Prop :=
  ∃ k : β → Option (D β),
    (∀ g, (F g).bind (· (i+1)) = bindValue (g i) (some k)) ∧
    ∀ xs : List α, xs.length = i →
      k (v xs) = some (.add (.scale q (.dirac (v (xs ++ [a]))))
                            (.scale p (.dirac (v (xs ++ [b])))))

theorem snoc_iterate (q p : ℝ) (a b : α) (v : List α → β) {F : BinaryWalk.Body ℕ β}
    (start : ∀ g, (F g).bind (· 0) = some (.dirac (v [])))
    (step : ∀ i, SnocStep F q p a b v i)
    (n j : ℕ) (hj : n < j) :
    Recursion.iterate F j n = some (tree q p a b v n []) := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => omega
    | succ j => exact start _
  | succ n ih =>
    cases j with
    | zero => omega
    | succ j =>
      obtain ⟨k, unfoldAt, draw⟩ := step n
      simp only [Recursion.iterate]
      rw [unfoldAt, ih j (by omega)]
      exact tree_snoc n q p a b v k draw n [] (by simp)

section
variable (n : ℕ) (q p : ℝ) (a b : α) (v : List α → D β) (w : List α → γ)
    {F : BinaryWalk.Body ℕ (D β)} {k : D β → Option (D (D γ))}
    (sum : q+p=1)
    (start : ∀ g, (F g).bind (· 0) = some (.dirac (v [])))
    (step : ∀ i, SnocStep F q p a b v i)
    (applied : ∀ xs : List α, xs.length = n → k (v xs) = some (.dirac (.dirac (w xs))))

include start step in
theorem countdown_source :
    ((Atomic.functionValue (some F)).bind (fun f => (some n).bind f)) =
      some (tree q p a b v n []) := by
  change (Recursion.settle (fun j => Recursion.iterate F j n)).orElse
    (fun _ => Atomic.kernelValueAt (fun h y => (F h).bind (· y)) n) = _
  rw [Recursion.settle_eq_some (n+1) (snoc_iterate q p a b v start step n)]
  rfl

#qsym_check_axioms countdown_source

include start step applied in
theorem countdown_eq :
    bindValue ((Atomic.functionValue (some F)).bind (fun f => (some n).bind f)) (some k) =
      some (tree q p a b (fun ys => Presentation.dirac (w ys)) n []) := by
  rw [countdown_source n q p a b v start step]
  exact tree_bind n q p a b v (fun ys => Presentation.dirac (w ys)) k applied n [] (by simp)

include start step applied in
theorem countdown_raw :
    TotalEq (bindValue ((Atomic.functionValue (some F)).bind (fun f => (some n).bind f)) (some k))
      (withFailure (product n q p a b w) 0) := by
  rw [countdown_eq n q p a b v w start step applied]
  exact mark_eq n q p a b w

include sum start step applied in
theorem countdown :
    Normalized (bindValue ((Atomic.functionValue (some F)).bind (fun f => (some n).bind f)) (some k))
      (withFailure (product n q p a b w) 0) := by
  apply BinaryWalk.normalize (countdown_raw n q p a b v w start step applied)
  rw [countdown_eq n q p a b v w start step applied]
  exact tree_mass q p a b _ sum n []
end

#qsym_check_axioms countdown_raw
#qsym_check_axioms countdown

/-- Replay the countdown using the exact kernels after simplification.
The two administrative binds are composed before testing the append. -/
macro "qsym_countdown_source_steps" : tactic =>
  `(tactic| (
    · intro g
      simp [Functions.nonzeroZ, Function1.apply, Value.not, Binding.conditionalValue,
        Functions.addZ, Functions.castNZ, Functions.mulZ, Function2.apply, Value.add, Value.mul,
        BinaryWalk.point_bind, Value.nonzero, massValue, integrate, row, Tensor.pairValue,
        Tensor.consValue, Tensor.nilValue]
    · intro i
      refine ⟨_, by
        intro g
        simp [Functions.nonzeroZ, Function1.apply, Value.not, Binding.conditionalValue,
          Functions.addZ, Functions.castNZ, Functions.mulZ, Function2.apply, Value.add, Value.mul,
          Functions.subN, Binding.definedValue, Binding.guardValue]
        rw [bindValue_assoc, bindValue_assoc], ?_⟩
      intro xs h
      simp [row, BinaryWalk.point_bind, Value.nonzero, massValue, integrate, Binding.conditionalValue,
        Value.not, Functions.addN, Functions.subN, Functions.ltN, Functions.leN, Functions.nonzeroN,
        Function1.apply, Function2.apply, Tensor.getValue, Tensor.pairValue, Tensor.consValue,
        Tensor.nilValue, appendLookup, appendReduced, bind_addValue, bind_scaleValue]
      try rfl
  ))

macro "qsym_countdown_steps " n:term:max q:term:max p:term:max w:term:max : tactic =>
  `(tactic| (
    qsym_loop_evaluate
    first
    | refine countdown_raw $n $q $p false true (fun xs => .dirac (row xs)) $w ?_ ?_ ?_
    | refine countdown $n $q $p false true (fun xs => .dirac (row xs)) $w (by norm_num) ?_ ?_ ?_
    qsym_countdown_source_steps
  ))

macro "qsym_countdown_row " n:term:max q:term:max p:term:max w:term:max : tactic =>
  `(tactic| (
    qsym_countdown_steps $n $q $p $w
    qsym_row_projection
  ))

macro "qsym_recursive_product " n:term:max q:term:max p:term:max : tactic =>
  `(tactic| qsym_countdown_row $n $q $p row)

macro "qsym_recursive_fields " n:term:max q:term:max p:term:max : tactic =>
  `(tactic| qsym_countdown_row $n $q $p (fields $n))

end QSym.Distribution.IndependentProduct
