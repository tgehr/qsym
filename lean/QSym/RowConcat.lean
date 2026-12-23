import QSym.ReverseProduct
import QSym.StagedProduct

/-! Composition of independent products through a checked row concatenation.
The law of the second product is checked under the first binder. This allows
the final projection to use the sampled prefix without sharing any draws. -/
noncomputable section
namespace QSym.Distribution.IndependentProduct

variable {α β γ : Type}

/-- Sampling from a given prefix is sampling a fresh suffix and prepending
the prefix at the leaves. -/
theorem tree_prefix (q p : ℝ) (a b : α) (v : List α → β)
    (m : ℕ) (xs ys : List α) :
    tree q p a b (fun zs => v (xs ++ zs)) m ys = tree q p a b v m (xs ++ ys) := by
  induction m generalizing ys with
  | zero => rfl
  | succ m ih => simp only [tree, ih, List.append_assoc]

/-- A kernel that appends an independent suffix to every reachable prefix
is exactly a single product. The intermediate observation may be partial
at inputs outside the support of the left product. -/
theorem tree_append (n m : ℕ) (q p : ℝ) (a b : α) (v : List α → β)
    (w : List α → γ) (k : β → Option (D γ))
    (suffix : ∀ xs : List α, xs.length = n →
      k (v xs) = some (tree q p a b (fun ys => w (xs ++ ys)) m []))
    (r : ℕ) (xs : List α) (len : xs.length + r = n) :
    bind (tree q p a b v r xs) k = some (tree q p a b w (r+m) xs) := by
  induction r generalizing xs with
  | zero => simpa [tree_prefix] using suffix xs len
  | succ r ih =>
    rw [Nat.succ_add]
    simp only [tree, bind]
    rw [ih (xs ++ [a]) (by simp; omega), ih (xs ++ [b]) (by simp; omega)]
    rfl

#qsym_check_axioms tree_append

/-- A sampled row inside a checked computation is a point mass at a row.
Keep its presentation for further binds, including early-return scans. -/
abbrev sampled (n : ℕ) (q p : ℝ) (v : List Bool → β) :=
  some (tree q p false true (fun xs => Presentation.dirac (v xs)) n [])

section
variable (n m : ℕ) (q p : ℝ) {lhs : Option (D (D Row))}
    {k : D Row → Option (D (D Row))}

theorem append_rows
    (left : lhs = sampled n q p row)
    (right : ∀ xs : List Bool, xs.length = n →
       k (.dirac (row xs)) = sampled m q p (fun ys => row (xs ++ ys))) :
    bindValue lhs (some k) = sampled (n+m) q p row := by
  rw [left]
  exact tree_append n m q p false true (fun xs => .dirac (row xs))
    (fun ys => .dirac (row ys)) k right n [] (by simp)

variable (v : List Bool → β) {f : D Row → Option (D (D β))}
    (draw : lhs = sampled n q p row)
    (applied : ∀ xs : List Bool, xs.length = n →
       f (.dirac (row xs)) = some (.dirac (.dirac (v xs))))

include draw applied in
theorem image_rows :
    bindValue lhs (some f) = sampled n q p v := by
  rw [draw]
  exact tree_bind n q p false true (fun xs => .dirac (row xs))
    (fun ys => .dirac (v ys)) f applied n [] (by simp)

include draw applied in
theorem image_rows_raw :
    TotalEq (bindValue lhs (some f)) (withFailure (product n q p false true v) 0) := by
  rw [image_rows n q p v draw applied]
  exact mark_eq n q p false true v

variable (sum : q+p=1)
include sum draw applied in
theorem image_rows_normalized :
    Normalized (bindValue lhs (some f)) (withFailure (product n q p false true v) 0) := by
  apply BinaryWalk.normalize (image_rows_raw n q p v draw applied)
  rw [image_rows n q p v draw applied]
  exact tree_mass q p false true _ sum n []

end

#qsym_check_axioms append_rows
#qsym_check_axioms image_rows_raw
#qsym_check_axioms image_rows_normalized

theorem checked_point (x : α) (missing : Option (D β)) (f : α → Option (D β)) :
    Binding.conditionalValue (Value.not (Value.nonzero (massValue (some (.dirac x)))))
      missing (bindValue (some (.dirac x)) (some f)) = f x := by
  simp [massValue, integrate, Value.nonzero, Value.not, Binding.conditionalValue, BinaryWalk.point_bind]

/-- Storing a success marker around each coordinate leaves the independent
product intact under an arbitrary checked consumer. -/
theorem staged_rows (n : ℕ) (q p : ℝ)
    {seed : Buffer → Option (D (D Row))}
    {step : (Buffer → Option (D (D Row))) → Buffer → Option (D (D Row))}
    (finish : ∀ g (xs : List Bool), xs.length = n →
      step g (buffer n xs) = some (.dirac (.dirac (row xs))))
    (advance : ∀ g (xs : List Bool), xs.length < n → step g (buffer n xs) =
      addValue (scaleValue (some q) (g (buffer n (xs ++ [false]))))
               (scaleValue (some p) (g (buffer n (xs ++ [true]))))) :
    step^[n+1] seed (buffer n []) = sampled n q p row := by
  rw [staged n q p false true (buffer n) (fun xs => Presentation.dirac (row xs))
    seed step finish advance]
  exact product_eq _ _ _ _ _ _

#qsym_check_axioms staged_rows

macro "qsym_draw_leaf " n:term:max q:term:max p:term:max : tactic =>
  `(tactic| (
    first
    | (refine countdown_source $n $q $p false true (fun xs => .dirac (row xs)) ?_ ?_
       qsym_countdown_source_steps)
    | (refine forward_eq $n $q $p false true state row ?_ ?_
       · qsym_loop_transition
       · qsym_loop_transition)
    | (qsym_stage_open
       refine staged_rows $n $q $p ?_ ?_
       qsym_stage_steps)
  ))

/-- Each node is a checked bind of two freshly sampled rows. The
parenthesized expression for the combined length gives the split at
each node, without inspecting a generator's implementation. -/
syntax "qsym_draw_rows " term:max term:max term:max : tactic
macro_rules
  | `(tactic| qsym_draw_rows ($n + $m) $q $p) => `(tactic| (
    refine append_rows $n $m $q $p ?_ ?_
    · qsym_draw_rows $n $q $p
    · intro xs hx
      rw [checked_point]
      refine image_rows $m $q $p (fun ys => row (xs ++ ys)) ?_ ?_
      · qsym_draw_rows $m $q $p
      · intro ys hy
        simp [row, Tensor.getValue, consSome, Tensor.pairValue, Tensor.nilValue, massValue,
          integrate, Binding.conditionalValue, Value.nonzero, Value.not, BinaryWalk.point_bind,
          Functions.addN, Functions.subN, Functions.ltN, Functions.leN, Function1.apply, Function2.apply,
          Binding.guardValue, Binding.definedValue]
        funext j
        fin_cases j
        simp only [Fin.cases_zero]
        funext i
        change ℕ at i
        by_cases h : i < xs.length
        · simp [h, not_le.mpr h, show i < xs.length + ys.length by omega, List.getElem?_append_left h,
            Value.and, or_false]
        · have hi : xs.length ≤ i := by omega
          by_cases e : i < xs.length + ys.length
          · have he : i - xs.length < ys.length := by omega
            simp [h, hi, e, he, Value.and, Value.or, List.getElem?_append_right hi]
          · simp [e, List.getElem?_eq_none (show (xs ++ ys).length ≤ i by simp; omega)]
  ))

  | `(tactic| qsym_draw_rows $n $q $p) => `(tactic| qsym_draw_leaf $n $q $p)

/-- The remaining obligation is an arbitrary observation on a row of
the combined length, independent of the arrangement of the factors. -/
macro "qsym_rows_steps " n:term:max q:term:max p:term:max w:term:max : tactic =>
  `(tactic| (
    qsym_loop_evaluate
    first
    | refine image_rows $n $q $p $w ?_ ?_
    | refine image_rows_raw $n $q $p $w ?_ ?_
    | refine image_rows_normalized $n $q $p $w ?_ ?_ (by norm_num)
    · qsym_draw_rows $n $q $p
  ))

macro "qsym_rows_product " n:term:max q:term:max p:term:max : tactic =>
  `(tactic| (
    qsym_rows_steps $n $q $p row
    qsym_row_projection
  ))

macro "qsym_rows_fields " n:term:max q:term:max p:term:max : tactic =>
  `(tactic| (
    qsym_rows_steps $n $q $p (fields $n)
    qsym_row_projection
  ))

end QSym.Distribution.IndependentProduct
