import QSym.IndependentProduct
import Mathlib.Data.Matrix.Mul

/-! Images of independent products under finite-state observations.

Rows represent current states, columns next states. A single transition can
receive weight from both symbols. Raising the transition matrix to a symbolic
power avoids constructing any of the exponentially many input words. -/
noncomputable section
namespace QSym.Distribution.Automaton
open IndependentProduct

variable {S : Type} [Fintype S] [DecidableEq S]

def matrix (q p : ℝ) (step : S → Bool → S) : Matrix S S ℝ :=
  Matrix.of fun i j =>
    (if step i false = j then q else 0) + (if step i true = j then p else 0)

def score (n : ℕ) (q p : ℝ) (step : S → Bool → S) (t : S → ℝ) (s : S) : ℝ :=
  ((matrix q p step)^n).mulVec t s

def probability (n : ℕ) (q p : ℝ) (step : S → Bool → S) (accept : S → Bool) (s : S) : ℝ :=
  score n q p step (fun j => if accept j then 1 else 0) s

theorem mulVec_step (q p : ℝ) (step : S → Bool → S) (t : S → ℝ) (s : S) :
    (matrix q p step).mulVec t s = q * t (step s false) + p * t (step s true) := by
  simp [matrix, Matrix.mulVec, dotProduct, add_mul, ite_mul, Finset.sum_add_distrib]

theorem score_zero (q p : ℝ) (step : S → Bool → S) (t : S → ℝ) (s : S) :
    score 0 q p step t s = t s := by
  simp [score]

theorem score_succ (n : ℕ) (q p : ℝ) (step : S → Bool → S) (t : S → ℝ) (s : S) :
    score (n+1) q p step t s =
      q * score n q p step t (step s false) + p * score n q p step t (step s true) := by
  rw [score, pow_succ', ← Matrix.mulVec_mulVec, mulVec_step]
  rfl

variable {β : Type}

private theorem tree_score (q p : ℝ) (step : S → Bool → S) (finish : S → β) (s : S)
    (t : β → ℝ) (n : ℕ) (xs : List Bool) :
    integrate (tree q p false true (fun ys => finish (ys.foldl step s)) n xs)
      (fun y => some (t y)) =
    some (score n q p step (fun j => t (finish j)) (xs.foldl step s)) := by
  induction n generalizing xs with
  | zero => simp [tree, integrate, score_zero]
  | succ n ih =>
    simp [tree, integrate, ih, List.foldl_append, score_succ, Value.add, Value.mul]

/-- No positivity or normalization assumption is needed for a total test. -/
theorem product_score (n : ℕ) (q p : ℝ) (step : S → Bool → S) (finish : S → β) (s : S)
    (t : β → ℝ) :
    (product n q p false true (fun xs => finish (xs.foldl step s))).bind
      (fun d => integrate d (fun y => some (t y))) =
    some (score n q p step (fun j => t (finish j)) s) := by
  rw [product_eq]
  exact tree_score q p step finish s t n []

private theorem boolean_score (n : ℕ) (q p : ℝ) (step : S → Bool → S)
    (accept : S → Bool) (s : S) (t : Bool → ℝ) :
    score n q p step (fun j => t (accept j)) s =
      ((q+p)^n - probability n q p step accept s) * t false +
        probability n q p step accept s * t true := by
  unfold probability
  induction n generalizing s with
  | zero => cases h : accept s <;> simp [score_zero, h]
  | succ n ih =>
    rw [score_succ, score_succ, ih, ih, pow_succ]
    ring

theorem law (n : ℕ) (q p : ℝ) (step : S → Bool → S) (accept : S → Bool) (s : S)
    (sum : q+p = 1) :
    TotalEq (product n q p false true (fun xs => accept (xs.foldl step s)))
      (some (two (1 - probability n q p step accept s) (probability n q p step accept s)
        false true)) := by
  intro t
  rw [product_score, boolean_score, sum, one_pow]
  rfl

#qsym_check_axioms product_score
#qsym_check_axioms law

/-! Substring certificates. The finite checker needs one representative
history per state. Two histories are interchangeable before acceptance if
exactly the same proper prefixes of the pattern occur as suffixes. In a
prefix automaton, state i can use the first i letters as its history. -/

def contains (word xs : List Bool) : Bool := decide (word <:+: xs)

abbrev Matches (word xs ys : List Bool) : Prop :=
  ∀ i : Fin word.length, word.take i.val <:+ xs ↔ word.take i.val <:+ ys

abbrev Correct (step : S → Bool → S) (accept : S → Bool) (s : S)
    (word : List Bool) (repr : S → List Bool) : Prop :=
  (accept s = true ↔ word = []) ∧ Matches word [] (repr s) ∧
  ∀ j b, (accept (step j b) = true ↔ accept j = true ∨ word <:+ (repr j ++ [b])) ∧
    (accept (step j b) = false → Matches word (repr j ++ [b]) (repr (step j b)))

private theorem suffix_snoc (ws xs : List Bool) (a b : Bool) :
    ws ++ [a] <:+ xs ++ [b] ↔ ws <:+ xs ∧ a = b := by
  constructor
  · rintro ⟨l, h⟩
    rw [← List.append_assoc] at h
    obtain ⟨h₁, h₂⟩ := List.append_inj' h rfl
    exact ⟨⟨l, h₁⟩, (List.cons.inj h₂).1⟩
  · rintro ⟨⟨l, h⟩, rfl⟩
    exact ⟨l, by rw [← List.append_assoc, h]⟩

private theorem infix_snoc (word xs : List Bool) (b : Bool) :
    word <:+: xs ++ [b] ↔ word <:+: xs ∨ word <:+ xs ++ [b] := by
  constructor
  · rintro ⟨l, r, h⟩
    induction r using List.reverseRecOn with
    | nil => exact Or.inr ⟨l, by simpa using h⟩
    | append_singleton r c _ =>
      rw [← List.append_assoc] at h
      exact Or.inl ⟨l, r, List.append_inj_left' h rfl⟩
  · rintro (⟨l, r, h⟩ | h)
    · exact ⟨l, r ++ [b], by rw [← List.append_assoc, h]⟩
    · exact h.isInfix

/-- Appending one letter takes agreement on proper prefixes to agreement
on all prefixes, including the full pattern. -/
private theorem advance {word xs ys : List Bool} (h : Matches word xs ys)
    (b : Bool) (i : ℕ) (hi : i ≤ word.length) :
    word.take i <:+ xs ++ [b] ↔ word.take i <:+ ys ++ [b] := by
  cases i with
  | zero => simp
  | succ k =>
    rw [List.take_succ_eq_append_getElem hi, suffix_snoc, suffix_snoc]
    exact and_congr_left' (h ⟨k, hi⟩)

omit [Fintype S] [DecidableEq S] in
theorem correct_contains (step : S → Bool → S) (accept : S → Bool) (s : S)
    (word : List Bool) (repr : S → List Bool) (h : Correct step accept s word repr)
    (xs : List Bool) : accept (xs.foldl step s) = contains word xs := by
  have inv : (accept (xs.foldl step s) = true ↔ word <:+: xs) ∧
      (accept (xs.foldl step s) = false → Matches word xs (repr (xs.foldl step s))) := by
    induction xs using List.reverseRecOn with
    | nil => exact ⟨h.1.trans List.infix_nil.symm, fun _ => h.2.1⟩
    | append_singleton xs b ih =>
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨acc, next⟩ := h.2.2 (xs.foldl step s) b
      rw [infix_snoc, ← ih.1]
      cases old : accept (xs.foldl step s) with
      | true =>
        have done := acc.mpr (Or.inl old)
        simp [done]
      | false =>
        have hs := advance (ih.2 old) b
        have whole := hs word.length le_rfl
        rw [List.take_length] at whole
        rw [old, ← whole] at acc
        exact ⟨acc, fun no i => (hs i.val i.isLt.le).trans (next no i)⟩
  rw [Bool.eq_iff_iff, contains, decide_eq_true_eq]
  exact inv.1

theorem substring_law (n : ℕ) (q p : ℝ) (step : S → Bool → S) (accept : S → Bool) (s : S)
    (word : List Bool) (repr : S → List Bool) (sum : q+p = 1)
    (h : Correct step accept s word repr) :
    TotalEq (product n q p false true (contains word))
      (some (two (1 - probability n q p step accept s) (probability n q p step accept s)
        false true)) := by
  rw [← funext (correct_contains step accept s word repr h)]
  exact law n q p step accept s sum

#qsym_check_axioms correct_contains
#qsym_check_axioms substring_law

end QSym.Distribution.Automaton
