import QSym.AutomatonSearch
import QSym.RowConcat

/-! Weighted mixtures of marked two-point laws. In a search over two
independent words, conditioning on the needle yields one law per pattern.
Combining those laws never assumes that overlapping slice comparisons
are independent. The same equations apply to any two reported points. -/
noncomputable section
namespace QSym.Distribution.Automaton
open IndependentProduct

variable {α : Type} {a b : α} {q p : ℝ}
  {d x y : Option (D (D α))}

private theorem marked_two (a b : α) (q p : ℝ) (t : D α → ℝ) :
    (withFailure (some (two q p a b)) 0).bind (fun m => integrate m (fun v => some (t v))) =
      some (q * t (.dirac a) + p * t (.dirac b)) := by
  change some ((q * t (.dirac a) + p * t (.dirac b)) + 0 * t .zero) = _
  simp

/-- Normalize once after combining the components. Only the final reported
weights have to sum to one. -/
theorem normalize_two (unit : q + p = 1)
    (raw : TotalEq d (withFailure (some (two q p a b)) 0)) :
    Normalized d (withFailure (some (two q p a b)) 0) := by
  apply BinaryWalk.normalize raw
  rw [raw.mass]
  simpa [unit] using marked_two a b q p (fun _ => 1)

/-- Branch weights need not be positive or nonzero. Both branch proofs are
required even at zero weight, preserving strictness of partial evaluation. -/
theorem mix_two_raw (u v : ℝ) (qx px qy py : ℝ)
    (left : q = u * qx + v * qy) (right : p = u * px + v * py)
    (hx : TotalEq x (withFailure (some (two qx px a b)) 0))
    (hy : TotalEq y (withFailure (some (two qy py a b)) 0)) :
    TotalEq (addValue (scaleValue (some u) x) (scaleValue (some v) y))
      (withFailure (some (two q p a b)) 0) := by
  intro t
  rw [integrate_addValue, integrate_scaleValue, integrate_scaleValue, hx, hy,
    marked_two, marked_two, marked_two, left, right]
  simp only [Value.mul, Value.add, Option.some_bind, Option.some.injEq]
  ring

/-- Keep the two source expressions separate until their own observation
rules run. This also keeps the expression variables in the same environment. -/
theorem mix_two {Γ : List Binding.Ty} {τ : Binding.Ty} {ξ : Env} {ρ : Binding.Env Γ}
    {x y : Binding.Expr Γ (.distribution (.distribution τ))} {a b : τ.denote}
    (u v : ℚ) (qx px qy py : ℝ)
    (left : q = u * qx + v * qy) (right : p = u * px + v * py)
    (hx : TotalEq (x.evalDirect ξ ρ) (withFailure (some (two qx px a b)) 0))
    (hy : TotalEq (y.evalDirect ξ ρ) (withFailure (some (two qy py a b)) 0)) :
    TotalEq ((Readable.addD (Readable.scaleRatD u x) (Readable.scaleRatD v y)).evalDirect ξ ρ)
      (withFailure (some (two q p a b)) 0) :=
  mix_two_raw u v qx px qy py left right hx hy

/-- When the leaf reports use a symbolic probability and its complement,
propagate the complement algebraically. This avoids normalizing arithmetic
over large matrix powers at every internal node. -/
theorem normalize_complement
    (raw : TotalEq d (withFailure (some (two (1 - p) p a b)) 0)) :
    Normalized d (withFailure (some (two (1 - p) p a b)) 0) :=
  normalize_two (sub_add_cancel 1 p) raw

theorem mix_complement_raw (u v : ℝ) {px py : ℝ} (unit : u + v = 1)
    (hx : TotalEq x (withFailure (some (two (1 - px) px a b)) 0))
    (hy : TotalEq y (withFailure (some (two (1 - py) py a b)) 0)) :
    TotalEq (addValue (scaleValue (some u) x) (scaleValue (some v) y))
      (withFailure (some (two (1 - (u * px + v * py)) (u * px + v * py) a b)) 0) := by
  refine mix_two_raw u v (1 - px) px (1 - py) py ?_ rfl hx hy
  rw [mul_sub, mul_sub, mul_one, mul_one, sub_add_sub_comm, unit]

theorem mix_complement {Γ : List Binding.Ty} {τ : Binding.Ty} {ξ : Env} {ρ : Binding.Env Γ}
    {x y : Binding.Expr Γ (.distribution (.distribution τ))} {a b : τ.denote}
    (u v : ℚ) (s t : ℝ) {px py : ℝ} (weights : (u : ℝ) = s ∧ (v : ℝ) = t ∧ s + t = 1)
    (hx : TotalEq (x.evalDirect ξ ρ) (withFailure (some (two (1 - px) px a b)) 0))
    (hy : TotalEq (y.evalDirect ξ ρ) (withFailure (some (two (1 - py) py a b)) 0)) :
    TotalEq ((Readable.addD (Readable.scaleRatD u x) (Readable.scaleRatD v y)).evalDirect ξ ρ)
      (withFailure (some (two (1 - (s * px + t * py)) (s * px + t * py) a b)) 0) := by
  obtain ⟨rfl, rfl, unit⟩ := weights
  exact mix_complement_raw u v unit hx hy

#qsym_check_axioms normalize_complement
#qsym_check_axioms mix_complement_raw
#qsym_check_axioms mix_complement
#qsym_check_axioms normalize_two
#qsym_check_axioms mix_two_raw
#qsym_check_axioms mix_two

section
variable {β : Type}

/-- Distribute over a product by independently branching one index at a
time. The branch result can itself be a distribution, even a partial one. -/
def average (u v : ℝ) (G : List Bool → Option (D β)) : ℕ → List Bool → Option (D β)
  | 0, xs => G xs
  | r + 1, xs => addValue (scaleValue (some u) (average u v G r (xs ++ [false])))
                        (scaleValue (some v) (average u v G r (xs ++ [true])))

private theorem tree_average (m : ℕ) (u v : ℝ) (G : List Bool → Option (D β))
    {k : D Row → Option (D β)}
    (applied : ∀ xs, xs.length = m → TotalEq (k (.dirac (row xs))) (G xs))
    (r : ℕ) (xs : List Bool) (len : xs.length + r = m) :
    TotalEq (bind (tree u v false true (fun ys => Presentation.dirac (row ys)) r xs) k)
      (average u v G r xs) := by
  induction r generalizing xs with
  | zero => exact applied xs len
  | succ r ih =>
    intro t
    simp only [tree, bind, average, integrate_addValue, integrate_scaleValue,
      ih (xs ++ [false]) (by simp; omega) t, ih (xs ++ [true]) (by simp; omega) t]

/-- A change of observations after sampling a row must be valid for every
possible row of that length. This excludes rewriting under arbitrary tests. -/
theorem condition_row (m : ℕ) (u v : ℝ) (G : List Bool → Option (D β))
    {source : Option (D (D Row))} {k : D Row → Option (D β)} {law : Option (D β)}
    (sample : source = sampled m u v row)
    (applied : ∀ xs, xs.length = m → TotalEq (k (.dirac (row xs))) (G xs))
    (readout : TotalEq (average u v G m []) law) :
    TotalEq (bindValue source (some k)) law := by
  subst source
  intro t
  exact (tree_average m u v G applied m [] (by simp) t).trans (readout t)

#qsym_check_axioms condition_row
end

/-- A typed word of fixed width can be compared in one proof with a
symbolic bit per position, before evaluating any automaton. -/
theorem ofFields {xs : List Bool} {m : ℕ} (h : xs.length = m) :
    List.ofFn (fields m xs) = xs := by
  subst m
  apply List.ext_getElem (by simp)
  intro i h hi
  simp [fields, List.getElem?_eq_getElem hi]

theorem lessNat (i j : ℕ) : Functions.ltN.apply (some i) (some j) = some (decide (i < j)) := by
  simp [Function2.apply, Functions.ltN]

theorem equalWidth (i : ℤ) :
    Functions.nonzeroZ.apply
      (Functions.addZ.apply (some i) (Functions.mulZ.apply (some (-1)) (some i))) = some false := by
  simp [Function1.apply, Function2.apply, Functions.nonzeroZ, Functions.addZ, Functions.mulZ]

/-- Verify a kernel observing an arbitrary fixed-width word. After opening
the list spine, its elements remain variables for the entire loop proof. -/
macro "qsym_condition_word " m:term:max u:term:max v:term:max G:term:max :
    tactic => `(tactic| (
  qsym_loop_evaluate
  refine condition_row $m $u $v $G ?_ ?_ ?_
  · qsym_draw_rows $m $u $v
  intro word hw
  have hword := ofFields hw
  simp only [List.ofFn_succ, List.ofFn_zero] at hword
  rw [← hword, checked_point]
))

macro "qsym_condition_haystack " n:term:max q:term:max p:term:max : tactic => `(tactic| (
  refine image_rows_raw $n $q $p _ ?_ ?_
  · qsym_draw_rows $n $q $p
  intro xs h
  simp [row, Tensor.getValue, consSome, Tensor.pairValue, Tensor.nilValue, massValue,
    integrate, Binding.conditionalValue, Value.nonzero, Value.not, BinaryWalk.point_bind,
    lessNat, castInt, equalWidth]
))

macro "qsym_random_search " m:term:max n:term:max u:term:max v:term:max q:term:max p:term:max :
    tactic => `(tactic| (
  qsym_condition_word $m $u $v
    (fun word => withFailure (product $n $q $p false true (contains word)) 0)
  · qsym_condition_haystack $n $q $p
    rw [← search_full]
    qsym_verify_search_loop
))

macro "qsym_random_prefix_search " m:term:max n:term:max u:term:max v:term:max q:term:max p:term:max :
    tactic => `(tactic| (
  qsym_condition_word $m $u $v
    (fun word => withFailure (product ($n-1) $q $p false true (contains word)) 0)
  · apply report_raw (product_drop $n $q $p (contains _) (by norm_num))
    qsym_condition_haystack $n $q $p
    rw [← search_prefix _ _ (by simp)]
    qsym_verify_search_loop
))

/-! A single window is cheaper than a general search. If the observation
compares the first m entries of two independent rows, only the m pairs
of matching draws matter. The rest of the second row has total mass one. -/

def bitWeight (q p : ℝ) (xs : List Bool) : ℝ :=
  (xs.map (fun b => if b then p else q)).prod

private theorem constant_after (q p : ℝ) (sum : q + p = 1)
    (test : List Bool → Bool) (t : Bool → ℝ)
    (r : ℕ) (xs : List Bool) (c : Bool) (constant : ∀ ys, test (xs ++ ys) = c) :
    integrate (tree q p false true test r xs) (fun b => some (t b)) = some (t c) := by
  induction r generalizing xs with
  | zero => simpa [tree, integrate] using congrArg (fun b => some (t b)) (constant [])
  | succ r ih =>
    simp only [tree, integrate, ih (xs ++ [false]) (by intro ys; simp [constant]),
      ih (xs ++ [true]) (by intro ys; simp [constant])]
    simp [Value.add, Value.mul, ← add_mul, sum]

/-- Given a matching prefix, the remaining comparisons have probability
equal to the product of the corresponding bit weights. -/
private theorem match_suffix (q p : ℝ) (sum : q + p = 1) (t : Bool → ℝ)
    (ys xs : List Bool) (n : ℕ) (len : ys.length ≤ n) :
    integrate (tree q p false true (fun zs => equalAt (xs ++ ys) zs 0) n xs)
        (fun b => some (t b)) =
      some ((1 - bitWeight q p ys) * t false + bitWeight q p ys * t true) := by
  induction ys generalizing xs n with
  | nil =>
    simp only [List.append_nil, bitWeight, List.map_nil, List.prod_nil, sub_self, zero_mul,
      one_mul, zero_add]
    exact constant_after q p sum _ t n xs true (by simp [equalAt_iff])
  | cons b ys ih =>
    obtain _ | n := n
    · simp at len
    rw [tree]
    simp only [integrate]
    have ok := ih (xs ++ [b]) n (by simpa using len)
    rw [List.append_assoc, List.singleton_append] at ok
    cases b with
    | false =>
      rw [ok, constant_after q p sum _ t _ (xs ++ [true]) false (by
        intro tail
        rw [← Bool.not_eq_true, equalAt_iff]
        simp [List.take_append])]
      simp [Value.add, Value.mul, bitWeight]
      rw [show p = 1 - q from eq_sub_iff_add_eq.mpr ((add_comm p q).trans sum)]
      ring
    | true =>
      rw [ok, constant_after q p sum _ t _ (xs ++ [false]) false (by
        intro tail
        rw [← Bool.not_eq_true, equalAt_iff]
        simp [List.take_append])]
      simp [Value.add, Value.mul, bitWeight]
      rw [show q = 1 - p from eq_sub_iff_add_eq.mpr sum]
      ring

theorem fixed_word (q p : ℝ) (sum : q + p = 1) (xs : List Bool) (n : ℕ) (len : xs.length ≤ n) :
    TotalEq (product n q p false true (fun ys => equalAt xs ys 0))
      (some (two (1 - bitWeight q p xs) (bitWeight q p xs) false true)) := by
  intro t
  rw [product_eq]
  exact match_suffix q p sum t xs [] n len

private theorem match_weight (m n : ℕ) (u v q p : ℝ) (mn : m ≤ n) (uv : u + v = 1) (qp : q + p = 1)
    (r : ℕ) (xs : List Bool) (len : xs.length + r = m) :
    let hit := bitWeight q p xs * (u * q + v * p)^r
    TotalEq (average u v (fun word => withFailure
      (product n q p false true (fun ys => equalAt word ys 0)) 0) r xs)
      (withFailure (some (two (1 - hit) hit false true)) 0) := by
  induction r generalizing xs with
  | zero =>
    subst m
    simp only [average, Nat.add_zero, pow_zero, mul_one]
    exact report_raw (fixed_word q p qp xs n mn) (fun _ => rfl)
  | succ r ih =>
    dsimp only
    rw [average]
    have h := mix_complement_raw u v uv
      (ih (xs ++ [false]) (by simp; omega)) (ih (xs ++ [true]) (by simp; omega))
    have w : bitWeight q p xs * (u * q + v * p)^(r+1) =
        u * (bitWeight q p (xs ++ [false]) * (u * q + v * p)^r) +
        v * (bitWeight q p (xs ++ [true]) * (u * q + v * p)^r) := by
      simp [bitWeight, pow_succ]
      ring
    rw [w]
    exact h

/-- Compare one window without enumerating the possible needles. The
probability of agreement on a single pair is u * q + v * p, independently
at each of the m positions. -/
theorem matching_words (m n : ℕ) (u v q p : ℝ) {a b : ℝ} (mn : m ≤ n) (uv : u + v = 1) (qp : q + p = 1)
    (missWeight : a = 1 - (u * q + v * p)^m) (hitWeight : b = (u * q + v * p)^m) :
    TotalEq (average u v (fun word => withFailure
      (product n q p false true (fun ys => equalAt word ys 0)) 0) m [])
      (withFailure (some (two a b false true)) 0) := by
  rw [missWeight, hitWeight]
  simpa [bitWeight] using match_weight m n u v q p mn uv qp m [] (by simp)

theorem fixed_word_report (n : ℕ) (q p : ℝ) (word : List Bool) {a b : ℝ}
    (len : word.length ≤ n) (unit : q + p = 1)
    (missWeight : a = 1 - bitWeight q p word) (hitWeight : b = bitWeight q p word) :
    TotalEq (product n q p false true (fun ys => equalAt word ys 0))
      (some (two a b false true)) := by
  rw [missWeight, hitWeight]
  exact fixed_word q p unit word n len

#qsym_check_axioms fixed_word_report
#qsym_check_axioms matching_words

theorem bool_report (b : Bool) :
    (if b = true then some (Presentation.dirac (Presentation.dirac true)) else some (.dirac (.dirac false))) =
      some (.dirac (.dirac b)) := by cases b <;> rfl

macro "qsym_verify_window" : tactic => `(tactic| (
  simp (disch := omega) only [true_leZ, indexDomain, Binding.holdsValue, Binding.guardValue,
    paired, Bool.true_and, beq_self_eq_true, Option.some_bind, if_true,
    List.getElem?_eq_getElem, boolEq, equalAt]
  simp [Option.map, paired, Value.nonzero, integrate, BinaryWalk.point_bind,
    -Bool.and_eq_true, -beq_iff_eq, bool_report]
))

macro "qsym_fixed_window_search " n:term:max q:term:max p:term:max word:term:max :
    tactic => `(tactic| (
  apply report_raw (fixed_word_report $n $q $p $word (by decide) (by norm_num)
    (by norm_num [bitWeight]) (by norm_num [bitWeight]))
  qsym_loop_evaluate
  qsym_condition_haystack $n $q $p
  qsym_verify_window
))

macro "qsym_random_window_search " m:term:max n:term:max u:term:max v:term:max q:term:max p:term:max :
    tactic => `(tactic| (
  qsym_condition_word $m $u $v
    (fun word => withFailure (product $n $q $p false true (fun ys => equalAt word ys 0)) 0)
  · qsym_condition_haystack $n $q $p
    qsym_verify_window
))

end QSym.Distribution.Automaton
