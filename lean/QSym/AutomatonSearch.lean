import QSym.AutomatonReport
import QSym.ReverseProduct

/-! Bounded searches over the rows sampled by independent products. The
signed upper bound is exclusive. If it is nonpositive no slice is read. -/
noncomputable section
namespace QSym.Distribution.Automaton
open IndependentProduct

def equalAt : List Bool → List Bool → ℕ → Bool
  | [], _, _ => true
  | b :: bs, xs, i => (xs[i]? == some b) && equalAt bs xs (i+1)

theorem equalAt_iff (word xs : List Bool) (i : ℕ) :
    equalAt word xs i = true ↔ (xs.drop i).take word.length = word := by
  induction word generalizing i with
  | nil => simp [equalAt]
  | cons b bs ih =>
    simp only [equalAt, Bool.and_eq_true, beq_iff_eq, ih, List.length_cons]
    rw [← List.drop_drop (i := 1) (j := i), ← List.head?_drop]
    cases xs.drop i <;> simp

theorem contains_iff (word xs : List Bool) :
    contains word xs = true ↔
      ∃ i, i + word.length ≤ xs.length ∧ (xs.drop i).take word.length = word := by
  rw [contains, decide_eq_true_eq]
  constructor
  · rintro ⟨l, r, rfl⟩
    exact ⟨l.length, by simp, by simp [List.append_assoc]⟩
  · rintro ⟨i, _, h⟩
    exact ⟨xs.take i, (xs.drop i).drop word.length,
      by rw [List.append_assoc, ← h, List.length_take, List.length_drop,
             min_eq_left (by omega), List.take_append_drop, List.take_append_drop]⟩

def search (word xs : List Bool) (hi : ℤ) (lo : ℕ) : Bool := by
  classical
  exact decide (∃ i : ℕ, lo ≤ i ∧ (i : ℤ) < hi ∧ equalAt word xs i = true)

private theorem search_iff (word xs : List Bool) (hi : ℤ) (lo : ℕ) :
    search word xs hi lo = true ↔ ∃ i : ℕ, lo ≤ i ∧ (i : ℤ) < hi ∧ equalAt word xs i = true :=
  by simp only [search, decide_eq_true_eq]

theorem search_full (word xs : List Bool) :
    search word xs (xs.length - (word.length : ℤ) + 1) 0 = contains word xs := by
  rw [Bool.eq_iff_iff, search_iff, contains_iff]
  apply exists_congr
  intro i
  rw [equalAt_iff, and_iff_right (Nat.zero_le i)]
  exact and_congr_left' (by omega)

private theorem search_out (word xs : List Bool) (hi : ℤ) (i : ℕ) (h : hi ≤ i) :
    search word xs hi i = false := by
  rw [← Bool.not_eq_true, search_iff]
  rintro ⟨j, a, b, _⟩
  omega

private theorem search_step (word xs : List Bool) (hi : ℤ) (i : ℕ) (h : (i : ℤ) < hi) :
    search word xs hi i = (equalAt word xs i || search word xs hi (i+1)) := by
  rw [Bool.eq_iff_iff, Bool.or_eq_true, search_iff, search_iff]
  constructor
  · rintro ⟨j, a, b, c⟩
    by_cases e : j = i
    · exact Or.inl (e ▸ c)
    · exact Or.inr ⟨j, by omega, b, c⟩
  · rintro (y | ⟨j, a, b, c⟩)
    · exact ⟨i, le_rfl, h, y⟩
    · exact ⟨j, by omega, b, c⟩

/-- To certify the fixed point, replay just the loop exit and one in-bounds
slice comparison. Both obligations are independent of the total input size. -/
theorem search_eq (word xs : List Bool) (hi : ℤ) {F : BinaryWalk.Body ℤ (D Bool)}
    (exit : ∀ g (i : ℕ), hi ≤ i → (F g).bind (· i) = some (.dirac (.dirac false)))
    (step : ∀ g (i : ℕ), (i : ℤ) < hi → (F g).bind (· i) =
      if equalAt word xs i then some (.dirac (.dirac true)) else g (i+1)) :
    ((Atomic.functionValue (some F)).bind fun f => f 0) =
      some (.dirac (.dirac (search word xs hi 0))) := by
  have loop (j i : ℕ) (bound : hi.toNat - i < j) :
      Recursion.iterate F j (i : ℤ) = some (.dirac (.dirac (search word xs hi i))) := by
    induction j generalizing i with
    | zero => omega
    | succ j ih =>
      simp only [Recursion.iterate]
      by_cases h : (i : ℤ) < hi
      · rw [step _ i h, search_step word xs hi i h]
        cases equalAt word xs i with
        | false => simpa using ih (i+1) (by omega)
        | true => rfl
      · rw [search_out word xs hi i (by omega)]
        exact exit _ i (by omega)
  change (Recursion.settle (fun j => Recursion.iterate F j ((0 : ℕ) : ℤ))).orElse
    (fun _ => Atomic.kernelValueAt (fun k y => (F k).bind (· y)) 0) = _
  rw [Recursion.settle_eq_some (hi.toNat+1) (fun j hj => loop j 0 (by omega))]
  rfl

#qsym_check_axioms search_eq
#qsym_check_axioms search_full


/-- With upper bound n-m the final possible match is skipped. For
nonempty needles this is exactly a search of the first n-1 symbols. -/
theorem search_prefix (word xs : List Bool) (h : word ≠ []) :
    search word xs (xs.length - (word.length : ℤ)) 0 = contains word xs.dropLast := by
  rw [Bool.eq_iff_iff, search_iff, contains_iff]
  have pos : 0 < word.length := by simpa using List.length_pos_iff.mpr h
  apply exists_congr
  intro i
  rw [equalAt_iff, and_iff_right (Nat.zero_le i), List.length_dropLast, List.dropLast_eq_take,
    List.drop_take]
  by_cases e : i + word.length ≤ xs.length - 1
  · rw [List.take_take, min_eq_left (by omega)]
    exact and_congr_left' (by omega)
  · simp [e, show ¬ ((i : ℤ) < xs.length - (word.length : ℤ)) by omega]

private theorem tree_drop {β : Type} (q p : ℝ) (v : List Bool → β) (sum : q+p=1)
    (t : β → ℝ) (r : ℕ) (xs : List Bool) :
    integrate (tree q p false true (fun ys => v ys.dropLast) (r+1) xs) (fun y => some (t y)) =
    integrate (tree q p false true v r xs) (fun y => some (t y)) := by
  induction r generalizing xs with
  | zero => simp [tree, integrate, Value.add, Value.mul, ← add_mul, sum]
  | succ r ih =>
    rw [tree]
    conv_rhs => rw [tree]
    simp only [integrate, ih]

theorem product_drop {β : Type} (n : ℕ) (q p : ℝ) (v : List Bool → β) (sum : q+p=1) :
    TotalEq (product n q p false true (fun ys => v ys.dropLast))
      (product (n-1) q p false true v) := by
  intro t
  cases n with
  | zero => rfl
  | succ n =>
    rw [product_eq, product_eq]
    exact tree_drop q p v sum t n []

#qsym_check_axioms search_prefix
#qsym_check_axioms product_drop

theorem paired (x y : Bool) : Value.and (some x) (some y) = some (x && y) := by cases x <;> rfl

theorem indexDomain (xs : List Bool) (i : ℕ) (h : i < xs.length) :
    Binding.memberValue (Binding.inputDomain (some fun j => xs[j]?)) (some i) = some true := by
  simp [Binding.memberValue, Binding.inputDomain, h]

theorem indexNumber (i : ℕ) :
    Functions.floorN.apply (Functions.castQR.apply (Functions.castZQ.apply (some (i : ℤ)))) = some i := by
  simp [Function1.apply, Functions.floorN, Functions.castQR, Functions.castZQ]

theorem addNat (i j : ℕ) : Functions.addN.apply (some i) (some j) = some (i+j) := by
  simp [Function2.apply, Functions.addN]

theorem addInt (i j : ℤ) : Functions.addZ.apply (some i) (some j) = some (i+j) := by
  simp [Function2.apply, Functions.addZ]

theorem castInt (i : ℕ) : Functions.castNZ.apply (some i) = some (i : ℤ) := by
  simp [Function1.apply, Functions.castNZ]

theorem lessInt (i j : ℤ) : Functions.ltZ.apply (some i) (some j) = some (decide (i<j)) := by
  simp [Function2.apply, Functions.ltZ]

theorem leInt (i j : ℤ) : Functions.leZ.apply (some i) (some j) = some (decide (i≤j)) := by
  simp [Function2.apply, Functions.leZ]

theorem boolEq (x y : Bool) : Functions.eqB.apply (some x) (some y) = some (x == y) := by
  simp [Function2.apply, Functions.eqB]
theorem false_ltZ (i j : ℤ) (h : ¬i<j) : Functions.ltZ.apply (some i) (some j) = some false := by
  simp [lessInt,h]
theorem false_leZ (i j : ℤ) (h : ¬i≤j) : Functions.leZ.apply (some i) (some j) = some false := by
  simp [leInt,h]
theorem true_ltZ (i j : ℤ) (h : i<j) : Functions.ltZ.apply (some i) (some j) = some true := by
  simp [lessInt,h]
theorem true_leZ (i j : ℤ) (h : i≤j) : Functions.leZ.apply (some i) (some j) = some true := by
  simp [leInt,h]

macro "qsym_verify_search " word:term:max : tactic => `(tactic| (
  intro xs h
  simp [row, Tensor.getValue, consSome, Tensor.pairValue, Tensor.nilValue, massValue,
    integrate, Binding.conditionalValue, Value.nonzero, Value.not, BinaryWalk.point_bind]
  first
  | rw [← search_prefix $word _ (by decide)]
  | rw [← search_full]
  refine search_eq _ _ _ ?_ ?_
  · intro g i hi
    simp only [List.length_cons, List.length_nil] at hi
    dsimp only [Option.some_bind]
    conv_lhs =>
      arg 1
      simp (disch := omega) [castInt, addInt, false_ltZ, false_leZ]
    rfl
  · intro g i hi
    simp only [List.length_cons, List.length_nil] at hi
    dsimp only [Option.some_bind]
    simp (disch := omega) only [true_ltZ, castInt, addInt, indexNumber,
      true_leZ, addNat, indexDomain, Binding.holdsValue, Binding.guardValue,
      paired, Bool.true_and, beq_self_eq_true, Option.some_bind, if_true,
      List.getElem?_eq_getElem, boolEq, equalAt]
    simp [Option.map, paired, Value.nonzero, integrate, BinaryWalk.point_bind]
))

/-- Reuse the same search calculation whichever direction the independent
row was built. Both generators leave the identical final observation goal. -/
macro "qsym_sampled_row " n:term:max q:term:max p:term:max w:term:max : tactic =>
  `(tactic| (
    first
    | qsym_countdown_steps $n $q $p $w
    | (qsym_loop_evaluate
       first
       | refine forward_bind_raw $n $q $p false true state row $w ?_ ?_ ?_
       | refine forward_bind $n $q $p false true state row $w (by norm_num) ?_ ?_ ?_
       · qsym_loop_transition
       · qsym_loop_transition)
  ))

macro "qsym_recursive_substring " n:term:max q:term:max p:term:max word:term:max : tactic =>
  `(tactic| (
    qsym_sampled_row $n $q $p (contains $word)
    qsym_verify_search $word
  ))

macro "qsym_recursive_prefix_substring " n:term:max q:term:max p:term:max word:term:max : tactic =>
  `(tactic| (
    first
    | apply report_raw (product_drop $n $q $p (contains $word) (by norm_num))
    | apply report (product_drop $n $q $p (contains $word) (by norm_num))
    qsym_sampled_row $n $q $p (fun xs => contains $word xs.dropLast)
    qsym_verify_search $word
  ))

end QSym.Distribution.Automaton
