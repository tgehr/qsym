import QSym.Automaton

/-! A word that is drawn like the entries behind it. For each word there is a
machine that knows how much of it was read, so the weights of all rows in
which it occurs are added up in a few steps. The weights are natural numbers. -/
noncomputable section
namespace QSym.Distribution.Automaton
open IndependentProduct

/-- Whether the first list is the beginning of the second one. -/
def begins : List Bool → List Bool → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => (bif x then y else !y) && begins xs ys
theorem begins_iff : ∀ xs ys : List Bool, begins xs ys = true ↔ xs <+: ys
  | [], _ => by simp [begins]
  | _ :: _, [] => by simp [begins]
  | x :: xs, y :: ys => by
    rw [begins, Bool.and_eq_true, begins_iff xs ys, List.cons_prefix_cons]
    cases x <;> cases y <;> simp

/-- How many letters of the word are read behind these ones, which are written from the end, if there are not more than `i`. -/
def longest (w xs : List Bool) : ℕ → ℕ
  | 0 => 0
  | i + 1 => bif begins (w.take (i+1)).reverse xs then i + 1 else longest w xs i
theorem longest_le (w xs : List Bool) : ∀ i, longest w xs i ≤ i
  | 0 => le_rfl
  | i + 1 => by
    unfold longest
    cases begins (w.take (i+1)).reverse xs
    · exact (longest_le w xs i).trans (Nat.le_succ i)
    · exact le_rfl
theorem longest_ends (w xs : List Bool) : ∀ i, (w.take (longest w xs i)).reverse <+: xs
  | 0 => by simp [longest]
  | i + 1 => by
    unfold longest
    cases h : begins (w.take (i+1)).reverse xs
    · exact longest_ends w xs i
    · exact (begins_iff _ _).1 h
theorem longest_most (w xs : List Bool) : ∀ i k, k ≤ i → (w.take k).reverse <+: xs → k ≤ longest w xs i
  | 0, _, h, _ => h
  | i + 1, k, h, p => by
    unfold longest
    cases e : begins (w.take (i+1)).reverse xs
    · refine longest_most w xs i k (Nat.lt_succ_iff.1 (lt_of_le_of_ne h fun e' => ?_)) p
      rw [e', ← begins_iff, e] at p; cases p
    · exact h

/-- The state behind one more letter. A word that was found stays found. -/
def follow (w : List Bool) (k : ℕ) (b : Bool) : ℕ := if w.length ≤ k then k else longest w (b :: (w.take k).reverse) (k+1)

theorem follow_correct (w : List Bool) : Correct (follow w) (fun k => decide (w.length ≤ k)) 0 w fun k => w.take k := by
  refine ⟨by simp, fun i => by simp, fun j b => ?_⟩
  have ends (k : ℕ) : (w.take k).reverse <+: b :: (w.take j).reverse ↔ w.take k <:+ w.take j ++ [b] := by
    rw [← List.reverse_prefix, List.reverse_append]; rfl
  by_cases h : w.length ≤ j
  · have e : follow w j b = j := if_pos h
    rw [e]
    exact ⟨by simp [h], fun no => by simp [h] at no⟩
  · have e : follow w j b = longest w (b :: (w.take j).reverse) (j+1) := if_neg h
    rw [e]
    have most := longest_most w (b :: (w.take j).reverse) (j+1)
    have here := (ends _).1 (longest_ends w (b :: (w.take j).reverse) (j+1))
    have le := longest_le w (b :: (w.take j).reverse) (j+1)
    refine ⟨?_, fun no i => ⟨fun p => ?_, fun p => p.trans here⟩⟩
    · rw [decide_eq_true_eq, decide_eq_true_eq]
      constructor
      · intro k
        rw [List.take_of_length_le k] at here
        exact Or.inr here
      · rintro (k | k)
        · exact absurd k h
        · have len := k.length_le
          rw [List.length_append, List.length_take, List.length_singleton] at len
          refine most w.length (by omega) ((ends _).2 ?_)
          rwa [List.take_length]
    · have len : (w.take i.val).length ≤ (w.take (longest w (b :: (w.take j).reverse) (j+1))).length := by
        rw [List.length_take, List.length_take]
        refine min_le_min_right _ (most i.val ?_ ((ends _).2 p))
        have := p.length_le
        rw [List.length_append, List.length_take, List.length_take, List.length_singleton] at this
        omega
      exact List.suffix_of_suffix_length_le p here len

/-! Weighted numbers of rows. -/

/-- The weights of all rows with this beginning and `n` more letters for which something is so. -/
def weight (a b : ℕ) (f : List Bool → Bool) : ℕ → List Bool → ℕ
  | 0, xs => bif f xs then 1 else 0
  | n + 1, xs => a * weight a b f n (xs ++ [false]) + b * weight a b f n (xs ++ [true])
theorem weight_shift (a b : ℕ) (f g : List Bool → Bool) (xs : List Bool) (h : ∀ ys, f (xs ++ ys) = g ys) : ∀ n ys, weight a b f n (xs ++ ys) = weight a b g n ys
  | 0, ys => by unfold weight; rw [h]
  | n + 1, ys => by unfold weight; rw [List.append_assoc, List.append_assoc, weight_shift a b f g xs h n, weight_shift a b f g xs h n]

private theorem tree_weight (a b den : ℕ) (hd : (den : ℝ) ≠ 0) (sum : a + b = den) (f : List Bool → Bool) (t : Bool → ℝ) : ∀ n xs,
    integrate (tree ((a : ℝ) / den) ((b : ℝ) / den) false true f n xs) (fun x => some (t x)) = some ((1 - (weight a b f n xs : ℝ) / (den : ℝ) ^ n) * t false + (weight a b f n xs : ℝ) / (den : ℝ) ^ n * t true)
  | 0, xs => by
    show some (t (f xs)) = _
    unfold weight
    cases f xs <;> simp
  | n + 1, xs => by
    show Value.add (Value.mul (some _) (integrate _ _)) (Value.mul (some _) (integrate _ _)) = _
    rw [tree_weight a b den hd sum f t n, tree_weight a b den hd sum f t n]
    have s : (a : ℝ) + b = den := by exact_mod_cast sum
    have w : weight a b f (n+1) xs = a * weight a b f n (xs ++ [false]) + b * weight a b f n (xs ++ [true]) := rfl
    rw [w]
    generalize weight a b f n (xs ++ [false]) = x, weight a b f n (xs ++ [true]) = y
    have hn : (den : ℝ) ^ n ≠ 0 := pow_ne_zero n hd
    have u : (a : ℝ) / den + b / den = 1 := by rw [← add_div, s, div_self hd]
    refine congrArg some ?_
    show (a : ℝ) / den * ((1 - (x : ℝ) / (den : ℝ) ^ n) * t false + (x : ℝ) / (den : ℝ) ^ n * t true) + (b : ℝ) / den * ((1 - (y : ℝ) / (den : ℝ) ^ n) * t false + (y : ℝ) / (den : ℝ) ^ n * t true) = _
    have e : ((a * x + b * y : ℕ) : ℝ) / (den : ℝ) ^ (n+1) = (a : ℝ) / den * ((x : ℝ) / (den : ℝ) ^ n) + (b : ℝ) / den * ((y : ℝ) / (den : ℝ) ^ n) := by
      push_cast
      rw [pow_succ, div_mul_div_comm, div_mul_div_comm, mul_comm (den : ℝ) ((den : ℝ) ^ n), add_div]
    rw [e]
    linear_combination (t false) * u
/-- The law of such a statement. -/
theorem weight_law (n a b den c : ℕ) (ok : (den != 0 && a + b == den) = true) (f : List Bool → Bool) (h : weight a b f n [] = c) :
    TotalEq (product n ((a : ℝ) / den) ((b : ℝ) / den) false true f) (some (two (1 - (c : ℝ) / (den : ℝ) ^ n) ((c : ℝ) / (den : ℝ) ^ n) false true)) := fun t => by
  rw [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at ok
  rw [product_eq]
  refine (tree_weight a b den (by exact_mod_cast ok.1) ok.2 f t n []).trans ?_
  rw [h]; rfl

/-! In the kernel a number is only computed where a function asks for it, and
again at every other place. These functions ask for all numbers first. -/

def forced {α : Type} (f : ℕ → α) : ℕ → α
  | 0 => f 0
  | n + 1 => f (n + 1)
theorem forced_eq {α : Type} (f : ℕ → α) : ∀ n, forced f n = f n
  | 0 => rfl
  | _ + 1 => rfl
def forcedAll {α : Type} : List ℕ → (List ℕ → α) → α
  | [], f => f []
  | x :: xs, f => forced (fun x => forcedAll xs fun ys => f (x :: ys)) x
theorem forcedAll_eq {α : Type} : ∀ (xs : List ℕ) (f : List ℕ → α), forcedAll xs f = f xs
  | [], _ => rfl
  | _ :: xs, _ => (forced_eq _ _).trans (forcedAll_eq xs _)

/-- A place in a list of numbers. -/
def nth : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => nth xs k
/-- Where the letters lead from each state of the machine for a word, of which there are `k` more. -/
def jumps (w : List Bool) : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | k + 1, i => forced (fun x => forced (fun y => (x, y) :: jumps w k (i+1)) (follow w i true)) (follow w i false)
theorem jumps_next (w : List Bool) (k i : ℕ) : jumps w (k+1) i = (follow w i false, follow w i true) :: jumps w k (i+1) := (forced_eq _ _).trans (forced_eq _ _)
theorem jumps_length (w : List Bool) : ∀ k i, (jumps w k i).length = k
  | 0, _ => rfl
  | k + 1, i => by rw [jumps_next]; exact congrArg (· + 1) (jumps_length w k (i+1))
/-- The weights of the rows with `n` letters that lead to the end of a word, from each state. The last one is the end. -/
def tables (a b den : ℕ) (js : List (ℕ × ℕ)) : ℕ → List ℕ
  | 0 => js.map (fun _ => 0) ++ [1]
  | n + 1 => forcedAll (tables a b den js n) fun t => js.map (fun j => a * nth t j.1 + b * nth t j.2) ++ [den * nth t js.length]
/-- The weights of the rows with `n` letters in which a word occurs. -/
def found (a b den n : ℕ) (w : List Bool) : ℕ := nth (tables a b den (jumps w w.length 0) n) 0
/-- The same for all words with this beginning and `m` more letters. -/
def words (a b den n : ℕ) : ℕ → List Bool → ℕ
  | 0, w => found a b den n w
  | m + 1, w => a * words a b den n m (w ++ [false]) + b * words a b den n m (w ++ [true])
/-- Whether the first `m` letters occur in the others. -/
def sought (m : ℕ) (xs : List Bool) : Bool := contains (xs.take m) (xs.drop m)

private theorem nth_jumps (w : List Bool) (f : ℕ × ℕ → ℕ) (x : ℕ) : ∀ k i j, j < k → nth ((jumps w k i).map f ++ [x]) j = f (follow w (i+j) false, follow w (i+j) true)
  | k + 1, i, 0, _ => by rw [jumps_next]; rfl
  | k + 1, i, j + 1, h => by rw [jumps_next]; exact (nth_jumps w f x k (i+1) j (Nat.lt_of_succ_lt_succ h)).trans (by rw [Nat.add_right_comm]; rfl)
private theorem nth_end (w : List Bool) (f : ℕ × ℕ → ℕ) (x : ℕ) : ∀ k i, nth ((jumps w k i).map f ++ [x]) k = x
  | 0, _ => rfl
  | k + 1, i => by rw [jumps_next]; exact nth_end w f x k (i+1)
private theorem follow_le (w : List Bool) {k : ℕ} (h : k ≤ w.length) (b : Bool) : follow w k b ≤ w.length := by
  unfold follow
  split_ifs with e
  · exact h
  · exact (longest_le _ _ _).trans (by omega)

private theorem tables_spec (a b den : ℕ) (sum : a + b = den) (w : List Bool) : ∀ n k, k ≤ w.length →
    nth (tables a b den (jumps w w.length 0) n) k = weight a b (fun ys => decide (w.length ≤ ys.foldl (follow w) k)) n [] := by
  have step (n k : ℕ) : weight a b (fun ys => decide (w.length ≤ ys.foldl (follow w) k)) (n+1) [] =
      a * weight a b (fun ys => decide (w.length ≤ ys.foldl (follow w) (follow w k false))) n [] + b * weight a b (fun ys => decide (w.length ≤ ys.foldl (follow w) (follow w k true))) n [] :=
    congrArg₂ (fun x y => a * x + b * y) (weight_shift a b _ _ [false] (fun _ => rfl) n []) (weight_shift a b _ _ [true] (fun _ => rfl) n [])
  intro n
  induction n with
  | zero =>
    intro k h
    show nth ((jumps w w.length 0).map (fun _ => 0) ++ [1]) k = bif decide (w.length ≤ k) then 1 else 0
    rcases Nat.lt_or_eq_of_le h with h | rfl
    · rw [nth_jumps w _ _ _ _ _ h, decide_eq_false (Nat.not_le.2 h)]; rfl
    · rw [nth_end, decide_eq_true le_rfl]; rfl
  | succ n ih =>
    intro k h
    rw [step]
    unfold tables
    rw [forcedAll_eq, jumps_length]
    rcases Nat.lt_or_eq_of_le h with h' | rfl
    · rw [nth_jumps w _ _ _ _ _ h', Nat.zero_add]
      exact congrArg₂ (fun x y => a * x + b * y) (ih _ (follow_le w h _)) (ih _ (follow_le w h _))
    · have e (b : Bool) : follow w w.length b = w.length := if_pos le_rfl
      rw [nth_end, e, e, ← add_mul, sum, ← ih _ le_rfl]
theorem found_spec (a b den n : ℕ) (sum : a + b = den) (w : List Bool) : found a b den n w = weight a b (contains w) n [] := by
  have e : (fun ys : List Bool => decide (w.length ≤ ys.foldl (follow w) 0)) = contains w := funext fun ys => correct_contains (follow w) (fun k => decide (w.length ≤ k)) 0 w (fun k => w.take k) (follow_correct w) ys
  exact (tables_spec a b den sum w n 0 (Nat.zero_le _)).trans (by rw [e])
theorem words_spec (a b den m n : ℕ) (sum : a + b = den) : ∀ r xs, xs.length + r = m → weight a b (sought m) (r + n) xs = words a b den n r xs
  | 0, xs, h => by
    have h : xs.length = m := h
    rw [Nat.zero_add]
    refine Eq.trans ?_ (found_spec a b den n sum xs).symm
    have s := weight_shift a b (sought m) (contains xs) xs (fun ys => by unfold sought; rw [List.take_left' h, List.drop_left' h]) n []
    rwa [List.append_nil] at s
  | r + 1, xs, h => by
    rw [Nat.add_right_comm]
    exact congrArg₂ (fun x y => a * x + b * y) (words_spec a b den m n sum r (xs ++ [false]) (by rw [List.length_append, List.length_singleton]; omega))
      (words_spec a b den m n sum r (xs ++ [true]) (by rw [List.length_append, List.length_singleton]; omega))

/-- The law of whether a word occurs in a row, if its letters are drawn like those of the row and in front of these. The probability is a fraction. -/
theorem sought_law (m n a b den num total : ℕ) (h : (den != 0 && a + b == den && total != 0 && words a b den n m [] * total == num * den ^ (m + n)) = true) :
    TotalEq (product (m + n) ((a : ℝ) / den) ((b : ℝ) / den) false true (sought m)) (some (two (1 - (num : ℝ) / total) ((num : ℝ) / total) false true)) := by
  rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  obtain ⟨⟨ok, ht⟩, h⟩ := h
  have sum := beq_iff_eq.1 ((Bool.and_eq_true _ _).mp ok).2
  have hd : (den : ℝ) ≠ 0 := by exact_mod_cast bne_iff_ne.1 ((Bool.and_eq_true _ _).mp ok).1
  have e : ((words a b den n m [] : ℕ) : ℝ) / (den : ℝ) ^ (m + n) = (num : ℝ) / total := by
    rw [div_eq_div_iff (pow_ne_zero _ hd) (Nat.cast_ne_zero.2 ht)]
    exact_mod_cast h
  rw [← e]
  exact weight_law (m + n) a b den _ ok (sought m) (words_spec a b den m n sum m [] (Nat.zero_add m))
/-- For two rows. -/
theorem sought_rows {m n : ℕ} (r : Fin m → Bool) (s : Fin n → Bool) : sought m (List.ofFn r ++ List.ofFn s) = contains (List.ofFn r) (List.ofFn s) := by
  unfold sought
  rw [List.take_left' (List.length_ofFn), List.drop_left' (List.length_ofFn)]

#qsym_check_axioms sought_law
#qsym_check_axioms sought_rows
end QSym.Distribution.Automaton
