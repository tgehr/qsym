import QSym.RowLaw

/-! Rows that are put together of others which are drawn one after the other.
What is said of one long row with the same entries holds of them. -/
noncomputable section
namespace QSym.Distribution.Rows
open RealTerm Cylinder MeasureTheory Function
variable {α β γ : Type}

/-! Rows that are read. -/

/-- The entries as a function of the places. -/
def placed [Nonempty β] {n : ℕ} (xs : List β) (i : Fin n) : β := xs.getD i (Classical.choice inferInstance)
/-- The row with these entries. -/
def held {n : ℕ} (r : Fin n → β) (i : ℕ) : Option β := if h : i < n then some (r ⟨i, h⟩) else none
theorem held_at {n i : ℕ} (r : Fin n → β) (h : i < n) {b : β} (hb : r ⟨i, h⟩ = b) : held r i = some b := (dif_pos h).trans (congrArg some hb)

theorem held_there {n i : ℕ} (r : Fin n → β) (h : i < n) : held r i = some (r ⟨i, h⟩) := dif_pos h

/-- The entries from the place `j` on. -/
def rest {n : ℕ} (r : Fin n → β) (j i : ℕ) : Option β := held r (i + j)
theorem rest_there {n j : ℕ} (r : Fin n → β) (h : j < n) : rest r j 0 = some (r ⟨j, h⟩) := by unfold rest; rw [Nat.zero_add]; exact held_there r h
theorem rest_at {n j : ℕ} (r : Fin n → β) (h : j < n) {b : β} (hb : r ⟨j, h⟩ = b) : rest r j 0 = some b := (rest_there r h).trans (congrArg some hb)
/-- A function is this for the next place. -/
theorem rest_moves {n j : ℕ} {r : Fin n → β} {c : ℕ → Option β} (within : ∀ i, i + j + 1 < n → ∀ b, rest r j (i+1) = some b → c i = some b) (over : ∀ i, n ≤ i + j + 1 → c i = none) : c = rest r (j+1) := by
  funext i
  by_cases h : i + j + 1 < n
  · have e : rest r j (i+1) = rest r (j+1) i := congrArg (held r) (by omega)
    have f : rest r (j+1) i = some (r ⟨i + (j+1), h⟩) := held_there r h
    rw [f]; exact within i h _ (e.trans f)
  · refine (over i (by omega)).trans ?_
    unfold rest held
    rw [dif_neg (by omega)]

theorem cells_placed [Nonempty β] {c : ℕ → Option β} {n : ℕ} (h : ∀ i, n ≤ i → c i = none) (ω : ℕ → β) : ![cells c n ω] = ![held (n := n) (placed (first n ω))] := by
  refine congrArg (fun g => ![g]) (funext fun i => ?_)
  unfold cells held placed
  by_cases k : i < n
  · rw [if_pos k, dif_pos k, List.getD_eq_getElem?_getD, first_get, if_pos k]; rfl
  · rw [if_neg k, dif_neg k]; exact h i (Nat.not_lt.1 k)
theorem placed_list [Nonempty β] {n : ℕ} (ω : ℕ → β) : List.ofFn (placed (n := n) (first n ω)) = first n ω := by
  refine List.ext_getElem? fun i => ?_
  rw [first_get, List.getElem?_ofFn]
  by_cases k : i < n
  · rw [dif_pos k, if_pos k, placed, List.getD_eq_getElem?_getD, first_get, if_pos k]; rfl
  · rw [dif_neg k, if_neg k]

/-! Rows as values. -/

variable {n m : ℕ}

/-- The entries of one row, and those of another one behind them. -/
def joined (r : Fin n → β) (r' : Fin m → β) (i : Fin (n + m)) : β := if h : i < n then r ⟨i, h⟩ else r' ⟨i - n, by omega⟩

theorem joined_list (r : Fin n → β) (r' : Fin m → β) : List.ofFn (joined r r') = List.ofFn r ++ List.ofFn r' := by
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_ofFn, List.getElem?_append, List.length_ofFn, List.getElem?_ofFn, List.getElem?_ofFn]
  unfold joined
  by_cases h : i < n
  · rw [dif_pos (by omega), if_pos h, dif_pos h, dif_pos h]
  · rw [if_neg h]
    by_cases h' : i < n + m
    · rw [dif_pos h', dif_neg h, dif_pos (by omega)]
    · rw [dif_neg h', dif_neg (by omega)]

/-- A function with these values is the one of such a row. -/
theorem joins {c : ℕ → Option β} {r : Fin n → β} {r' : Fin m → β} (before : ∀ j (hj : j < n) b, r ⟨j, hj⟩ = b → c j = some b) (behind : ∀ j (hj : j < m) b, r' ⟨j, hj⟩ = b → c (n + j) = some b) (over : ∀ j, n + m ≤ j → c j = none) :
    c = held (joined r r') := by
  funext i
  unfold held joined
  by_cases h : i < n
  · rw [dif_pos (by omega)]; simp only [h, dif_pos]; exact before i h _ rfl
  · by_cases h' : i < n + m
    · rw [dif_pos h']
      have e := behind (i - n) (by omega) _ rfl
      rw [show n + (i - n) = i by omega] at e
      rw [e, dif_neg h]
    · rw [dif_neg h']; exact over i (Nat.not_lt.1 h')

theorem held_list (r : Fin n → β) (i : ℕ) : held r i = (List.ofFn r)[i]? := by rw [List.getElem?_ofFn]; rfl
/-- A row as a value, which is made of the list of its entries. -/
theorem row_held (r : Fin n → β) : (n, ![held r]) = row (List.ofFn r) := by
  unfold row entries
  rw [List.length_ofFn]
  exact congrArg (fun f => (n, ![f])) (funext (held_list r))
theorem row_joined {r : Fin n → β} {xs : List β} (h : List.ofFn r = xs) : (n, ![held r]) = row xs := (row_held r).trans (congrArg row h)

/-! Sources with the same tests. -/

/-- What is said of `S'` holds of `S`. -/
def Source.Like (S S' : Source β) : Prop := ∀ f u, S'.tame f u → S.tame f u ∧ S.test f u = S'.test f u
theorem Source.Like.law [MeasurableSpace β] {S S' : Source β} {all exact : Bool} {p : Option (D β)} (h : S.Like S') (l : S'.Law all exact p) : S.Law all exact p := by
  obtain ⟨one, z, hz, H⟩ := l
  exact ⟨one, z, hz, fun f hf u => (h f u (H.tame f hf u)).1, fun f hf u => (H.test f hf u).imp fun x hx => ⟨hx.1, (h f u (H.tame f hf u)).2.trans hx.2⟩, H.closes⟩
theorem Source.Like.through {S S' : Source β} (h : S.Like S') (g : β → γ) : (S.through g).Like (S'.through g) := fun f u t => h (fun x => f (g x)) u t
theorem Source.Like.mean {S S' : Source β} {exact : Bool} {g : β → ℝ} {m : ℝ} (h : S.Like S') (l : S'.Mean exact g m) : S.Mean exact g m := by
  obtain ⟨z, ⟨hz, M⟩, A⟩ := l
  exact ⟨z, ⟨hz, fun c u => ⟨(h _ u (M c u).1).1, (h _ u (M c u).1).2.trans (M c u).2⟩⟩, fun c u => ⟨(h _ u (A c u).1).1, (h _ u (A c u).1).2.trans (A c u).2⟩⟩
/-- What does not depend on what is drawn, if this has a mass. -/
theorem Source.Law.settled [MeasurableSpace β] {S : Source γ} {all exact : Bool} (h : ∃ z, S.Mass exact z) (c : β) : (S.through fun _ => c).Law all exact (some (.dirac c)) := by
  obtain ⟨z, hz, M⟩ := h
  exact ⟨fun _ => rfl, z, hz, fun f _ u => (M (f c) u).1, fun f _ u => ⟨f c, rfl, (M (f c) u).2.trans (congrArg some (mul_comm _ _))⟩, fun P _ f hf => hf.comp (measurable_id.prodMk measurable_const)⟩
theorem Source.Mean.settled {S : Source γ} {exact : Bool} (h : ∃ z, S.Mass exact z) (m : ℝ) : S.Mean exact (fun _ => m) m := by
  obtain ⟨z, hz⟩ := h
  exact ⟨z, hz, fun c u => ⟨(hz.2 (c * m) u).1, (hz.2 (c * m) u).2.trans (congrArg some (by rw [mul_assoc, mul_comm m z]))⟩⟩

/-- The entries of one row, and then those of another one. -/
def spliced (n : ℕ) (E E' : ℕ → Source β) (j : ℕ) : Source β := if j < n then E j else E' (j - n)

private theorem value_same {E E' : ℕ → Source β} {u : ℝ} : ∀ (r j : ℕ) (f : (ℕ → β) → ℝ), (∀ i, j ≤ i → i < j + r → E i = E' i) → value E u r j f = value E' u r j f
  | 0, _, _, _ => rfl
  | r + 1, j, f, h => by
    funext ω
    show Option.getD ((E j).test _ u) 0 = Option.getD ((E' j).test _ u) 0
    rw [h j le_rfl (by omega), value_same r (j+1) f fun i a b => h i (by omega) (by omega)]
private theorem valued_same {E E' : ℕ → Source β} {u : ℝ} : ∀ (r j : ℕ) (f : (ℕ → β) → ℝ), (∀ i, j ≤ i → i < j + r → E i = E' i) → Valued E u r j f → Valued E' u r j f
  | 0, _, _, _, _ => trivial
  | r + 1, j, f, h, v => by
    have e : value E u r (j+1) f = value E' u r (j+1) f := value_same r (j+1) f fun i a b => h i (by omega) (by omega)
    refine ⟨valued_same r (j+1) f (fun i a b => h i (by omega) (by omega)) v.1, fun ω => ?_⟩
    have w := v.2 ω
    rwa [h j le_rfl (by omega), e] at w

/-- The rounds from `n` on are those of the second row. -/
private def over (n : ℕ) (ω ω' : ℕ → β) (i : ℕ) : β := if i < n then ω i else ω' (i - n)
private theorem over_update (n : ℕ) (ω ω' : ℕ → β) (j : ℕ) (v : β) : over n ω (update ω' j v) = update (over n ω ω') (n + j) v := by
  funext i
  unfold over
  by_cases h : i < n
  · rw [if_pos h, update_of_ne (by omega), if_pos h]
  · rw [if_neg h]
    by_cases e : i = n + j
    · subst e; rw [update_self, Nat.add_sub_cancel_left, update_self]
    · rw [update_of_ne e, update_of_ne (by omega), if_neg h]
private theorem value_shift {E : ℕ → Source β} {u : ℝ} (n : ℕ) (f : (ℕ → β) → ℝ) (ω : ℕ → β) : ∀ (r j : ℕ) (ω' : ℕ → β), value E u r (n + j) f (over n ω ω') = value (fun i => E (n + i)) u r j (fun ω' => f (over n ω ω')) ω'
  | 0, _, _ => rfl
  | r + 1, j, ω' => by
    show Option.getD ((E (n + j)).test _ u) 0 = Option.getD ((E (n + j)).test _ u) 0
    refine congrArg (fun g => Option.getD ((E (n + j)).test g u) 0) (funext fun v => ?_)
    rw [← over_update]
    exact value_shift n f ω r (j+1) (update ω' j v)
private theorem valued_shift {E : ℕ → Source β} {u : ℝ} (n : ℕ) (f : (ℕ → β) → ℝ) (ω : ℕ → β) : ∀ (r j : ℕ), Valued E u r (n + j) f → Valued (fun i => E (n + i)) u r j fun ω' => f (over n ω ω')
  | 0, _, _ => trivial
  | r + 1, j, h => by
    refine ⟨valued_shift n f ω r (j+1) h.1, fun ω' => ?_⟩
    have w := h.2 (over n ω ω')
    have e : (fun v => value E u r (n + j + 1) f (update (over n ω ω') (n + j) v)) = fun v => value (fun i => E (n + i)) u r (j+1) (fun ω' => f (over n ω ω')) (update ω' j v) := funext fun v => by
      rw [← over_update]; exact value_shift n f ω r (j+1) (update ω' j v)
    rw [e] at w; exact w
private theorem value_split {E : ℕ → Source β} {u : ℝ} (m : ℕ) (f : (ℕ → β) → ℝ) : ∀ (r j : ℕ) (ω : ℕ → β), value E u (r + m) j f ω = value E u r j (fun ω => value E u m (j + r) f ω) ω
  | 0, _, _ => by rw [Nat.zero_add]; rfl
  | r + 1, j, ω => by
    rw [Nat.add_right_comm]
    show Option.getD ((E j).test _ u) 0 = Option.getD ((E j).test _ u) 0
    refine congrArg (fun g => Option.getD ((E j).test g u) 0) (funext fun v => (value_split m f r (j+1) _).trans ?_)
    rw [Nat.add_right_comm j 1 r]; rfl
private theorem valued_split {E : ℕ → Source β} {u : ℝ} (m : ℕ) (f : (ℕ → β) → ℝ) : ∀ (r j : ℕ), Valued E u (r + m) j f → Valued E u r j (fun ω => value E u m (j + r) f ω) ∧ Valued E u m (j + r) f
  | 0, _, h => by rw [Nat.zero_add] at h; exact ⟨trivial, h⟩
  | r + 1, j, h => by
    rw [Nat.add_right_comm] at h
    obtain ⟨a, b⟩ := valued_split m f r (j+1) h.1
    rw [Nat.add_right_comm j 1 r] at a b
    refine ⟨⟨a, fun ω => ?_⟩, b⟩
    have w := h.2 ω
    have e : (fun v => value E u (r + m) (j+1) f (update ω j v)) = fun v => value E u r (j+1) (fun ω => value E u m (j + r + 1) f ω) (update ω j v) := funext fun v => by
      rw [value_split m f r (j+1), Nat.add_right_comm j 1 r]
    rw [e] at w; exact w

private theorem value_start {E : ℕ → Source β} {u : ℝ} {F : List β → ℝ} : ∀ (r j : ℕ), j + r = n → ∀ ω ω' : ℕ → β, first j ω = first j ω' → value E u r j (fun ω => F (first n ω)) ω = value E u r j (fun ω => F (first n ω)) ω'
  | 0, j, e, ω, ω', h => by obtain rfl : j = n := e; exact congrArg F h
  | r + 1, j, e, ω, ω', h => by
    show Option.getD ((E j).test _ u) 0 = Option.getD ((E j).test _ u) 0
    refine congrArg (fun g => Option.getD ((E j).test g u) 0) (funext fun v => value_start r (j+1) (by omega) _ _ ?_)
    rw [first_next, first_next, h]
private theorem first_over (n m : ℕ) (ω ω' : ℕ → β) : first (n + m) (over n ω ω') = first n ω ++ first m ω' := by
  refine List.ext_getElem? fun i => ?_
  rw [first_get, List.getElem?_append, first_length, first_get, first_get]
  unfold over
  by_cases h : i < n
  · rw [if_pos (by omega), if_pos h, if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]
    by_cases h' : i < n + m
    · rw [if_pos h', if_pos (by omega)]
    · rw [if_neg h', if_neg (by omega)]

variable [Nonempty β] {E E' : ℕ → Source β}
/-- The list of the entries of a row. -/
theorem listed_row : ((Source.fill n E placed).through fun r : Fin n → β => List.ofFn r).Like (Source.fill n E fun xs => xs) := fun f u h => by
  unfold Source.through Source.fill at *
  simp only [placed_list]
  exact ⟨h, trivial⟩
/-- Two rows one behind the other are a long one. -/
theorem listed_joined {Ω Ω' : Type} {S : Source Ω} {S' : Source Ω'} {g : Ω → List β} {g' : Ω' → List β} (long : ∀ x, (g x).length = n) (h : (S.through g).Like (Source.fill n E fun xs => xs)) (h' : (S'.through g').Like (Source.fill m E' fun xs => xs)) :
    ((S.and S').through fun x => g x.1 ++ g' x.2).Like (Source.fill (n + m) (spliced n E E') fun xs => xs) := fun f u t => by
  let o : ℕ → β := fun _ => Classical.choice inferInstance
  have t : Valued (spliced n E E') u (n + m) 0 (fun ω => f (first (n + m) ω)) := t
  obtain ⟨a, b⟩ := valued_split m _ n 0 t
  rw [Nat.zero_add] at a b
  have low : ∀ i, 0 ≤ i → i < 0 + n → spliced n E E' i = E i := fun i _ h => if_pos (by omega)
  have high : (fun i => spliced n E E' (n + i)) = E' := funext fun i => (if_neg (by omega)).trans (congrArg E' (Nat.add_sub_cancel_left n i))
  -- The tests of the second row for the entries of the first one.
  have second (xs : List β) (hx : xs.length = n) : (S'.through g').tame (fun ys => f (xs ++ ys)) u ∧ (S'.through g').test (fun ys => f (xs ++ ys)) u = some (value E' u m 0 (fun ω' => f (xs ++ first m ω')) o) := by
    let ω : ℕ → β := fun i => xs.getD i (Classical.choice inferInstance)
    have e : first n ω = xs := by
      refine List.ext_getElem? fun i => ?_
      rw [first_get]
      split_ifs with k
      · rw [List.getElem?_eq_getElem (by omega)]
        exact congrArg some ((List.getD_eq_getElem?_getD).trans (by rw [List.getElem?_eq_getElem (by omega)]; rfl))
      · rw [List.getElem?_eq_none (by omega)]
    have v := valued_shift n (fun ω => f (first (n + m) ω)) ω m 0 b
    rw [high] at v
    simp only [first_over, e] at v
    exact h' _ u v
  let F (xs : List β) : ℝ := value E' u m 0 (fun ω' => f (xs ++ first m ω')) o
  have tests (ω : ℕ → β) : value (spliced n E E') u m n (fun ω => f (first (n + m) ω)) ω = F (first n ω) := by
    have w : ω = over n ω fun i => ω (n + i) := funext fun i => by
      unfold over
      by_cases k : i < n
      · rw [if_pos k]
      · rw [if_neg k]; exact congrArg ω (by omega)
    have s := value_shift (E := spliced n E E') (u := u) n (fun ω => f (first (n + m) ω)) ω m 0 fun i => ω (n + i)
    rw [← w, high] at s
    refine s.trans ?_
    simp only [first_over]
    exact value_start (F := fun ys => f (first n ω ++ ys)) m 0 (Nat.zero_add m) _ _ rfl
  have here (v : Ω) : S'.test (fun w => f (g v ++ g' w)) u = some (F (g v)) := (second (g v) (long v)).2
  have both : (fun v => (S'.test (fun w => f (g v ++ g' w)) u).getD 0) = fun v => F (g v) := funext fun v => by rw [here]; rfl
  rw [show (fun ω => value (spliced n E E') u m n (fun ω => f (first (n + m) ω)) ω) = fun ω => F (first n ω) from funext tests] at a
  obtain ⟨c, d⟩ := h F u (valued_same n 0 _ low a)
  refine ⟨⟨fun v => ⟨(second (g v) (long v)).1, _, here v⟩, ?_⟩, ?_⟩
  · show S.tame (fun v => (S'.test (fun w => f (g v ++ g' w)) u).getD 0) u
    rw [both]; exact c
  · show S.test (fun v => (S'.test (fun w => f (g v ++ g' w)) u).getD 0) u = some (value _ u (n + m) 0 (fun ω => f (first (n + m) ω)) o)
    rw [both, value_split m _ n 0, Nat.zero_add]
    rw [show (fun ω => value (spliced n E E') u m n (fun ω => f (first (n + m) ω)) ω) = fun ω => F (first n ω) from funext tests, value_same n 0 _ low]
    exact d

variable [MeasurableSpace β] {all exact : Bool}
omit [Nonempty β] in
/-- The law of a long row, if both have entries with the same law. -/
theorem spliced_law {p : ℕ → D β} (h : ∀ j, j < n → (E j).Law all exact (some (p j))) (h' : ∀ j, j < m → (E' j).Law all exact (some (p (n + j)))) : ∀ j, j < n + m → (spliced n E E' j).Law all exact (some (p j)) := fun j hj => by
  unfold spliced
  split_ifs with k
  · exact h j k
  · have := h' (j - n) (by omega)
    rwa [show n + (j - n) = j by omega] at this

omit [Nonempty β] [MeasurableSpace β] in
/-- The same for their means. -/
theorem spliced_mean {g : β → ℝ} {a : ℕ → ℝ} (h : ∀ j, j < n → (E j).Mean exact g (a j)) (h' : ∀ j, j < m → (E' j).Mean exact g (a (n + j))) : ∀ j, j < n + m → (spliced n E E' j).Mean exact g (a j) := fun j hj => by
  unfold spliced
  split_ifs with k
  · exact h j k
  · have := h' (j - n) (by omega)
    rwa [show n + (j - n) = j by omega] at this

omit [Nonempty β] in
theorem measurable_row (n : ℕ) : Measurable fun ω : ℕ → β => row (first n ω) := by
  have e : (fun ω : ℕ → β => row (first n ω)) = fun ω => (n, entries (first n ω)) := funext fun ω => by unfold row; rw [first_length]
  rw [e]
  exact measurable_const.prodMk (measurable_entries n)
/-- The long row as a value. -/
theorem Source.Like.rows {Ω : Type} {S : Source Ω} {g : Ω → List β} {p : ℕ → D β} (l : (S.through g).Like (Source.fill n E fun xs => xs)) (h : ∀ j, j < n → (E j).Law all exact (some (p j))) :
    (S.through fun x => row (g x)).Law all exact (IndependentProduct.independent n p row) := Source.Like.law (l.through row) (Source.Law.fill (measurable_row n) h)
omit [MeasurableSpace β] in
/-- The means of its entries. -/
theorem Source.Like.places {Ω : Type} {S : Source Ω} {g : Ω → List β} {score : β → ℝ} {a : ℕ → ℝ} {i : ℕ} (l : (S.through g).Like (Source.fill n E fun xs => xs)) (hi : i < n) (h : ∀ j, j < n → (E j).Mean exact score (a j)) :
    S.Mean exact (fun x => place score i (row (g x))) (a i) := by
  have here : (Source.fill n E fun xs => xs).Mean exact (fun xs => place score i (row xs)) (a i) := Source.Mean.fill hi (fun ω => place_first score hi _ ω) h
  exact Source.Like.mean (S := S.through g) l here

#qsym_check_axioms Source.Law.settled
#qsym_check_axioms Source.Mean.settled
#qsym_check_axioms Source.Like.rows
#qsym_check_axioms Source.Like.places
#qsym_check_axioms cells_placed
#qsym_check_axioms rest_moves
#qsym_check_axioms joined_list
#qsym_check_axioms joins
#qsym_check_axioms row_joined
#qsym_check_axioms Source.Like.law
#qsym_check_axioms listed_row
#qsym_check_axioms listed_joined
#qsym_check_axioms spliced_law
end QSym.Distribution.Rows
