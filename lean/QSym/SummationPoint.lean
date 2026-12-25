import QSym.Summation
import QSym.Functions

/-! Series whose terms vanish unless a test holds that a single index
satisfies: a·i + c = t for naturals has the solution (t-c)/a where c is at
most t and the difference is a multiple of a, i = t for integers is t, a·i = t
for a natural i and an integer t is t/a where t is a multiple of a. The
series is its term there, whatever the terms at other indices would be without
the test. The two sides of the test are read off the integer term that it
compares with zero, a sum of multiples of the index and of terms without it. -/

set_option linter.unusedSectionVars false
namespace QSym.Summation

/-- The rows of a finite sum are only read below the number of them. -/
theorem range_active {α : Type} [AddCommMonoid α] {f g : ℕ → Option α} {n : Option ℕ}
    (h : ∀ k, Functions.ltN.apply (some k) n = some true → f k = g k) :
    rangeValue (some f) n = rangeValue (some g) n := by
  rcases n with _ | n
  · rfl
  have e : ∀ i ∈ Finset.range n, f i = g i := fun i hi =>
    h i (by simp [Function2.apply, Functions.ltN, Finset.mem_range.mp hi])
  show finite _ f = finite _ g
  unfold finite
  have d : (∀ i ∈ Finset.range n, (f i).isSome) ↔ ∀ i ∈ Finset.range n, (g i).isSome :=
    forall₂_congr (fun i hi => by rw [e i hi])
  simp only [d, Finset.sum_congr rfl (fun i hi => congrArg (Option.getD · 0) (e i hi))]

/-- The integer term is p·i + c less q·i + t. -/
def Split (E : ℕ → Option ℤ) (p q : ℕ) (c t : Option ℕ) : Prop := ∀ i : ℕ,
  E i = Functions.addZ.apply (Functions.castNZ.apply (Functions.addN.apply (some (p * i)) c))
    (Functions.mulZ.apply (some (-1)) (Functions.castNZ.apply (Functions.addN.apply (some (q * i)) t)))

private theorem castN (n : ℕ) : Functions.castNZ.apply (some n) = some (n : ℤ) := by simp [Function1.apply, Functions.castNZ]
private theorem addN_ (m n : ℕ) : Functions.addN.apply (some m) (some n) = some (m + n) := by simp [Function2.apply, Functions.addN]
private theorem mulN_ (m n : ℕ) : Functions.mulN.apply (some m) (some n) = some (m * n) := by simp [Function2.apply, Functions.mulN]
private theorem addZ_ (m n : ℤ) : Functions.addZ.apply (some m) (some n) = some (m + n) := by simp [Function2.apply, Functions.addZ]
private theorem mulZ_ (m n : ℤ) : Functions.mulZ.apply (some m) (some n) = some (m * n) := by simp [Function2.apply, Functions.mulZ]
private theorem castNone : Functions.castNZ.apply none = none := by simp [Function1.apply]
private theorem addNl (x : Option ℕ) : Functions.addN.apply none x = none := by simp [Function2.apply]
private theorem addNr (x : Option ℕ) : Functions.addN.apply x none = none := by cases x <;> simp [Function2.apply]
private theorem mulNl (x : Option ℕ) : Functions.mulN.apply none x = none := by simp [Function2.apply]
private theorem mulNr (x : Option ℕ) : Functions.mulN.apply x none = none := by cases x <;> simp [Function2.apply]
private theorem addZl (x : Option ℤ) : Functions.addZ.apply none x = none := by simp [Function2.apply]
private theorem addZr (x : Option ℤ) : Functions.addZ.apply x none = none := by cases x <;> simp [Function2.apply]
private theorem mulZl (x : Option ℤ) : Functions.mulZ.apply none x = none := by simp [Function2.apply]
private theorem mulZr (x : Option ℤ) : Functions.mulZ.apply x none = none := by cases x <;> simp [Function2.apply]

private theorem split_some {E : ℕ → Option ℤ} {p q c t : ℕ} : Split E p q (some c) (some t) ↔
    ∀ i : ℕ, E i = some (((p * i + c : ℕ) : ℤ) - ((q * i + t : ℕ) : ℤ)) :=
  forall_congr' fun i => by
    rw [addN_, addN_, castN, castN, mulZ_, addZ_, neg_one_mul, ← sub_eq_add_neg]

private theorem split_none {E : ℕ → Option ℤ} {p q : ℕ} {c t : Option ℕ} (h : c = none ∨ t = none) :
    Split E p q c t ↔ ∀ i : ℕ, E i = none :=
  forall_congr' fun i => by
    rcases h with rfl | rfl
    · rw [addNr, castNone, addZl]
    · rw [addNr, castNone, mulZr, addZr]

theorem split_index : Split (fun i => Functions.castNZ.apply (some i)) 1 0 (some 0) (some 0) :=
  split_some.mpr fun i => by rw [castN]; simp

theorem split_natural (x : Option ℕ) : Split (fun _ => Functions.castNZ.apply x) 0 0 x (some 0) := by
  cases x with
  | none => exact (split_none (.inl rfl)).mpr fun _ => castNone
  | some x => exact split_some.mpr fun i => by rw [castN]; simp

theorem split_positive (m : ℕ) {z : ℤ} (h : z = (m : ℤ)) : Split (fun _ => some z) 0 0 (some m) (some 0) :=
  split_some.mpr fun i => by rw [h]; simp

theorem split_negative (m : ℕ) {z : ℤ} (h : z = -(m : ℤ)) : Split (fun _ => some z) 0 0 (some 0) (some m) :=
  split_some.mpr fun i => by rw [h]; simp

theorem split_add {E F : ℕ → Option ℤ} {p q p' q' : ℕ} {c t c' t' : Option ℕ} (h : Split E p q c t) (h' : Split F p' q' c' t') :
    Split (fun i => Functions.addZ.apply (E i) (F i)) (p + p') (q + q') (Functions.addN.apply c c') (Functions.addN.apply t t') := by
  cases c with
  | none =>
    refine (split_none (.inl (addNl _))).mpr fun i => ?_
    show Functions.addZ.apply (E i) (F i) = none
    rw [(split_none (.inl rfl)).mp h i, addZl]
  | some c => cases t with
    | none =>
      refine (split_none (.inr (addNl _))).mpr fun i => ?_
      show Functions.addZ.apply (E i) (F i) = none
      rw [(split_none (.inr rfl)).mp h i, addZl]
    | some t => cases c' with
      | none =>
        refine (split_none (.inl (addNr _))).mpr fun i => ?_
        show Functions.addZ.apply (E i) (F i) = none
        rw [(split_none (.inl rfl)).mp h' i, addZr]
      | some c' => cases t' with
        | none =>
          refine (split_none (.inr (addNr _))).mpr fun i => ?_
          show Functions.addZ.apply (E i) (F i) = none
          rw [(split_none (.inr rfl)).mp h' i, addZr]
        | some t' =>
          rw [addN_, addN_]
          refine split_some.mpr fun i => ?_
          show Functions.addZ.apply (E i) (F i) = _
          rw [split_some.mp h i, split_some.mp h' i, addZ_]
          refine congrArg some ?_
          push_cast; ring

/-- A sum of naturals before it is embedded. -/
theorem split_sum {E F : ℕ → Option ℕ} {p q p' q' : ℕ} {c t c' t' : Option ℕ} (h : Split (fun i => Functions.castNZ.apply (E i)) p q c t)
    (h' : Split (fun i => Functions.castNZ.apply (F i)) p' q' c' t') :
    Split (fun i => Functions.castNZ.apply (Functions.addN.apply (E i) (F i))) (p + p') (q + q')
      (Functions.addN.apply c c') (Functions.addN.apply t t') := by
  have e : (fun i => Functions.castNZ.apply (Functions.addN.apply (E i) (F i))) =
      fun i => Functions.addZ.apply (Functions.castNZ.apply (E i)) (Functions.castNZ.apply (F i)) := by
    funext i
    cases E i with
    | none => rw [addNl, castNone, addZl]
    | some a => cases F i with
      | none => rw [addNr, castNone, addZr]
      | some b => rw [addN_, castN, castN, castN, addZ_]; push_cast; rfl
  rw [e]; exact split_add h h'

theorem split_multiple {E : ℕ → Option ℤ} {p q : ℕ} {c t : Option ℕ} (m : ℕ) {z : ℤ} (hz : z = (m : ℤ)) (h : Split E p q c t) :
    Split (fun i => Functions.mulZ.apply (some z) (E i)) (m * p) (m * q) (Functions.mulN.apply (some m) c) (Functions.mulN.apply (some m) t) := by
  subst hz
  cases c with
  | none =>
    refine (split_none (.inl (mulNr _))).mpr fun i => ?_
    show Functions.mulZ.apply _ (E i) = none
    rw [(split_none (.inl rfl)).mp h i, mulZr]
  | some c => cases t with
    | none =>
      refine (split_none (.inr (mulNr _))).mpr fun i => ?_
      show Functions.mulZ.apply _ (E i) = none
      rw [(split_none (.inr rfl)).mp h i, mulZr]
    | some t =>
      rw [mulN_, mulN_]
      refine split_some.mpr fun i => ?_
      show Functions.mulZ.apply _ (E i) = _
      rw [split_some.mp h i, mulZ_]
      refine congrArg some ?_
      push_cast; ring

theorem split_opposite {E : ℕ → Option ℤ} {p q : ℕ} {c t : Option ℕ} (m : ℕ) {z : ℤ} (hz : z = -(m : ℤ)) (h : Split E p q c t) :
    Split (fun i => Functions.mulZ.apply (some z) (E i)) (m * q) (m * p) (Functions.mulN.apply (some m) t) (Functions.mulN.apply (some m) c) := by
  subst hz
  cases c with
  | none =>
    refine (split_none (.inr (mulNr _))).mpr fun i => ?_
    show Functions.mulZ.apply _ (E i) = none
    rw [(split_none (.inl rfl)).mp h i, mulZr]
  | some c => cases t with
    | none =>
      refine (split_none (.inl (mulNr _))).mpr fun i => ?_
      show Functions.mulZ.apply _ (E i) = none
      rw [(split_none (.inr rfl)).mp h i, mulZr]
    | some t =>
      rw [mulN_, mulN_]
      refine split_some.mpr fun i => ?_
      show Functions.mulZ.apply _ (E i) = _
      rw [split_some.mp h i, mulZ_]
      refine congrArg some ?_
      push_cast; ring

/-- A multiple of a natural before it is embedded. -/
theorem split_times {E : ℕ → Option ℕ} {p q : ℕ} {c t : Option ℕ} (m : ℕ) (h : Split (fun i => Functions.castNZ.apply (E i)) p q c t) :
    Split (fun i => Functions.castNZ.apply (Functions.mulN.apply (some m) (E i))) (m * p) (m * q)
      (Functions.mulN.apply (some m) c) (Functions.mulN.apply (some m) t) := by
  have e : (fun i => Functions.castNZ.apply (Functions.mulN.apply (some m) (E i))) =
      fun i => Functions.mulZ.apply (some (m : ℤ)) (Functions.castNZ.apply (E i)) := by
    funext i
    cases E i with
    | none => rw [mulNr, castNone, mulZr]
    | some a => rw [mulN_, castN, castN, mulZ_]; push_cast; rfl
  rw [e]; exact split_multiple m rfl h

/-- The integer term is a·i + r, for an embedded or an integer index. -/
def Line {ι : Type} (I : ι → Option ℤ) (E : ι → Option ℤ) (a : ℤ) (r : Option ℤ) : Prop := ∀ i, E i = Functions.addZ.apply (Functions.mulZ.apply (some a) (I i)) r

section
variable {ι : Type} {I : ι → Option ℤ} (hI : ∀ i, ∃ x, I i = some x)
include hI

theorem line_index : Line I I 1 (some 0) := fun i => by
  obtain ⟨x, hx⟩ := hI i
  rw [hx, mulZ_, addZ_]; simp

theorem line_constant (r : Option ℤ) : Line I (fun _ => r) 0 r := fun i => by
  obtain ⟨x, hx⟩ := hI i
  cases r with
  | none => rw [addZr]
  | some r => rw [hx, mulZ_, addZ_]; simp

theorem line_add {E F : ι → Option ℤ} {a b : ℤ} {r s : Option ℤ} (h : Line I E a r) (h' : Line I F b s) :
    Line I (fun i => Functions.addZ.apply (E i) (F i)) (a + b) (Functions.addZ.apply r s) := fun i => by
  obtain ⟨x, hx⟩ := hI i
  show Functions.addZ.apply (E i) (F i) = _
  rw [h i, h' i, hx, mulZ_, mulZ_, mulZ_]
  cases r with
  | none => rw [addZr, addZl, addZl, addZr]
  | some r => cases s with
    | none => rw [addZr, addZr, addZr, addZr]
    | some s => simp only [addZ_]; refine congrArg some ?_; ring

theorem line_multiple {E : ι → Option ℤ} {a : ℤ} {r : Option ℤ} (z : ℤ) (h : Line I E a r) :
    Line I (fun i => Functions.mulZ.apply (some z) (E i)) (z * a) (Functions.mulZ.apply (some z) r) := fun i => by
  obtain ⟨x, hx⟩ := hI i
  show Functions.mulZ.apply (some z) (E i) = _
  rw [h i, hx, mulZ_, mulZ_]
  cases r with
  | none => rw [addZr, mulZr, addZr]
  | some r => simp only [addZ_, mulZ_]; refine congrArg some ?_; ring
end

theorem natural_there (i : ℕ) : ∃ x, Functions.castNZ.apply (some i) = some x := ⟨_, castN i⟩
theorem integer_there (i : ℤ) : ∃ x, some i = some x := ⟨_, rfl⟩

/-- An embedded sum is the sum of the embedded. -/
theorem embedded_sum (x y : Option ℕ) : Functions.castNZ.apply (Functions.addN.apply x y) =
    Functions.addZ.apply (Functions.castNZ.apply x) (Functions.castNZ.apply y) := by
  cases x with
  | none => rw [addNl, castNone, addZl]
  | some x => cases y with
    | none => rw [addNr, castNone, addZr]
    | some y => rw [addN_, castN, castN, castN, addZ_]; push_cast; rfl

theorem embedded_times (m : ℕ) (x : Option ℕ) : Functions.castNZ.apply (Functions.mulN.apply (some m) x) =
    Functions.mulZ.apply (some (m : ℤ)) (Functions.castNZ.apply x) := by
  cases x with
  | none => rw [mulNr, castNone, mulZr]
  | some x => rw [mulN_, castN, castN, mulZ_]; push_cast; rfl

theorem line_sum {ι : Type} {I : ι → Option ℤ} (hI : ∀ i, ∃ x, I i = some x) {E F : ι → Option ℕ} {a b : ℤ} {r s : Option ℤ}
    (h : Line I (fun i => Functions.castNZ.apply (E i)) a r) (h' : Line I (fun i => Functions.castNZ.apply (F i)) b s) :
    Line I (fun i => Functions.castNZ.apply (Functions.addN.apply (E i) (F i))) (a + b) (Functions.addZ.apply r s) := fun i => by
  show Functions.castNZ.apply (Functions.addN.apply (E i) (F i)) = _
  rw [embedded_sum]; exact line_add hI h h' i

theorem line_times {ι : Type} {I : ι → Option ℤ} (hI : ∀ i, ∃ x, I i = some x) {E : ι → Option ℕ} {a : ℤ} {r : Option ℤ} (m : ℕ)
    (h : Line I (fun i => Functions.castNZ.apply (E i)) a r) :
    Line I (fun i => Functions.castNZ.apply (Functions.mulN.apply (some m) (E i))) ((m : ℤ) * a) (Functions.mulZ.apply (some (m : ℤ)) r) := fun i => by
  show Functions.castNZ.apply (Functions.mulN.apply (some m) (E i)) = _
  rw [embedded_times]; exact line_multiple hI (m : ℤ) h i

/-- The test that an integer term vanishes. -/
noncomputable abbrev vanishes (x : Option ℤ) : Option Bool := Value.not (Functions.nonzeroZ.apply x)

private theorem vanishes_some (x : ℤ) : vanishes (some x) = some (decide (x = 0)) := by
  by_cases h : x = 0 <;> simp [vanishes, Function1.apply, Functions.nonzeroZ, Value.not, h]
private theorem vanishes_none : vanishes none = none := by simp [vanishes, Function1.apply, Value.not]

variable {ι α : Type} [AddCommMonoid α] [TopologicalSpace α] [T2Space α]

/-- The only term that need not vanish. -/
theorem single_term (weight : α → ℝ) (hw : weight 0 = 0) (S : ι → Option α) (k : ι)
    (h : ∀ i, i ≠ k → S i = some 0) : value weight (some S) = S k := by
  classical
  have e : S = fun i => if i = k then S i else some 0 := by
    funext i; by_cases hi : i = k
    · rw [if_pos hi]
    · rw [if_neg hi]; exact h i hi
  exact (congrArg (fun f => value weight (some f)) e).trans (delta_select weight hw k S)

theorem no_term (weight : α → ℝ) (hw : weight 0 = 0) (S : ι → Option α) (h : ∀ i, S i = some 0) :
    value weight (some S) = some 0 := by
  rw [show S = fun _ => some 0 from funext h]; exact zero weight hw

/-- Terms that vanish where a test is there and does not hold, or that are
masked by it. -/
def Tested (P : ι → Option Bool) (S : ι → Option α) : Prop :=
  (∀ i, Value.mask (Value.not (P i)) (S i) = some 0) ∨ ∃ F : ι → Option α, S = fun i => Value.mask (P i) (F i)

private theorem Tested.off {P : ι → Option Bool} {S : ι → Option α} (h : Tested P S) {i : ι} (hi : P i = some false) : S i = some 0 := by
  rcases h with h | ⟨F, rfl⟩
  · have := h i; rw [hi] at this; exact this
  · show Value.mask (P i) (F i) = some 0; rw [hi]; rfl

private theorem Tested.missing {P : ι → Option Bool} {S : ι → Option α} (h : Tested P S) (weight : α → ℝ) (i : ι) (hi : ∀ i, P i = none) :
    value weight (some S) = none := by
  rcases h with h | ⟨F, rfl⟩
  · have := h i; rw [hi i] at this; exact Option.noConfusion this
  · exact undefined_term weight _ i (by show Value.mask (P i) (F i) = none; rw [hi i]; rfl)

theorem tested_mask (P : ι → Option Bool) (F : ι → Option α) : Tested P (fun i => Value.mask (P i) (F i)) := .inr ⟨F, rfl⟩

private theorem linear_core (weight : α → ℝ) (hw : weight 0 = 0) (S : ℕ → Option α) {P : ℕ → Option Bool} (hS : Tested P S) (a : ℕ) (ha : a ≠ 0)
    (c t : Option ℕ) (hP : ∀ i, P i = c.bind fun c => t.bind fun t => some (decide (a * i + c = t))) :
    value weight (some S) = Value.mask (Functions.leN.apply c t)
      ((Functions.divN.apply (Functions.subN.apply t c) (some a)).bind S) := by
  cases c with
  | none =>
    rw [hS.missing weight 0 hP]; cases t <;> simp [Function2.apply, Functions.leN, Value.mask]
  | some c => cases t with
    | none => rw [hS.missing weight 0 hP]; simp [Function2.apply, Functions.leN, Value.mask]
    | some t =>
      have off : ∀ i, a * i + c ≠ t → S i = some 0 := fun i hi =>
        hS.off ((hP i).trans (congrArg some (decide_eq_false hi)))
      by_cases hc : c ≤ t
      · have hl : Functions.leN.apply (some c) (some t) = some true := by simp [Function2.apply, Functions.leN, hc]
        have hs : Functions.subN.apply (some t) (some c) = some (t - c) := by simp [Function2.apply, Functions.subN, hc]
        have hd : Functions.divN.apply (some (t - c)) (some a) = some ((t - c) / a) := by
          rw [show Functions.divN.apply (some (t - c)) (some a) = some (Nat.div (t - c) a) by simp [Function2.apply, Functions.divN, ha]]; rfl
        rw [hl, hs, hd]
        refine single_term weight hw S ((t - c) / a) (fun i hi => off i (fun e => hi ?_))
        rw [show t - c = a * i by omega, Nat.mul_div_cancel_left i (Nat.pos_of_ne_zero ha)]
      · have hl : Functions.leN.apply (some c) (some t) = some false := by simp [Function2.apply, Functions.leN, hc]
        rw [hl]; exact no_term weight hw S (fun i => off i (by omega))

private theorem split_test {E : ℕ → Option ℤ} {a : ℕ} {c t : Option ℕ} (h : Split E a 0 c t) (i : ℕ) :
    vanishes (E i) = c.bind fun c => t.bind fun t => some (decide (a * i + c = t)) := by
  cases c with
  | none => rw [(split_none (.inl rfl)).mp h i, vanishes_none]; rfl
  | some c => cases t with
    | none => rw [(split_none (.inr rfl)).mp h i, vanishes_none]; rfl
    | some t =>
      rw [split_some.mp h i, vanishes_some]
      refine congrArg some (decide_eq_decide.mpr ?_)
      constructor <;> intro h <;> push_cast at * <;> omega

private theorem split_test' {E : ℕ → Option ℤ} {a : ℕ} {c t : Option ℕ} (h : Split E 0 a t c) (i : ℕ) :
    vanishes (E i) = c.bind fun c => t.bind fun t => some (decide (a * i + c = t)) := by
  cases c with
  | none => rw [(split_none (.inr rfl)).mp h i, vanishes_none]; rfl
  | some c => cases t with
    | none => rw [(split_none (.inl rfl)).mp h i, vanishes_none]; rfl
    | some t =>
      rw [split_some.mp h i, vanishes_some]
      refine congrArg some (decide_eq_decide.mpr ?_)
      constructor <;> intro h <;> push_cast at * <;> omega

/-- The two readings of a test on an index, by the sign of its multiple. -/
def Linear (E : ℕ → Option ℤ) (a : ℕ) (c t : Option ℕ) : Prop := Split E a 0 c t ∨ Split E 0 a t c

private theorem Linear.test {E : ℕ → Option ℤ} {a : ℕ} {c t : Option ℕ} (h : Linear E a c t) (i : ℕ) :
    vanishes (E i) = c.bind fun c => t.bind fun t => some (decide (a * i + c = t)) :=
  h.elim (fun h => split_test h i) (fun h => split_test' h i)

/-- The terms without the test, where it holds. -/
def Freed (P : ι → Option Bool) (S F : ι → Option α) : Prop := ∀ i, P i = some true → S i = F i

theorem freed_mask (P : ι → Option Bool) (F : ι → Option α) : Freed P (fun i => Value.mask (P i) (F i)) F := fun i h => by
  show Value.mask (P i) (F i) = F i
  rw [h]; rfl

/-- The terms of a series where a·i + c is not t vanish. -/
theorem multiple_point (weight : α → ℝ) (hw : weight 0 = 0) (S F : ℕ → Option α) {E : ℕ → Option ℤ} (hS : Tested (fun i => vanishes (E i)) S)
    (hF : Freed (fun i => vanishes (E i)) S F) (a : ℕ) (ha : a ≠ 0) (c t : Option ℕ) (hE : Linear E a c t) :
    value weight (some S) = Value.mask (Functions.leN.apply c t)
      ((Functions.divN.apply (Functions.subN.apply t c) (some a)).bind fun i => Value.mask (vanishes (E i)) (F i)) := by
  rw [linear_core weight hw S hS a ha c t hE.test]
  cases c with
  | none => cases t <;> simp [Function2.apply, Functions.leN, Value.mask]
  | some c => cases t with
    | none => simp [Function2.apply, Functions.leN, Value.mask]
    | some t =>
      cases h : Functions.divN.apply (Functions.subN.apply (some t) (some c)) (some a) with
      | none => rfl
      | some q =>
        refine congrArg _ ?_
        show S q = Value.mask (vanishes (E q)) (F q)
        have hq : vanishes (E q) = some (decide (a * q + c = t)) := hE.test q
        by_cases e : a * q + c = t
        · have h1 : vanishes (E q) = some true := hq.trans (congrArg some (decide_eq_true e))
          rw [hF q h1, h1]; rfl
        · have h1 : vanishes (E q) = some false := hq.trans (congrArg some (decide_eq_false e))
          rw [hS.off h1, h1]; rfl

/-- The terms of a series where i + c is not t vanish. -/
theorem shifted_point (weight : α → ℝ) (hw : weight 0 = 0) (S F : ℕ → Option α) {E : ℕ → Option ℤ} (hS : Tested (fun i => vanishes (E i)) S)
    (hF : Freed (fun i => vanishes (E i)) S F) (c t : Option ℕ) (hE : Linear E 1 c t) :
    value weight (some S) = Value.mask (Functions.leN.apply c t) ((Functions.subN.apply t c).bind F) := by
  rw [linear_core weight hw S hS 1 one_ne_zero c t hE.test]
  cases c with
  | none => cases t <;> simp [Function2.apply, Functions.leN, Value.mask]
  | some c => cases t with
    | none => simp [Function2.apply, Functions.leN, Value.mask]
    | some t =>
      by_cases hc : c ≤ t
      · have hs : Functions.subN.apply (some t) (some c) = some (t - c) := by simp [Function2.apply, Functions.subN, hc]
        have hd : Functions.divN.apply (some (t - c)) (some 1) = some (t - c) := by
          rw [show Functions.divN.apply (some (t - c)) (some 1) = some (Nat.div (t - c) 1) by simp [Function2.apply, Functions.divN]]
          exact congrArg some (Nat.div_one _)
        rw [hs, hd]
        refine congrArg _ ?_
        show S (t - c) = F (t - c)
        exact hF _ ((hE.test (t - c)).trans (congrArg some (decide_eq_true (show 1 * (t - c) + c = t by omega))))
      · have hl : Functions.leN.apply (some c) (some t) = some false := by simp [Function2.apply, Functions.leN, hc]
        rw [hl]; rfl

/-- Where the index is t, for integers that are its opposite term or the term. -/
def Solved {ι : Type} (I : ι → Option ℤ) (E : ι → Option ℤ) (t : Option ℤ) : Prop :=
  (∃ r, Line I E 1 r ∧ t = Functions.mulZ.apply (some (-1)) r) ∨ Line I E (-1) t

theorem solved_plain {ι : Type} {I : ι → Option ℤ} {E : ι → Option ℤ} {r : Option ℤ} (h : Line I E 1 r) :
    Solved I E (Functions.mulZ.apply (some (-1)) r) := .inl ⟨r, h, rfl⟩
theorem solved_opposite {ι : Type} {I : ι → Option ℤ} {E : ι → Option ℤ} {t : Option ℤ} (h : Line I E (-1) t) : Solved I E t := .inr h

private theorem Solved.test {ι : Type} {I : ι → Option ℤ} {E : ι → Option ℤ} {t : Option ℤ} (h : Solved I E t) {i : ι} {x : ℤ} (hx : I i = some x) :
    vanishes (E i) = t.bind fun t => some (decide (x = t)) := by
  rcases h with ⟨r, h, rfl⟩ | h
  · rw [h i, hx, mulZ_]
    cases r with
    | none => rw [addZr, mulZr, vanishes_none]; rfl
    | some r =>
      rw [addZ_, mulZ_, vanishes_some]
      exact congrArg some (decide_eq_decide.mpr (by constructor <;> intro h <;> omega))
  · rw [h i, hx, mulZ_]
    cases t with
    | none => rw [addZr, vanishes_none]; rfl
    | some t =>
      rw [addZ_, vanishes_some]
      exact congrArg some (decide_eq_decide.mpr (by constructor <;> intro h <;> omega))

/-- The terms of a series over the integers vanish where the index is not t. -/
theorem integer_point (weight : α → ℝ) (hw : weight 0 = 0) (S F : ℤ → Option α) {E : ℤ → Option ℤ} (hS : Tested (fun i => vanishes (E i)) S)
    (hF : Freed (fun i => vanishes (E i)) S F) (t : Option ℤ) (hE : Solved (fun i => some i) E t) : value weight (some S) = t.bind F := by
  cases t with
  | none => exact hS.missing weight 0 (fun i => hE.test rfl)
  | some t =>
    rw [single_term weight hw S t (fun i hi => hS.off ((hE.test rfl).trans (congrArg some (decide_eq_false hi))))]
    exact hF t ((hE.test rfl).trans (congrArg some (decide_eq_true rfl)))

private theorem floor_there (m : ℕ) : Functions.floorN.apply (Functions.castQR.apply (Functions.castZQ.apply (some (m : ℤ)))) = some m := by
  simp [Function1.apply, Functions.castZQ, Functions.castQR, Functions.floorN]

/-- The terms of a series over the naturals vanish where the index is not the
integer t. -/
theorem natural_point (weight : α → ℝ) (hw : weight 0 = 0) (S F : ℕ → Option α) {E : ℕ → Option ℤ} (hS : Tested (fun i => vanishes (E i)) S)
    (hF : Freed (fun i => vanishes (E i)) S F) (t : Option ℤ) (hE : Solved (fun i : ℕ => Functions.castNZ.apply (some i)) E t) :
    value weight (some S) = Value.mask (Functions.leZ.apply (some 0) t)
      ((Functions.floorN.apply (Functions.castQR.apply (Functions.castZQ.apply t))).bind F) := by
  cases t with
  | none =>
    rw [hS.missing weight 0 (fun i => hE.test (castN i))]; simp [Function2.apply, Functions.leZ, Value.mask]
  | some t =>
    have off : ∀ i : ℕ, (i : ℤ) ≠ t → S i = some 0 := fun i hi =>
      hS.off ((hE.test (castN i)).trans (congrArg some (decide_eq_false hi)))
    by_cases ht : 0 ≤ t
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le ht
      have hl : Functions.leZ.apply (some 0) (some ((m : ℕ) : ℤ)) = some true := by simp [Function2.apply, Functions.leZ]
      rw [hl, floor_there, single_term weight hw S m (fun i hi => off i (fun e => hi (Int.ofNat.inj e)))]
      exact hF m ((hE.test (castN m)).trans (congrArg some (decide_eq_true rfl)))
    · have hl : Functions.leZ.apply (some 0) (some t) = some false := by simp [Function2.apply, Functions.leZ, ht]
      rw [hl]; exact no_term weight hw S (fun i => off i (by omega))

/-- Where a·i is t, for a natural index and an integer that is the opposite term
or the term. -/
def Solving (E : ℕ → Option ℤ) (a : ℕ) (t : Option ℤ) : Prop :=
  (∃ r, Line (fun i : ℕ => Functions.castNZ.apply (some i)) E (a : ℤ) r ∧ t = Functions.mulZ.apply (some (-1)) r) ∨
    Line (fun i : ℕ => Functions.castNZ.apply (some i)) E (-(a : ℤ)) t

theorem solving_plain {E : ℕ → Option ℤ} {a : ℕ} {z : ℤ} {r : Option ℤ} (hz : z = (a : ℤ))
    (h : Line (fun i : ℕ => Functions.castNZ.apply (some i)) E z r) : Solving E a (Functions.mulZ.apply (some (-1)) r) := .inl ⟨r, hz ▸ h, rfl⟩
theorem solving_opposite {E : ℕ → Option ℤ} {a : ℕ} {z : ℤ} {t : Option ℤ} (hz : z = -(a : ℤ))
    (h : Line (fun i : ℕ => Functions.castNZ.apply (some i)) E z t) : Solving E a t := .inr (hz ▸ h)

private theorem Solving.test {E : ℕ → Option ℤ} {a : ℕ} {t : Option ℤ} (h : Solving E a t) (i : ℕ) :
    vanishes (E i) = t.bind fun t => some (decide ((a : ℤ) * i = t)) := by
  have hx : (fun i : ℕ => Functions.castNZ.apply (some i)) i = some (i : ℤ) := castN i
  rcases h with ⟨r, h, rfl⟩ | h
  · rw [h i, hx, mulZ_]
    cases r with
    | none => rw [addZr, mulZr, vanishes_none]; rfl
    | some r =>
      rw [addZ_, mulZ_, vanishes_some]
      exact congrArg some (decide_eq_decide.mpr (by constructor <;> intro h <;> linarith))
  · rw [h i, hx, mulZ_]
    cases t with
    | none => rw [addZr, vanishes_none]; rfl
    | some t =>
      rw [addZ_, vanishes_some]
      exact congrArg some (decide_eq_decide.mpr (by constructor <;> intro h <;> linarith))

/-- The terms of a series over the naturals vanish where a·i is not the integer t. -/
theorem line_point (weight : α → ℝ) (hw : weight 0 = 0) (S F : ℕ → Option α) {E : ℕ → Option ℤ} (hS : Tested (fun i => vanishes (E i)) S)
    (hF : Freed (fun i => vanishes (E i)) S F) (a : ℕ) (ha : a ≠ 0) (t : Option ℤ) (hE : Solving E a t) :
    value weight (some S) = (Functions.divN.apply (Functions.floorN.apply (Functions.castQR.apply (Functions.castZQ.apply t))) (some a)).bind
      fun i => Value.mask (vanishes (E i)) (F i) := by
  cases t with
  | none =>
    rw [hS.missing weight 0 (fun i => hE.test i)]; simp [Function1.apply, Function2.apply]
  | some t =>
    have hd : ∀ m : ℕ, Functions.divN.apply (some m) (some a) = some (m / a) := fun m => by
      rw [show Functions.divN.apply (some m) (some a) = some (Nat.div m a) by simp [Function2.apply, Functions.divN, ha]]; rfl
    have off : ∀ i : ℕ, (a : ℤ) * i ≠ t → S i = some 0 := fun i hi =>
      hS.off ((hE.test i).trans (congrArg some (decide_eq_false hi)))
    -- The term at any index is the tested one there.
    have here : ∀ q : ℕ, S q = Value.mask (vanishes (E q)) (F q) := fun q => by
      by_cases e : (a : ℤ) * q = t
      · have h1 : vanishes (E q) = some true := (hE.test q).trans (congrArg some (decide_eq_true e))
        rw [hF q h1, h1]; rfl
      · have h1 : vanishes (E q) = some false := (hE.test q).trans (congrArg some (decide_eq_false e))
        rw [off q e, h1]; rfl
    by_cases ht : 0 ≤ t
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le ht
      rw [floor_there, hd]
      show _ = Value.mask (vanishes (E (m / a))) (F (m / a))
      rw [← here]
      refine single_term weight hw S (m / a) (fun i hi => off i (fun e => hi ?_))
      have e' : a * i = m := by exact_mod_cast e
      rw [← e', Nat.mul_div_cancel_left i (Nat.pos_of_ne_zero ha)]
    · have hf : Functions.floorN.apply (Functions.castQR.apply (Functions.castZQ.apply (some t))) = some 0 := by
        have : ((t : ℤ) : ℝ) ≤ 0 := by exact_mod_cast (not_le.mp ht).le
        simp [Function1.apply, Functions.castZQ, Functions.castQR, Functions.floorN, Nat.floor_of_nonpos this]
      have none_ : ∀ i : ℕ, (a : ℤ) * i ≠ t := fun i e => ht (e ▸ by positivity)
      rw [hf, hd]
      show _ = Value.mask (vanishes (E (0 / a))) (F (0 / a))
      rw [Nat.zero_div, ← here, off 0 (none_ 0)]
      exact no_term weight hw S (fun i => off i (none_ i))

end QSym.Summation
