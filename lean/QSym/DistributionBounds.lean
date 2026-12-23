import QSym.DistributionCoordinateInterval

/-! Several bounds of the axis on one side. A guard is a conjunction of
comparisons, evaluated from the left, or as many nested masks: a bound whose
term is missing makes the weight missing only where the comparisons before it
hold. So a bound leaves the guard by a case distinction on the order of the
two terms on its side, and that distinction is under the mask of the bounds
before it wherever those can exclude every point.

Two bounds on one side at the front: a half-line is never empty, and the
observation is the sum of the two cases. A third bound after a lower and an
upper one: the two cases are under the mask of the order of those two. What
the masks hide, the rest of the guard with the value, is arbitrary, and each
case is an observation with one bound less. These are equations of partial
values for every definedness pattern of the terms and of the observations. -/
noncomputable section
namespace QSym.Distribution.StepSource
open MeasureTheory Set

/-- A bound of the axis by a partial value, from below or from above. -/
def axisBound (lower strict : Bool) (t : Option ℝ) (x : ℝ) : Option Bool :=
  match lower with
  | true => compare strict t (some x)
  | false => compare strict (some x) t

/-- Of two bounds on one side, the first implies the second. -/
def boundImplies (lower s₁ s₂ : Bool) (t₁ t₂ : Option ℝ) : Option Bool :=
  match lower with
  | true => compare (!s₁ && s₂) t₂ t₁
  | false => compare (!s₁ && s₂) t₁ t₂

/-- The negation: then the second implies the first. -/
def boundImplied (lower s₁ s₂ : Bool) (t₁ t₂ : Option ℝ) : Option Bool :=
  match lower with
  | true => compare (s₁ || !s₂) t₁ t₂
  | false => compare (s₁ || !s₂) t₂ t₁

/-- A bound and one on the other side leave a point between them. -/
def boundsMeet (lower s₁ s₂ : Bool) (t₁ t₂ : Option ℝ) : Option Bool :=
  match lower with
  | true => compare (s₁ || s₂) t₁ t₂
  | false => compare (s₁ || s₂) t₂ t₁

private def holds (s : Bool) (a b : ℝ) : Prop := if s = true then a < b else a ≤ b

private instance (s : Bool) (a b : ℝ) : Decidable (holds s a b) := by
  unfold holds; infer_instance

private theorem compare_real (s : Bool) (a b : ℝ) :
    compare s (some a) (some b) = some (decide (holds s a b)) := by
  cases s <;> simp [compare, Value.lt, Value.le, holds]

private theorem compare_missing_left (s : Bool) (b : Option ℝ) : compare s none b = none := by
  cases s <;> rfl

private theorem compare_missing_right (s : Bool) (a : Option ℝ) : compare s a none = none := by
  cases s <;> cases a <;> rfl

/-- A comparison is that of the difference of its sides with zero, and is
missing exactly where that is: where a side is missing. So a comparison with
the axis on both sides is one with the axis on one side. -/
theorem compare_difference (σ : Bool) (a b : Option ℝ) {m z : Option ℝ}
    (hm : m = some (Numeric.denote (s := .real) (-1 : ℚ)))
    (hz : z = some (Numeric.denote (s := .real) (0 : ℚ))) :
    compare σ a b = compare σ (Value.add a (Value.mul m b)) z := by
  subst hm hz
  rcases a with _ | a
  · rw [compare_missing_left]
    exact (compare_missing_left σ _).symm
  rcases b with _ | b
  · rw [compare_missing_right]
    exact (compare_missing_left σ _).symm
  have hm1 : (Numeric.denote (s := .real) (-1 : ℚ)) = (-1 : ℝ) := by simp [Numeric.denote]
  have hzero : (Numeric.denote (s := .real) (0 : ℚ)) = (0 : ℝ) := by simp [Numeric.denote]
  rw [hm1, hzero]
  show compare σ (some a) (some b) = compare σ (some (a + -1 * b)) (some 0)
  rw [compare_real, compare_real]
  congr 1
  apply decide_eq_decide.2
  cases σ <;> simp only [holds, Bool.false_eq_true, if_false, if_true] <;>
    constructor <;> intro h <;> linarith

/-- A point satisfies a bound. -/
private def meets (lower s : Bool) (a x : ℝ) : Prop :=
  if lower = true then holds s a x else holds s x a

private instance (lower s : Bool) (a x : ℝ) : Decidable (meets lower s a x) := by
  unfold meets; infer_instance

private theorem axisBound_real (lower s : Bool) (a x : ℝ) :
    axisBound lower s (some a) x = some (decide (meets lower s a x)) := by
  cases lower <;> simp [axisBound, compare_real, meets]

private theorem axisBound_missing (lower s : Bool) (x : ℝ) : axisBound lower s none x = none := by
  cases lower
  · exact compare_missing_right s _
  · exact compare_missing_left s _

private theorem meets_beyond (lower s : Bool) (a : ℝ) : ∃ x, meets lower s a x := by
  cases lower
  · exact ⟨a - 1, by cases s <;> simp [meets, holds]⟩
  · exact ⟨a + 1, by cases s <;> simp [meets, holds]⟩

private def implies (lower s₁ s₂ : Bool) (a b : ℝ) : Prop :=
  if lower = true then holds (!s₁ && s₂) b a else holds (!s₁ && s₂) a b

private instance (lower s₁ s₂ : Bool) (a b : ℝ) : Decidable (implies lower s₁ s₂ a b) := by
  unfold implies; infer_instance

private theorem boundImplies_real (lower s₁ s₂ : Bool) (a b : ℝ) :
    boundImplies lower s₁ s₂ (some a) (some b) = some (decide (implies lower s₁ s₂ a b)) := by
  cases lower <;> simp [boundImplies, compare_real, implies]

private theorem decide_lt_not_le (a b : ℝ) : decide (b < a) = !decide (a ≤ b) := by
  by_cases h : a ≤ b
  · simp [h, not_lt.2 h]
  · simp [h, not_le.1 h]

private theorem decide_le_not_lt (a b : ℝ) : decide (b ≤ a) = !decide (a < b) := by
  by_cases h : a < b
  · simp [h, not_le.2 h]
  · simp [h, not_lt.1 h]

private theorem boundImplied_real (lower s₁ s₂ : Bool) (a b : ℝ) :
    boundImplied lower s₁ s₂ (some a) (some b) = some (!decide (implies lower s₁ s₂ a b)) := by
  cases lower <;> cases s₁ <;> cases s₂ <;> simp [boundImplied, compare_real, implies, holds] <;>
    first | exact decide_lt_not_le _ _ | exact decide_le_not_lt _ _

private theorem boundImplies_missing_left (lower s₁ s₂ : Bool) (t : Option ℝ) :
    boundImplies lower s₁ s₂ none t = none := by
  cases lower
  · exact compare_missing_left _ _
  · exact compare_missing_right _ _

private theorem boundImplies_missing_right (lower s₁ s₂ : Bool) (t : Option ℝ) :
    boundImplies lower s₁ s₂ t none = none := by
  cases lower
  · exact compare_missing_right _ _
  · exact compare_missing_left _ _

private theorem meets_of_implies {lower s₁ s₂ : Bool} {a b x : ℝ}
    (h : implies lower s₁ s₂ a b) (hx : meets lower s₁ a x) : meets lower s₂ b x := by
  revert h hx
  cases lower <;> cases s₁ <;> cases s₂ <;> simp only [implies, meets, holds] <;> intro h hx <;>
    simp at h hx ⊢ <;> linarith

private theorem meets_of_not_implies {lower s₁ s₂ : Bool} {a b x : ℝ}
    (h : ¬ implies lower s₁ s₂ a b) (hx : meets lower s₂ b x) : meets lower s₁ a x := by
  revert h hx
  cases lower <;> cases s₁ <;> cases s₂ <;> simp only [implies, meets, holds] <;> intro h hx <;>
    simp at h hx ⊢ <;> linarith

private def between (lower s₁ s₂ : Bool) (a b : ℝ) : Prop :=
  if lower = true then holds (s₁ || s₂) a b else holds (s₁ || s₂) b a

private instance (lower s₁ s₂ : Bool) (a b : ℝ) : Decidable (between lower s₁ s₂ a b) := by
  unfold between; infer_instance

private theorem boundsMeet_real (lower s₁ s₂ : Bool) (a b : ℝ) :
    boundsMeet lower s₁ s₂ (some a) (some b) = some (decide (between lower s₁ s₂ a b)) := by
  cases lower <;> simp [boundsMeet, compare_real, between]

private theorem boundsMeet_missing_left (lower s₁ s₂ : Bool) (t : Option ℝ) :
    boundsMeet lower s₁ s₂ none t = none := by
  cases lower
  · exact compare_missing_right _ _
  · exact compare_missing_left _ _

private theorem boundsMeet_missing_right (lower s₁ s₂ : Bool) (t : Option ℝ) :
    boundsMeet lower s₁ s₂ t none = none := by
  cases lower
  · exact compare_missing_left _ _
  · exact compare_missing_right _ _

private theorem meets_between {lower s₁ s₂ : Bool} {a b : ℝ} (h : between lower s₁ s₂ a b) :
    meets lower s₁ a ((a + b) / 2) ∧ meets (!lower) s₂ b ((a + b) / 2) := by
  revert h
  cases lower <;> cases s₁ <;> cases s₂ <;> simp only [between, meets, holds] <;> intro h <;>
    simp at h ⊢ <;> constructor <;> linarith

private theorem between_of_meets {lower s₁ s₂ : Bool} {a b x : ℝ}
    (h₁ : meets lower s₁ a x) (h₂ : meets (!lower) s₂ b x) : between lower s₁ s₂ a b := by
  revert h₁ h₂
  cases lower <;> cases s₁ <;> cases s₂ <;> simp only [between, meets, holds] <;> intro h₁ h₂ <;>
    simp at h₁ h₂ ⊢ <;> linarith

private theorem mask_implied {p q : Prop} [Decidable p] [Decidable q] (h : p → q)
    (v : Option ℝ) :
    Value.mask (some (decide p)) (Value.mask (some (decide q)) v) =
      Value.mask (some (decide p)) v := by
  by_cases hp : p
  · simp [hp, h hp, Value.mask]
  · simp [hp, Value.mask]

private theorem mask_implying {p q : Prop} [Decidable p] [Decidable q] (h : q → p)
    (v : Option ℝ) :
    Value.mask (some (decide p)) (Value.mask (some (decide q)) v) =
      Value.mask (some (decide q)) v := by
  by_cases hq : q
  · simp [hq, h hq, Value.mask]
  · by_cases hp : p <;> simp [hp, hq, Value.mask]

private theorem mask_implied_far {p q s : Prop} [Decidable p] [Decidable q] [Decidable s]
    (h : p → s) (v : Option ℝ) :
    Value.mask (some (decide p)) (Value.mask (some (decide q)) (Value.mask (some (decide s)) v)) =
      Value.mask (some (decide p)) (Value.mask (some (decide q)) v) := by
  by_cases hp : p
  · simp [hp, h hp, Value.mask]
  · simp [hp, Value.mask]

private theorem mask_implying_far {p q s : Prop} [Decidable p] [Decidable q] [Decidable s]
    (h : s → p) (v : Option ℝ) :
    Value.mask (some (decide p)) (Value.mask (some (decide q)) (Value.mask (some (decide s)) v)) =
      Value.mask (some (decide s)) (Value.mask (some (decide q)) v) := by
  by_cases hs : s
  · simp [hs, h hs, Value.mask]
  · by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq, hs, Value.mask]

/-- A guard as the conjunction of a list of guards, in their order. -/
def Conjunction (g : Option Bool) (ps : List (Option Bool)) : Prop :=
  g = ps.foldr Value.and (some true)

theorem Conjunction.one (p : Option Bool) : Conjunction p [p] := by
  rcases p with _ | _ | _ <;> rfl

theorem Conjunction.cons (p : Option Bool) {g : Option Bool} {ps : List (Option Bool)}
    (h : Conjunction g ps) : Conjunction (Value.and p g) (p :: ps) := by
  unfold Conjunction at h ⊢
  rw [h]
  rfl

/-- A conjunction is associative for every definedness pattern: it is
evaluated from the left however it is nested. -/
theorem Conjunction.and {g h : Option Bool} {ps qs : List (Option Bool)}
    (hg : Conjunction g ps) (hh : Conjunction h qs) :
    Conjunction (Value.and g h) (ps ++ qs) := by
  unfold Conjunction at *
  subst hg hh
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    show Value.and (Value.and p (ps.foldr Value.and (some true))) _ =
      Value.and p ((ps ++ qs).foldr Value.and (some true))
    rw [← ih]
    rcases p with _ | _ | _ <;> rfl

/-- The mask of a conjunction is the masks of its guards in their order. -/
theorem Conjunction.mask {α : Type} [Zero α] {g : Option Bool} {ps : List (Option Bool)}
    (h : Conjunction g ps) (v : Option α) : Value.mask g v = ps.foldr Value.mask v := by
  unfold Conjunction at h
  subst h
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    show Value.mask (Value.and p _) v = Value.mask p _
    rw [← ih, mask_mask]

/-- A partial value as the masks of a list of guards, in their order, around
what they hide. -/
def Masks (w : Option ℝ) (ps : List (Option Bool)) (r : Option ℝ) : Prop :=
  w = ps.foldr Value.mask r

theorem Masks.value (v : Option ℝ) : Masks v [] v := rfl

/-- A mask of a value that is such masks itself. -/
theorem Masks.mask {g : Option Bool} {ps qs : List (Option Bool)} {v r : Option ℝ}
    (hg : Conjunction g ps) (hv : Masks v qs r) : Masks (Value.mask g v) (ps ++ qs) r := by
  unfold Masks at *
  rw [hg.mask, hv, List.foldr_append]

/-- The cast of a bracket: the masks are around the cast of what it masks. -/
theorem Masks.bracket {g : Option Bool} {ps : List (Option Bool)} (hg : Conjunction g ps)
    (n : Option ℕ) :
    Masks (Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply (Value.mask g n))))
      ps (Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply n))) := by
  unfold Masks
  rw [hg.mask]
  clear hg
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    show Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply (Value.mask p _))) =
      Value.mask p _
    rw [cast_mask, ih]

/-- The same for the bracket of an integer below two casts and of a rational
below one. -/
theorem Masks.bracket_integer {g : Option Bool} {ps : List (Option Bool)}
    (hg : Conjunction g ps) (z : Option ℤ) :
    Masks (Functions.castQR.apply (Functions.castZQ.apply (Value.mask g z)))
      ps (Functions.castQR.apply (Functions.castZQ.apply z)) := by
  unfold Masks
  rw [hg.mask]
  clear hg
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    show Functions.castQR.apply (Functions.castZQ.apply (Value.mask p _)) = Value.mask p _
    rw [cast_mask_integer, ih]

theorem Masks.bracket_rational {g : Option Bool} {ps : List (Option Bool)}
    (hg : Conjunction g ps) (q : Option ℚ) :
    Masks (Functions.castQR.apply (Value.mask g q)) ps (Functions.castQR.apply q) := by
  unfold Masks
  rw [hg.mask]
  clear hg
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    show Functions.castQR.apply (Value.mask p _) = Value.mask p _
    rw [cast_mask_rational, ih]

/-- A mask under the guard of its domain: a comparison takes its negation
along, around the mask of the rest under the rest of the domain. -/
theorem Masks.under (s : Bool) (a b : Option ℝ) {g d : Option Bool} {v r : Option ℝ}
    {ps : List (Option Bool)} (h : Masks (Binding.guardValue d (Value.mask g v)) ps r) :
    Masks (Binding.guardValue (Value.or (compare (!s) b a) d)
      (Value.mask (Value.and (compare s a b) g) v)) (compare s a b :: ps) r := by
  unfold Masks at *
  rw [mask_domain_split, h]
  rfl

/-- The last comparison of such a mask: around the value under its domain. -/
theorem Masks.under_last (s : Bool) (a b : Option ℝ) (q : Option Bool) (v : Option ℝ) :
    Masks (Binding.guardValue (Value.or (compare (!s) b a) q) (Value.mask (compare s a b) v))
      [compare s a b] (Binding.guardValue q v) :=
  (MaskDomain.last s a b).mask v

/-- An observation is missing where its weight is missing at a point. -/
theorem partialIntegral_missing {f : ℝ → Option ℝ} {x : ℝ} (h : f x = none) :
    partialIntegral volume f = none := by
  apply if_neg
  intro hd
  obtain ⟨v, hv⟩ := hd.1 x
  rw [h] at hv
  cases hv

private theorem zero_observation (f : ℝ → Option ℝ) (h : ∀ x, f x = some 0) :
    partialIntegral volume f = some 0 := by
  rw [funext h, partialIntegral_valid volume _ (fun _ => ⟨0, rfl⟩) (by simp)]
  simp

/-- A weight by a case distinction that does not mention the axis. Under a
test it is one of two weights, by a second test and its negation. Where the
first test fails it is a zero at every point, and where a test is missing it
is missing at some point. -/
structure Cases (w w₁ w₂ : ℝ → Option ℝ) (n c₁ c₂ : Option Bool) : Prop where
  missing : n = none → ∃ x, w x = none
  empty : n = some false → ∀ x, w x = some 0
  undecided : n = some true → c₁ = none → ∃ x, w x = none
  first : n = some true → c₁ = some true → c₂ = some false ∧ ∀ x, w x = w₁ x
  second : n = some true → c₁ = some false → c₂ = some true ∧ ∀ x, w x = w₂ x

/-- The observation of such a weight is the observations of the two weights
under their tests, whatever those observations are. -/
theorem Cases.integral {w w₁ w₂ : ℝ → Option ℝ} {n c₁ c₂ : Option Bool}
    (h : Cases w w₁ w₂ n c₁ c₂) :
    partialIntegral volume w =
      Value.mask n (Value.add (Value.mask c₁ (partialIntegral volume w₁))
        (Value.mask c₂ (partialIntegral volume w₂))) := by
  rcases n with _ | _ | _
  · obtain ⟨x, hx⟩ := h.missing rfl
    rw [partialIntegral_missing hx]
    rfl
  · rw [zero_observation w (h.empty rfl)]
    rfl
  rcases c₁ with _ | _ | _
  · obtain ⟨x, hx⟩ := h.undecided rfl rfl
    rw [partialIntegral_missing hx]
    rfl
  · obtain ⟨hc, hw⟩ := h.second rfl rfl
    rw [hc, funext hw]
    exact (Value.add_zero_left _).symm
  · obtain ⟨hc, hw⟩ := h.first rfl rfl
    rw [hc, funext hw]
    exact (Value.add_zero_right _).symm

/-- Observations that add stay such under a case distinction: a weight that
is a zero is integrable, and one that is missing somewhere is missing. -/
theorem Cases.piece {w w₁ w₂ : ℝ → Option ℝ} {n c₁ c₂ : Option Bool} {o₁ o₂ : Option ℝ}
    (h : Cases w w₁ w₂ n c₁ c₂) (p₁ : Piece w₁ o₁) (p₂ : Piece w₂ o₂) :
    Piece w (Value.mask n (Value.add (Value.mask c₁ o₁) (Value.mask c₂ o₂))) := by
  rcases n with _ | _ | _
  · exact Or.inr ⟨h.missing rfl, rfl⟩
  · have hw := h.empty rfl
    refine Or.inl ⟨fun x => ⟨0, hw x⟩, ?_, ?_⟩
    · rw [show (fun x => (w x).getD 0) = fun _ => (0 : ℝ) from funext fun x => by rw [hw x]; rfl]
      exact integrable_zero ℝ ℝ volume
    · rw [show (fun x => (w x).getD 0) = fun _ => (0 : ℝ) from funext fun x => by rw [hw x]; rfl]
      simp [Value.mask]
  rcases c₁ with _ | _ | _
  · exact Or.inr ⟨h.undecided rfl rfl, rfl⟩
  · obtain ⟨hc, hw⟩ := h.second rfl rfl
    rw [hc, funext hw]
    show Piece w₂ (Value.add (some 0) o₂)
    rw [Value.add_zero_left]
    exact p₂
  · obtain ⟨hc, hw⟩ := h.first rfl rfl
    rw [hc, funext hw]
    show Piece w₁ (Value.add o₁ (some 0))
    rw [Value.add_zero_right]
    exact p₁

/-- Two bounds on one side at the front of a guard: where the first implies
the second the second leaves, and otherwise the first. A half-line is never
empty, so a missing term makes the weight missing somewhere. -/
theorem same_side_cases (lower s₁ s₂ : Bool) (t₁ t₂ : Option ℝ) {w w₁ w₂ : ℝ → Option ℝ}
    (r : ℝ → Option ℝ)
    (h : ∀ x, w x =
      Value.mask (axisBound lower s₁ t₁ x) (Value.mask (axisBound lower s₂ t₂ x) (r x)))
    (h₁ : ∀ x, w₁ x = Value.mask (axisBound lower s₁ t₁ x) (r x))
    (h₂ : ∀ x, w₂ x = Value.mask (axisBound lower s₂ t₂ x) (r x)) :
    Cases w w₁ w₂ (some true) (boundImplies lower s₁ s₂ t₁ t₂)
      (boundImplied lower s₁ s₂ t₁ t₂) := by
  refine ⟨fun hN => (by cases hN), fun hN => (by cases hN), fun _ hc => ?_, fun _ hc => ?_,
    fun _ hc => ?_⟩
  · rcases t₁ with _ | a
    · exact ⟨0, by rw [h, axisBound_missing]; rfl⟩
    rcases t₂ with _ | b
    · obtain ⟨x, hx⟩ := meets_beyond lower s₁ a
      exact ⟨x, by rw [h, axisBound_real, axisBound_missing, decide_eq_true hx]; rfl⟩
    · rw [boundImplies_real] at hc; cases hc
  · rcases t₁ with _ | a
    · rw [boundImplies_missing_left] at hc; cases hc
    rcases t₂ with _ | b
    · rw [boundImplies_missing_right] at hc; cases hc
    rw [boundImplies_real] at hc
    have hi : implies lower s₁ s₂ a b := of_decide_eq_true (Option.some.inj hc)
    refine ⟨by rw [boundImplied_real, decide_eq_true hi]; rfl, fun x => ?_⟩
    rw [h, h₁, axisBound_real, axisBound_real]
    exact mask_implied (meets_of_implies hi) _
  · rcases t₁ with _ | a
    · rw [boundImplies_missing_left] at hc; cases hc
    rcases t₂ with _ | b
    · rw [boundImplies_missing_right] at hc; cases hc
    rw [boundImplies_real] at hc
    have hi : ¬ implies lower s₁ s₂ a b := of_decide_eq_false (Option.some.inj hc)
    refine ⟨by rw [boundImplied_real, decide_eq_false hi]; rfl, fun x => ?_⟩
    rw [h, h₂, axisBound_real, axisBound_real]
    exact mask_implying (meets_of_not_implies hi) _

private theorem meet_missing {lower s₁ s₂ : Bool} {t₁ t₂ : Option ℝ}
    (hN : boundsMeet lower s₁ s₂ t₁ t₂ = none) (z : ℝ → Option ℝ) :
    ∃ x, Value.mask (axisBound lower s₁ t₁ x) (Value.mask (axisBound (!lower) s₂ t₂ x) (z x)) =
      none := by
  rcases t₁ with _ | a
  · exact ⟨0, by rw [axisBound_missing]; rfl⟩
  rcases t₂ with _ | b
  · obtain ⟨x, hx⟩ := meets_beyond lower s₁ a
    exact ⟨x, by rw [axisBound_real, axisBound_missing, decide_eq_true hx]; rfl⟩
  · rw [boundsMeet_real] at hN; cases hN

private theorem meet_empty {lower s₁ s₂ : Bool} {t₁ t₂ : Option ℝ}
    (hN : boundsMeet lower s₁ s₂ t₁ t₂ = some false) (z : ℝ → Option ℝ) (x : ℝ) :
    Value.mask (axisBound lower s₁ t₁ x) (Value.mask (axisBound (!lower) s₂ t₂ x) (z x)) =
      some 0 := by
  rcases t₁ with _ | a
  · rw [boundsMeet_missing_left] at hN; cases hN
  rcases t₂ with _ | b
  · rw [boundsMeet_missing_right] at hN; cases hN
  rw [boundsMeet_real] at hN
  have hb : ¬ between lower s₁ s₂ a b := of_decide_eq_false (Option.some.inj hN)
  rw [axisBound_real, axisBound_real]
  by_cases h₁ : meets lower s₁ a x
  · have h₂ : ¬ meets (!lower) s₂ b x := fun h₂ => hb (between_of_meets h₁ h₂)
    simp [h₁, h₂, Value.mask]
  · simp [h₁, Value.mask]

private theorem meet_point {lower s₁ s₂ : Bool} {t₁ t₂ : Option ℝ}
    (hN : boundsMeet lower s₁ s₂ t₁ t₂ = some true) :
    ∃ a b x, t₁ = some a ∧ t₂ = some b ∧ meets lower s₁ a x ∧ meets (!lower) s₂ b x := by
  rcases t₁ with _ | a
  · rw [boundsMeet_missing_left] at hN; cases hN
  rcases t₂ with _ | b
  · rw [boundsMeet_missing_right] at hN; cases hN
  rw [boundsMeet_real] at hN
  have hb : between lower s₁ s₂ a b := of_decide_eq_true (Option.some.inj hN)
  exact ⟨a, b, (a + b) / 2, rfl, rfl, (meets_between hb).1, (meets_between hb).2⟩

/-- A third bound on the side of the second of a lower and an upper bound:
where the second implies it it leaves, and otherwise the second. Where no
point is between the first two the weight is a zero whatever the third is. -/
theorem third_second_cases (lower s₁ s₂ s₃ : Bool) (t₁ t₂ t₃ : Option ℝ)
    {w w₁ w₂ : ℝ → Option ℝ} (r : ℝ → Option ℝ)
    (h : ∀ x, w x = Value.mask (axisBound lower s₁ t₁ x)
      (Value.mask (axisBound (!lower) s₂ t₂ x) (Value.mask (axisBound (!lower) s₃ t₃ x) (r x))))
    (h₁ : ∀ x, w₁ x =
      Value.mask (axisBound lower s₁ t₁ x) (Value.mask (axisBound (!lower) s₂ t₂ x) (r x)))
    (h₂ : ∀ x, w₂ x =
      Value.mask (axisBound lower s₁ t₁ x) (Value.mask (axisBound (!lower) s₃ t₃ x) (r x))) :
    Cases w w₁ w₂ (boundsMeet lower s₁ s₂ t₁ t₂) (boundImplies (!lower) s₂ s₃ t₂ t₃)
      (boundImplied (!lower) s₂ s₃ t₂ t₃) := by
  refine ⟨fun hN => ?_, fun hN x => ?_, fun hN hc => ?_, fun hN hc => ?_, fun hN hc => ?_⟩
  · obtain ⟨x, hx⟩ := meet_missing hN (fun x => Value.mask (axisBound (!lower) s₃ t₃ x) (r x))
    exact ⟨x, by rw [h]; exact hx⟩
  · rw [h]
    exact meet_empty hN (fun x => Value.mask (axisBound (!lower) s₃ t₃ x) (r x)) x
  · obtain ⟨a, b, x, rfl, rfl, hx₁, hx₂⟩ := meet_point hN
    rcases t₃ with _ | c
    · exact ⟨x, by
        rw [h, axisBound_real, axisBound_real, axisBound_missing, decide_eq_true hx₁,
          decide_eq_true hx₂]
        rfl⟩
    · rw [boundImplies_real] at hc; cases hc
  · obtain ⟨a, b, x, rfl, rfl, -, -⟩ := meet_point hN
    rcases t₃ with _ | c
    · rw [boundImplies_missing_right] at hc; cases hc
    rw [boundImplies_real] at hc
    have hi : implies (!lower) s₂ s₃ b c := of_decide_eq_true (Option.some.inj hc)
    refine ⟨by rw [boundImplied_real, decide_eq_true hi]; rfl, fun y => ?_⟩
    rw [h, h₁, axisBound_real (!lower), axisBound_real (!lower)]
    exact congrArg (Value.mask _) (mask_implied (meets_of_implies hi) _)
  · obtain ⟨a, b, x, rfl, rfl, -, -⟩ := meet_point hN
    rcases t₃ with _ | c
    · rw [boundImplies_missing_right] at hc; cases hc
    rw [boundImplies_real] at hc
    have hi : ¬ implies (!lower) s₂ s₃ b c := of_decide_eq_false (Option.some.inj hc)
    refine ⟨by rw [boundImplied_real, decide_eq_false hi]; rfl, fun y => ?_⟩
    rw [h, h₂, axisBound_real (!lower), axisBound_real (!lower)]
    exact congrArg (Value.mask _) (mask_implying (meets_of_not_implies hi) _)

/-- A third bound on the side of the first: where the first implies it it
leaves, and otherwise it takes the place of the first. -/
theorem third_first_cases (lower s₁ s₂ s₃ : Bool) (t₁ t₂ t₃ : Option ℝ)
    {w w₁ w₂ : ℝ → Option ℝ} (r : ℝ → Option ℝ)
    (h : ∀ x, w x = Value.mask (axisBound lower s₁ t₁ x)
      (Value.mask (axisBound (!lower) s₂ t₂ x) (Value.mask (axisBound lower s₃ t₃ x) (r x))))
    (h₁ : ∀ x, w₁ x =
      Value.mask (axisBound lower s₁ t₁ x) (Value.mask (axisBound (!lower) s₂ t₂ x) (r x)))
    (h₂ : ∀ x, w₂ x =
      Value.mask (axisBound lower s₃ t₃ x) (Value.mask (axisBound (!lower) s₂ t₂ x) (r x))) :
    Cases w w₁ w₂ (boundsMeet lower s₁ s₂ t₁ t₂) (boundImplies lower s₁ s₃ t₁ t₃)
      (boundImplied lower s₁ s₃ t₁ t₃) := by
  refine ⟨fun hN => ?_, fun hN x => ?_, fun hN hc => ?_, fun hN hc => ?_, fun hN hc => ?_⟩
  · obtain ⟨x, hx⟩ := meet_missing hN (fun x => Value.mask (axisBound lower s₃ t₃ x) (r x))
    exact ⟨x, by rw [h]; exact hx⟩
  · rw [h]
    exact meet_empty hN (fun x => Value.mask (axisBound lower s₃ t₃ x) (r x)) x
  · obtain ⟨a, b, x, rfl, rfl, hx₁, hx₂⟩ := meet_point hN
    rcases t₃ with _ | c
    · exact ⟨x, by
        rw [h, axisBound_real, axisBound_real, axisBound_missing, decide_eq_true hx₁,
          decide_eq_true hx₂]
        rfl⟩
    · rw [boundImplies_real] at hc; cases hc
  · obtain ⟨a, b, x, rfl, rfl, -, -⟩ := meet_point hN
    rcases t₃ with _ | c
    · rw [boundImplies_missing_right] at hc; cases hc
    rw [boundImplies_real] at hc
    have hi : implies lower s₁ s₃ a c := of_decide_eq_true (Option.some.inj hc)
    refine ⟨by rw [boundImplied_real, decide_eq_true hi]; rfl, fun y => ?_⟩
    rw [h, h₁, axisBound_real, axisBound_real, axisBound_real]
    exact mask_implied_far (meets_of_implies hi) _
  · obtain ⟨a, b, x, rfl, rfl, -, -⟩ := meet_point hN
    rcases t₃ with _ | c
    · rw [boundImplies_missing_right] at hc; cases hc
    rw [boundImplies_real] at hc
    have hi : ¬ implies lower s₁ s₃ a c := of_decide_eq_false (Option.some.inj hc)
    refine ⟨by rw [boundImplied_real, decide_eq_false hi]; rfl, fun y => ?_⟩
    rw [h, h₂, axisBound_real, axisBound_real, axisBound_real]
    exact mask_implying_far (meets_of_not_implies hi) _

/-- A weight under a condition that does not mention the axis. Under a test
it is another weight where the condition holds and a zero where the condition
fails. Where the test fails it is a zero at every point, and where the test
or the condition is missing it is missing at some point. -/
structure Guarded (w v : ℝ → Option ℝ) (n g : Option Bool) : Prop where
  missing : n = none → ∃ x, w x = none
  empty : n = some false → ∀ x, w x = some 0
  undecided : n = some true → g = none → ∃ x, w x = none
  holds : n = some true → g = some true → ∀ x, w x = v x
  fails : n = some true → g = some false → ∀ x, w x = some 0

/-- The observation of such a weight is that of the other weight under the
condition, under the test. -/
theorem Guarded.integral {w v : ℝ → Option ℝ} {n g : Option Bool} (h : Guarded w v n g) :
    partialIntegral volume w = Value.mask n (Value.mask g (partialIntegral volume v)) := by
  rcases n with _ | _ | _
  · obtain ⟨x, hx⟩ := h.missing rfl
    rw [partialIntegral_missing hx]; rfl
  · rw [zero_observation w (h.empty rfl)]; rfl
  rcases g with _ | _ | _
  · obtain ⟨x, hx⟩ := h.undecided rfl rfl
    rw [partialIntegral_missing hx]; rfl
  · rw [zero_observation w (h.fails rfl rfl)]; rfl
  · rw [funext (h.holds rfl rfl)]; rfl

/-- The same for a summand of a sum of observations. -/
theorem Guarded.piece {w v : ℝ → Option ℝ} {n g : Option Bool} {o : Option ℝ}
    (h : Guarded w v n g) (p : Piece v o) : Piece w (Value.mask n (Value.mask g o)) := by
  have zero : (∀ x, w x = some 0) → Piece w (some 0) := fun hw => by
    refine Or.inl ⟨fun x => ⟨0, hw x⟩, ?_, ?_⟩
    · rw [show (fun x => (w x).getD 0) = fun _ => (0 : ℝ) from funext fun x => by rw [hw x]; rfl]
      exact integrable_zero ℝ ℝ volume
    · rw [show (fun x => (w x).getD 0) = fun _ => (0 : ℝ) from funext fun x => by rw [hw x]; rfl]
      simp
  rcases n with _ | _ | _
  · exact Or.inr ⟨h.missing rfl, rfl⟩
  · exact zero (h.empty rfl)
  rcases g with _ | _ | _
  · exact Or.inr ⟨h.undecided rfl rfl, rfl⟩
  · exact zero (h.fails rfl rfl)
  · rw [funext (h.holds rfl rfl)]; exact p

/-- A condition that does not mention the axis, behind a lower and an upper
bound: it leaves the weight under the test that a point is between the
bounds. Where none is, the weight is a zero whatever the condition is; where
one is, the condition is asked for there. -/
theorem between_guarded (lower s₁ s₂ : Bool) (t₁ t₂ : Option ℝ) (g : Option Bool)
    {w v : ℝ → Option ℝ} (r : ℝ → Option ℝ)
    (h : ∀ x, w x = Value.mask (axisBound lower s₁ t₁ x)
      (Value.mask (axisBound (!lower) s₂ t₂ x) (Value.mask g (r x))))
    (hv : ∀ x, v x =
      Value.mask (axisBound lower s₁ t₁ x) (Value.mask (axisBound (!lower) s₂ t₂ x) (r x))) :
    Guarded w v (boundsMeet lower s₁ s₂ t₁ t₂) g := by
  refine ⟨fun hN => ?_, fun hN x => ?_, fun hN hg => ?_, fun hN hg x => ?_, fun hN hg x => ?_⟩
  · obtain ⟨x, hx⟩ := meet_missing hN (fun x => Value.mask g (r x))
    exact ⟨x, by rw [h x]; exact hx⟩
  · rw [h x]; exact meet_empty hN (fun x => Value.mask g (r x)) x
  · obtain ⟨a, b, x, rfl, rfl, h₁, h₂⟩ := meet_point hN
    refine ⟨x, ?_⟩
    rw [h x, hg, axisBound_real, axisBound_real, decide_eq_true h₁, decide_eq_true h₂]; rfl
  · rw [h x, hv x, hg]; rfl
  · obtain ⟨a, b, _, rfl, rfl, _, _⟩ := meet_point hN
    rw [h x, hg, axisBound_real, axisBound_real]
    by_cases h₁ : meets lower s₁ a x <;> by_cases h₂ : meets (!lower) s₂ b x <;>
      simp [h₁, h₂, Value.mask]

/-- A condition that does not mention the axis, behind a single bound: a
half-line is never empty, so the test is only that the term of the bound
exists, which `t ≤ t` says. -/
theorem beyond_guarded (lower s : Bool) (t : Option ℝ) (g : Option Bool)
    {w v : ℝ → Option ℝ} (r : ℝ → Option ℝ)
    (h : ∀ x, w x = Value.mask (axisBound lower s t x) (Value.mask g (r x)))
    (hv : ∀ x, v x = Value.mask (axisBound lower s t x) (r x)) :
    Guarded w v (Value.le t t) g := by
  rcases t with _ | a
  · refine ⟨fun _ => ⟨0, by rw [h 0, axisBound_missing]; rfl⟩, fun hN => ?_, fun hN => ?_,
      fun hN => ?_, fun hN => ?_⟩ <;> cases hN
  · have hle : Value.le (some a) (some a) = some true := by simp [Value.le]
    refine ⟨fun hN => ?_, fun hN => ?_, fun _ hg => ?_, fun _ hg x => ?_, fun _ hg x => ?_⟩
    · rw [hle] at hN; cases hN
    · rw [hle] at hN; cases hN
    · obtain ⟨x, hx⟩ := meets_beyond lower s a
      exact ⟨x, by rw [h x, hg, axisBound_real, decide_eq_true hx]; rfl⟩
    · rw [h x, hv x, hg]; rfl
    · rw [h x, hg, axisBound_real]
      by_cases h₁ : meets lower s a x <;> simp [h₁, Value.mask]

/-- The negation of a bound is the bound from the other side with the other
strictness. -/
private theorem axisBound_negation (lower s : Bool) (a x : ℝ) :
    axisBound (!lower) (!s) (some a) x = some (!decide (meets lower s a x)) := by
  rw [axisBound_real]
  cases lower <;> cases s <;> simp [meets, holds]
  · exact decide_lt_not_le x a
  · exact decide_le_not_lt x a
  · exact decide_lt_not_le a x
  · exact decide_le_not_lt a x

/-- A weight under the guard of a domain that does not mention the axis.
Under a test it is another weight where the domain holds, and missing at some
point where the domain fails or is missing. Where the test fails it is a zero
at every point, and where the test is missing it is missing at some point. -/
structure Defended (w v : ℝ → Option ℝ) (n d : Option Bool) : Prop where
  missing : n = none → ∃ x, w x = none
  empty : n = some false → ∀ x, w x = some 0
  fails : n = some true → d ≠ some true → ∃ x, w x = none
  holds : n = some true → d = some true → ∀ x, w x = v x

private theorem guard_fails {d : Option Bool} (h : d ≠ some true) (x : Option ℝ) :
    Binding.guardValue d x = none := by
  rcases d with _ | _ | _
  · rfl
  · rfl
  · exact absurd rfl h

/-- The observation of such a weight is that of the other weight under the
guard, under the test. -/
theorem Defended.integral {w v : ℝ → Option ℝ} {n d : Option Bool} (h : Defended w v n d) :
    partialIntegral volume w =
      Value.mask n (Binding.guardValue d (partialIntegral volume v)) := by
  rcases n with _ | _ | _
  · obtain ⟨x, hx⟩ := h.missing rfl
    rw [partialIntegral_missing hx]; rfl
  · rw [zero_observation w (h.empty rfl)]; rfl
  by_cases hd : d = some true
  · rw [funext (h.holds rfl hd), hd]; rfl
  · obtain ⟨x, hx⟩ := h.fails rfl hd
    rw [partialIntegral_missing hx, guard_fails hd]; rfl

/-- The same for a summand of a sum of observations. -/
theorem Defended.piece {w v : ℝ → Option ℝ} {n d : Option Bool} {o : Option ℝ}
    (h : Defended w v n d) (p : Piece v o) :
    Piece w (Value.mask n (Binding.guardValue d o)) := by
  rcases n with _ | _ | _
  · exact Or.inr ⟨h.missing rfl, rfl⟩
  · have hw := h.empty rfl
    refine Or.inl ⟨fun x => ⟨0, hw x⟩, ?_, ?_⟩
    · rw [show (fun x => (w x).getD 0) = fun _ => (0 : ℝ) from funext fun x => by rw [hw x]; rfl]
      exact integrable_zero ℝ ℝ volume
    · rw [show (fun x => (w x).getD 0) = fun _ => (0 : ℝ) from funext fun x => by rw [hw x]; rfl]
      simp [Value.mask]
  by_cases hd : d = some true
  · rw [funext (h.holds rfl hd), hd]; exact p
  · refine Or.inr ⟨h.fails rfl hd, ?_⟩
    rw [guard_fails hd]; rfl

/-- The guard of the domain of a term behind a single bound: the negation of
the bound, or a domain that does not mention the axis. A half-line is never
empty, so the domain is asked for wherever the term of the bound exists. -/
theorem beyond_defended (lower s : Bool) (t : Option ℝ) (d : Option Bool)
    {w v : ℝ → Option ℝ} (r : ℝ → Option ℝ)
    (h : ∀ x, w x = Binding.guardValue (Value.or (axisBound (!lower) (!s) t x) d) (v x))
    (hv : ∀ x, v x = Value.mask (axisBound lower s t x) (r x)) :
    Defended w v (Value.le t t) d := by
  rcases t with _ | a
  · refine ⟨fun _ => ⟨0, by rw [h 0, axisBound_missing]; rfl⟩, fun hN => ?_, fun hN => ?_,
      fun hN => ?_⟩ <;> cases hN
  · have hle : Value.le (some a) (some a) = some true := by simp [Value.le]
    refine ⟨fun hN => ?_, fun hN => ?_, fun _ hd => ?_, fun _ hd x => ?_⟩
    · rw [hle] at hN; cases hN
    · rw [hle] at hN; cases hN
    · obtain ⟨x, hx⟩ := meets_beyond lower s a
      refine ⟨x, ?_⟩
      rw [h x, axisBound_negation, decide_eq_true hx]
      exact guard_fails hd _
    · rw [h x, hd, axisBound_negation]
      by_cases h₁ : meets lower s a x <;> simp [h₁, Value.or, Binding.guardValue]

/-- The same behind a lower and an upper bound: the domain is asked for where
a point is between them. -/
theorem between_defended (lower s₁ s₂ : Bool) (t₁ t₂ : Option ℝ) (d : Option Bool)
    {w v : ℝ → Option ℝ} (r : ℝ → Option ℝ)
    (h : ∀ x, w x = Binding.guardValue (Value.or (axisBound (!lower) (!s₁) t₁ x)
      (Value.or (axisBound (!(!lower)) (!s₂) t₂ x) d)) (v x))
    (hv : ∀ x, v x =
      Value.mask (axisBound lower s₁ t₁ x) (Value.mask (axisBound (!lower) s₂ t₂ x) (r x))) :
    Defended w v (boundsMeet lower s₁ s₂ t₁ t₂) d := by
  rcases t₁ with _ | a
  · refine ⟨fun _ => ⟨0, by rw [h 0, axisBound_missing]; rfl⟩, fun hN => ?_, fun hN => ?_,
      fun hN => ?_⟩ <;> rw [boundsMeet_missing_left] at hN <;> cases hN
  rcases t₂ with _ | b
  · refine ⟨fun _ => ?_, fun hN => ?_, fun hN => ?_, fun hN => ?_⟩
    · obtain ⟨x, hx⟩ := meets_beyond lower s₁ a
      refine ⟨x, ?_⟩
      rw [h x, axisBound_negation, decide_eq_true hx, axisBound_missing]; rfl
    all_goals rw [boundsMeet_missing_right] at hN; cases hN
  refine ⟨fun hN => ?_, fun hN x => ?_, fun hN hd => ?_, fun hN hd x => ?_⟩
  · rw [boundsMeet_real] at hN; cases hN
  · rw [boundsMeet_real] at hN
    have hb : ¬ between lower s₁ s₂ a b := of_decide_eq_false (Option.some.inj hN)
    rw [h x, hv x, axisBound_negation, axisBound_negation, axisBound_real, axisBound_real]
    by_cases h₁ : meets lower s₁ a x
    · have h₂ : ¬ meets (!lower) s₂ b x := fun h₂ => hb (between_of_meets h₁ h₂)
      simp [h₁, h₂, Value.or, Value.mask, Binding.guardValue]
    · simp [h₁, Value.or, Value.mask, Binding.guardValue]
  · obtain ⟨a', b', x, ha, hb, h₁, h₂⟩ := meet_point hN
    cases ha; cases hb
    refine ⟨x, ?_⟩
    rw [h x, axisBound_negation, axisBound_negation, decide_eq_true h₁, decide_eq_true h₂]
    exact guard_fails hd _
  · rw [h x, hd, axisBound_negation, axisBound_negation]
    by_cases h₁ : meets lower s₁ a x <;> by_cases h₂ : meets (!lower) s₂ b x <;>
      simp [h₁, h₂, Value.or, Binding.guardValue]

/-- The same as observations that add: a summand of a sum of observations
with several bounds on one side. -/
theorem same_side_piece (lower s₁ s₂ : Bool) (t₁ t₂ : Option ℝ) {w w₁ w₂ : ℝ → Option ℝ}
    (r : ℝ → Option ℝ)
    (h : ∀ x, w x =
      Value.mask (axisBound lower s₁ t₁ x) (Value.mask (axisBound lower s₂ t₂ x) (r x)))
    (h₁ : ∀ x, w₁ x = Value.mask (axisBound lower s₁ t₁ x) (r x))
    (h₂ : ∀ x, w₂ x = Value.mask (axisBound lower s₂ t₂ x) (r x)) {o₁ o₂ : Option ℝ}
    (p₁ : Piece w₁ o₁) (p₂ : Piece w₂ o₂) :
    Piece w (Value.add (Value.mask (boundImplies lower s₁ s₂ t₁ t₂) o₁)
      (Value.mask (boundImplied lower s₁ s₂ t₁ t₂) o₂)) :=
  (same_side_cases lower s₁ s₂ t₁ t₂ r h h₁ h₂).piece p₁ p₂

theorem third_second_piece (lower s₁ s₂ s₃ : Bool) (t₁ t₂ t₃ : Option ℝ)
    {w w₁ w₂ : ℝ → Option ℝ} (r : ℝ → Option ℝ)
    (h : ∀ x, w x = Value.mask (axisBound lower s₁ t₁ x)
      (Value.mask (axisBound (!lower) s₂ t₂ x) (Value.mask (axisBound (!lower) s₃ t₃ x) (r x))))
    (h₁ : ∀ x, w₁ x =
      Value.mask (axisBound lower s₁ t₁ x) (Value.mask (axisBound (!lower) s₂ t₂ x) (r x)))
    (h₂ : ∀ x, w₂ x =
      Value.mask (axisBound lower s₁ t₁ x) (Value.mask (axisBound (!lower) s₃ t₃ x) (r x)))
    {o₁ o₂ : Option ℝ} (p₁ : Piece w₁ o₁) (p₂ : Piece w₂ o₂) :
    Piece w (Value.mask (boundsMeet lower s₁ s₂ t₁ t₂)
      (Value.add (Value.mask (boundImplies (!lower) s₂ s₃ t₂ t₃) o₁)
        (Value.mask (boundImplied (!lower) s₂ s₃ t₂ t₃) o₂))) :=
  (third_second_cases lower s₁ s₂ s₃ t₁ t₂ t₃ r h h₁ h₂).piece p₁ p₂

theorem third_first_piece (lower s₁ s₂ s₃ : Bool) (t₁ t₂ t₃ : Option ℝ)
    {w w₁ w₂ : ℝ → Option ℝ} (r : ℝ → Option ℝ)
    (h : ∀ x, w x = Value.mask (axisBound lower s₁ t₁ x)
      (Value.mask (axisBound (!lower) s₂ t₂ x) (Value.mask (axisBound lower s₃ t₃ x) (r x))))
    (h₁ : ∀ x, w₁ x =
      Value.mask (axisBound lower s₁ t₁ x) (Value.mask (axisBound (!lower) s₂ t₂ x) (r x)))
    (h₂ : ∀ x, w₂ x =
      Value.mask (axisBound lower s₃ t₃ x) (Value.mask (axisBound (!lower) s₂ t₂ x) (r x)))
    {o₁ o₂ : Option ℝ} (p₁ : Piece w₁ o₁) (p₂ : Piece w₂ o₂) :
    Piece w (Value.mask (boundsMeet lower s₁ s₂ t₁ t₂)
      (Value.add (Value.mask (boundImplies lower s₁ s₃ t₁ t₃) o₁)
        (Value.mask (boundImplied lower s₁ s₃ t₁ t₃) o₂))) :=
  (third_first_cases lower s₁ s₂ s₃ t₁ t₂ t₃ r h h₁ h₂).piece p₁ p₂

/-! A comparison of the axis that is not solved for it. One side is of
degree one in the axis, a rational multiple of the axis plus terms that do
not mention it, and the other side does not mention it: the comparison is a
bound of the axis by the difference of the other side and those terms,
divided by the slope, from the other side where the slope is negative. Both
are missing exactly where a term is, so this is an equation at every point
for every definedness pattern. -/

/-- The same for the guard of the domain of a term behind its bounds. -/
theorem between_domain_piece (lower s₁ s₂ : Bool) (t₁ t₂ : Option ℝ) (d : Option Bool)
    {w v : ℝ → Option ℝ} (r : ℝ → Option ℝ)
    (h : ∀ x, w x = Binding.guardValue (Value.or (axisBound (!lower) (!s₁) t₁ x)
      (Value.or (axisBound (!(!lower)) (!s₂) t₂ x) d)) (v x))
    (hv : ∀ x, v x =
      Value.mask (axisBound lower s₁ t₁ x) (Value.mask (axisBound (!lower) s₂ t₂ x) (r x)))
    {o : Option ℝ} (p : Piece v o) :
    Piece w (Value.mask (boundsMeet lower s₁ s₂ t₁ t₂) (Binding.guardValue d o)) :=
  (between_defended lower s₁ s₂ t₁ t₂ d r h hv).piece p

theorem beyond_domain_piece (lower s : Bool) (t : Option ℝ) (d : Option Bool)
    {w v : ℝ → Option ℝ} (r : ℝ → Option ℝ)
    (h : ∀ x, w x = Binding.guardValue (Value.or (axisBound (!lower) (!s) t x) d) (v x))
    (hv : ∀ x, v x = Value.mask (axisBound lower s t x) (r x))
    {o : Option ℝ} (p : Piece v o) :
    Piece w (Value.mask (Value.le t t) (Binding.guardValue d o)) :=
  (beyond_defended lower s t d r h hv).piece p

/-- The same for a condition that does not mention the axis, behind its
bounds. -/
theorem between_guard_piece (lower s₁ s₂ : Bool) (t₁ t₂ : Option ℝ) (g : Option Bool)
    {w v : ℝ → Option ℝ} (r : ℝ → Option ℝ)
    (h : ∀ x, w x = Value.mask (axisBound lower s₁ t₁ x)
      (Value.mask (axisBound (!lower) s₂ t₂ x) (Value.mask g (r x))))
    (hv : ∀ x, v x =
      Value.mask (axisBound lower s₁ t₁ x) (Value.mask (axisBound (!lower) s₂ t₂ x) (r x)))
    {o : Option ℝ} (p : Piece v o) :
    Piece w (Value.mask (boundsMeet lower s₁ s₂ t₁ t₂) (Value.mask g o)) :=
  (between_guarded lower s₁ s₂ t₁ t₂ g r h hv).piece p

theorem beyond_guard_piece (lower s : Bool) (t : Option ℝ) (g : Option Bool)
    {w v : ℝ → Option ℝ} (r : ℝ → Option ℝ)
    (h : ∀ x, w x = Value.mask (axisBound lower s t x) (Value.mask g (r x)))
    (hv : ∀ x, v x = Value.mask (axisBound lower s t x) (r x))
    {o : Option ℝ} (p : Piece v o) :
    Piece w (Value.mask (Value.le t t) (Value.mask g o)) :=
  (beyond_guarded lower s t g r h hv).piece p

/-- And for one in front of them: where it fails the summand is a zero at
every point, whatever is behind it, and where it is missing so is the
summand. -/
theorem front_guard_piece (g : Option Bool) {w v : ℝ → Option ℝ}
    (h : ∀ x, w x = Value.mask g (v x)) {o : Option ℝ} (p : Piece v o) :
    Piece w (Value.mask g o) := by
  rcases g with _ | _ | _
  · exact Or.inr ⟨⟨0, h 0⟩, rfl⟩
  · have hz : (fun x => (w x).getD 0) = fun _ => (0 : ℝ) := by
      funext x
      rw [h x]
      rfl
    refine Or.inl ⟨fun x => ⟨0, h x⟩, ?_, ?_⟩
    · rw [hz]
      exact integrable_zero _ _ _
    · rw [hz]
      simp [Value.mask]
  · have hw : w = v := funext h
    rw [hw]
    exact p

/-- And for a guard in front of a summand: where it does not hold the summand
is undefined at every point, and its observation with it. -/
theorem guard_piece (g : Option Bool) {w v : ℝ → Option ℝ}
    (h : ∀ x, w x = Binding.guardValue g (v x)) {o : Option ℝ} (p : Piece v o) :
    Piece w (Binding.guardValue g o) := by
  rcases g with _ | _ | _
  · exact Or.inr ⟨⟨0, h 0⟩, rfl⟩
  · exact Or.inr ⟨⟨0, h 0⟩, rfl⟩
  · have hw : w = v := funext h
    rw [hw]
    exact p

/-- A function of degree one in the axis: a rational multiple of the axis
plus a partial value that does not mention it. -/
structure Linear (f : ℝ → Option ℝ) (p : ℚ) (s : Option ℝ) : Prop where
  equation : ∀ x, f x = Value.add (some ((p : ℝ) * x)) s

theorem Linear.axis {z : Option ℝ} (hz : z = some (Numeric.denote (s := .real) (0 : ℚ))) :
    Linear (fun x => some x) 1 z :=
  ⟨fun x => by subst hz; simp [Value.add, Numeric.denote]⟩

/-- A rational multiple, with the literal on either side. -/
theorem Linear.scale {f : ℝ → Option ℝ} {p : ℚ} {s c : Option ℝ} (q : ℚ)
    (hc : c = some (Numeric.denote (s := .real) q)) (h : Linear f p s) :
    Linear (fun x => Value.mul c (f x)) (q * p) (Value.mul c s) :=
  ⟨fun x => by
    subst hc
    rw [h.equation]
    rcases s with _ | c
    · rfl
    · simp only [Value.add, Value.mul, Numeric.denote, Option.some.injEq]
      push_cast
      ring⟩

theorem Linear.scaled {f : ℝ → Option ℝ} {p : ℚ} {s c : Option ℝ} (q : ℚ)
    (hc : c = some (Numeric.denote (s := .real) q)) (h : Linear f p s) :
    Linear (fun x => Value.mul (f x) c) (p * q) (Value.mul s c) :=
  ⟨fun x => by
    subst hc
    rw [h.equation]
    rcases s with _ | c
    · rfl
    · simp only [Value.add, Value.mul, Numeric.denote, Option.some.injEq]
      push_cast
      ring⟩

/-- A summand that does not mention the axis, on either side. -/
theorem Linear.add_left {f : ℝ → Option ℝ} {p : ℚ} {s : Option ℝ} (h : Linear f p s)
    (t : Option ℝ) : Linear (fun x => Value.add (f x) t) p (Value.add s t) :=
  ⟨fun x => by
    rw [h.equation]
    rcases s with _ | c <;> rcases t with _ | d <;> simp only [Value.add, Option.some.injEq]
    ring⟩

theorem Linear.add_right {f : ℝ → Option ℝ} {p : ℚ} {s : Option ℝ} (t : Option ℝ)
    (h : Linear f p s) : Linear (fun x => Value.add t (f x)) p (Value.add t s) :=
  ⟨fun x => by
    rw [h.equation]
    rcases s with _ | c <;> rcases t with _ | d <;> simp only [Value.add, Option.some.injEq]
    ring⟩

/-- Two summands of degree one. -/
theorem Linear.add {f g : ℝ → Option ℝ} {p q : ℚ} {s t : Option ℝ} (hf : Linear f p s)
    (hg : Linear g q t) : Linear (fun x => Value.add (f x) (g x)) (p + q) (Value.add s t) :=
  ⟨fun x => by
    rw [hf.equation, hg.equation]
    rcases s with _ | c <;> rcases t with _ | d <;> simp only [Value.add, Option.some.injEq]
    push_cast
    ring⟩

/-- A term of degree one in the axis whose slope is not zero vanishes at one
point only: at every other point it is not zero. -/
theorem Linear.nonzero_away {f : ℝ → Option ℝ} {p : ℚ} {s : Option ℝ} (h : Linear f p s)
    (hp : p ≠ 0) {c : ℝ} (hs : s = some c) {x : ℝ} (hx : x ≠ -c / p) :
    Value.nonzero (f x) = some true := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  have h0 : (p : ℝ) * x + c ≠ 0 := by
    intro h0
    apply hx
    field_simp
    linarith
  rw [h.equation, hs]
  simp [Value.add, Value.nonzero, h0]

private theorem slope_inverse {p κ : ℚ} (h : p * κ = 1) : ((κ : ℚ) : ℝ) = ((p : ℚ) : ℝ)⁻¹ := by
  have h' : (p : ℝ) * (κ : ℝ) = 1 := by exact_mod_cast h
  exact eq_inv_of_mul_eq_one_right h'

private theorem slope_positive {p κ : ℚ} (h : p * κ = 1) (hκ : 0 < κ) : (0 : ℝ) < (p : ℝ) := by
  have hp : 0 < p := by
    rcases lt_trichotomy p 0 with hn | hz | hp
    · have : p * κ < 0 := mul_neg_of_neg_of_pos hn hκ
      rw [h] at this
      exact absurd this (by norm_num)
    · rw [hz, zero_mul] at h
      exact absurd h (by norm_num)
    · exact hp
  exact_mod_cast hp

private theorem slope_negative {p κ : ℚ} (h : p * κ = 1) (hκ : κ < 0) : (p : ℝ) < 0 := by
  have hp : p < 0 := by
    rcases lt_trichotomy p 0 with hn | hz | hp
    · exact hn
    · rw [hz, zero_mul] at h
      exact absurd h (by norm_num)
    · have : p * κ < 0 := mul_neg_of_pos_of_neg hp hκ
      rw [h] at this
      exact absurd this (by norm_num)
  exact_mod_cast hp

private theorem solved_value (r c : ℝ) (κ : ℚ) :
    Value.mul (Value.add (some r) (Value.mul (some (Numeric.denote (s := .real) (-1 : ℚ))) (some c)))
        (some (Numeric.denote (s := .real) κ)) = some ((r - c) * (κ : ℝ)) := by
  simp only [Value.add, Value.mul, Numeric.denote, Option.some.injEq]
  push_cast
  ring

private theorem solved_missing {r s : Option ℝ} (m k : Option ℝ) (h : r = none ∨ s = none) :
    Value.mul (Value.add r (Value.mul m s)) k = none := by
  rcases h with rfl | rfl
  · rfl
  · rcases r with _ | r <;> rcases m with _ | m <;> rfl

/-- The side of degree one on the left of a comparison, with a positive
slope: an upper bound of the axis. -/
theorem solve_left (σ : Bool) {f : ℝ → Option ℝ} {p : ℚ} {s m k : Option ℝ} (r : Option ℝ) (κ : ℚ)
    (hf : Linear f p s) (hκ : decide (p * κ = 1 ∧ 0 < κ) = true)
    (hm : m = some (Numeric.denote (s := .real) (-1 : ℚ)))
    (hk : k = some (Numeric.denote (s := .real) κ)) (x : ℝ) :
    compare σ (f x) r = compare σ (some x) (Value.mul (Value.add r (Value.mul m s)) k) := by
  obtain ⟨hpk, hpos⟩ := of_decide_eq_true hκ
  subst hm hk
  rw [hf.equation]
  rcases s with _ | c
  · rw [solved_missing _ _ (Or.inr rfl), compare_missing_right]
    exact compare_missing_left σ r
  rcases r with _ | r
  · rw [solved_missing _ _ (Or.inl rfl), compare_missing_right, compare_missing_right]
  rw [solved_value, slope_inverse hpk]
  have hp := slope_positive hpk hpos
  show compare σ (some ((p : ℝ) * x + c)) (some r) = _
  rw [compare_real, compare_real]
  congr 1
  apply decide_eq_decide.2
  cases σ <;> simp only [holds, Bool.false_eq_true, if_false, if_true]
  · rw [← div_eq_mul_inv, le_div_iff₀ hp]
    constructor <;> intro h <;> linarith
  · rw [← div_eq_mul_inv, lt_div_iff₀ hp]
    constructor <;> intro h <;> linarith

/-- With a negative slope: a lower bound. -/
theorem solve_left_neg (σ : Bool) {f : ℝ → Option ℝ} {p : ℚ} {s m k : Option ℝ} (r : Option ℝ)
    (κ : ℚ) (hf : Linear f p s) (hκ : decide (p * κ = 1 ∧ κ < 0) = true)
    (hm : m = some (Numeric.denote (s := .real) (-1 : ℚ)))
    (hk : k = some (Numeric.denote (s := .real) κ)) (x : ℝ) :
    compare σ (f x) r = compare σ (Value.mul (Value.add r (Value.mul m s)) k) (some x) := by
  obtain ⟨hpk, hneg⟩ := of_decide_eq_true hκ
  subst hm hk
  rw [hf.equation]
  rcases s with _ | c
  · rw [solved_missing _ _ (Or.inr rfl), compare_missing_left]
    exact compare_missing_left σ r
  rcases r with _ | r
  · rw [solved_missing _ _ (Or.inl rfl), compare_missing_left, compare_missing_right]
  rw [solved_value, slope_inverse hpk]
  have hp := slope_negative hpk hneg
  show compare σ (some ((p : ℝ) * x + c)) (some r) = _
  rw [compare_real, compare_real]
  congr 1
  apply decide_eq_decide.2
  cases σ <;> simp only [holds, Bool.false_eq_true, if_false, if_true]
  · rw [← div_eq_mul_inv, div_le_iff_of_neg hp]
    constructor <;> intro h <;> linarith
  · rw [← div_eq_mul_inv, div_lt_iff_of_neg hp]
    constructor <;> intro h <;> linarith

/-- The side of degree one on the right, with a positive slope: a lower
bound of the axis. -/
theorem solve_right (σ : Bool) {f : ℝ → Option ℝ} {p : ℚ} {s m k : Option ℝ} (l : Option ℝ) (κ : ℚ)
    (hf : Linear f p s) (hκ : decide (p * κ = 1 ∧ 0 < κ) = true)
    (hm : m = some (Numeric.denote (s := .real) (-1 : ℚ)))
    (hk : k = some (Numeric.denote (s := .real) κ)) (x : ℝ) :
    compare σ l (f x) = compare σ (Value.mul (Value.add l (Value.mul m s)) k) (some x) := by
  obtain ⟨hpk, hpos⟩ := of_decide_eq_true hκ
  subst hm hk
  rw [hf.equation]
  rcases s with _ | c
  · rw [solved_missing _ _ (Or.inr rfl), compare_missing_left]
    exact compare_missing_right σ l
  rcases l with _ | l
  · rw [solved_missing _ _ (Or.inl rfl), compare_missing_left, compare_missing_left]
  rw [solved_value, slope_inverse hpk]
  have hp := slope_positive hpk hpos
  show compare σ (some l) (some ((p : ℝ) * x + c)) = _
  rw [compare_real, compare_real]
  congr 1
  apply decide_eq_decide.2
  cases σ <;> simp only [holds, Bool.false_eq_true, if_false, if_true]
  · rw [← div_eq_mul_inv, div_le_iff₀ hp]
    constructor <;> intro h <;> linarith
  · rw [← div_eq_mul_inv, div_lt_iff₀ hp]
    constructor <;> intro h <;> linarith

/-- With a negative slope: an upper bound. -/
theorem solve_right_neg (σ : Bool) {f : ℝ → Option ℝ} {p : ℚ} {s m k : Option ℝ} (l : Option ℝ)
    (κ : ℚ) (hf : Linear f p s) (hκ : decide (p * κ = 1 ∧ κ < 0) = true)
    (hm : m = some (Numeric.denote (s := .real) (-1 : ℚ)))
    (hk : k = some (Numeric.denote (s := .real) κ)) (x : ℝ) :
    compare σ l (f x) = compare σ (some x) (Value.mul (Value.add l (Value.mul m s)) k) := by
  obtain ⟨hpk, hneg⟩ := of_decide_eq_true hκ
  subst hm hk
  rw [hf.equation]
  rcases s with _ | c
  · rw [solved_missing _ _ (Or.inr rfl), compare_missing_right]
    exact compare_missing_right σ l
  rcases l with _ | l
  · rw [solved_missing _ _ (Or.inl rfl), compare_missing_right, compare_missing_left]
  rw [solved_value, slope_inverse hpk]
  have hp := slope_negative hpk hneg
  show compare σ (some l) (some ((p : ℝ) * x + c)) = _
  rw [compare_real, compare_real]
  congr 1
  apply decide_eq_decide.2
  cases σ <;> simp only [holds, Bool.false_eq_true, if_false, if_true]
  · rw [← div_eq_mul_inv, le_div_iff_of_neg hp]
    constructor <;> intro h <;> linarith
  · rw [← div_eq_mul_inv, lt_div_iff_of_neg hp]
    constructor <;> intro h <;> linarith

/-- The axis on both sides of a comparison, each of degree one, with a larger
slope on the left: an upper bound of the axis by the difference of what the
two sides have beside it, over the difference of the slopes. -/
theorem solve_both (σ : Bool) {f g : ℝ → Option ℝ} {p q : ℚ} {s t m k : Option ℝ} (κ : ℚ)
    (hf : Linear f p s) (hg : Linear g q t) (hκ : decide ((p - q) * κ = 1 ∧ 0 < κ) = true)
    (hm : m = some (Numeric.denote (s := .real) (-1 : ℚ)))
    (hk : k = some (Numeric.denote (s := .real) κ)) (x : ℝ) :
    compare σ (f x) (g x) = compare σ (some x) (Value.mul (Value.add t (Value.mul m s)) k) := by
  obtain ⟨hpk, hpos⟩ := of_decide_eq_true hκ
  subst hm hk
  rw [hf.equation, hg.equation]
  rcases s with _ | c
  · rw [solved_missing _ _ (Or.inr rfl), compare_missing_right]
    exact compare_missing_left σ _
  rcases t with _ | d
  · rw [solved_missing _ _ (Or.inl rfl), compare_missing_right]
    exact compare_missing_right σ _
  rw [solved_value, slope_inverse hpk]
  have hp := slope_positive hpk hpos
  have hp' : (0 : ℝ) < (p : ℝ) - (q : ℝ) := by exact_mod_cast hp
  show compare σ (some ((p : ℝ) * x + c)) (some ((q : ℝ) * x + d)) = _
  rw [compare_real, compare_real]
  congr 1
  apply decide_eq_decide.2
  have hcast : (((p - q : ℚ) : ℝ)) = (p : ℝ) - (q : ℝ) := by push_cast; ring
  rw [hcast]
  cases σ <;> simp only [holds, Bool.false_eq_true, if_false, if_true]
  · rw [← div_eq_mul_inv, le_div_iff₀ hp']
    constructor <;> intro h <;> nlinarith
  · rw [← div_eq_mul_inv, lt_div_iff₀ hp']
    constructor <;> intro h <;> nlinarith

/-- With a larger slope on the right: a lower bound, by the term that is the
upper bound in the comparison the other way round. -/
theorem solve_both_neg (σ : Bool) {f g : ℝ → Option ℝ} {p q : ℚ} {s t m k : Option ℝ} (κ : ℚ)
    (hf : Linear f p s) (hg : Linear g q t) (hκ : decide ((q - p) * κ = 1 ∧ 0 < κ) = true)
    (hm : m = some (Numeric.denote (s := .real) (-1 : ℚ)))
    (hk : k = some (Numeric.denote (s := .real) κ)) (x : ℝ) :
    compare σ (f x) (g x) = compare σ (Value.mul (Value.add s (Value.mul m t)) k) (some x) := by
  obtain ⟨hpk, hpos⟩ := of_decide_eq_true hκ
  subst hm hk
  rw [hf.equation, hg.equation]
  rcases t with _ | d
  · rw [solved_missing _ _ (Or.inr rfl), compare_missing_left]
    exact compare_missing_right σ _
  rcases s with _ | c
  · rw [solved_missing _ _ (Or.inl rfl), compare_missing_left]
    exact compare_missing_left σ _
  rw [solved_value, slope_inverse hpk]
  have hp := slope_positive hpk hpos
  have hp' : (0 : ℝ) < (q : ℝ) - (p : ℝ) := by exact_mod_cast hp
  show compare σ (some ((p : ℝ) * x + c)) (some ((q : ℝ) * x + d)) = _
  rw [compare_real, compare_real]
  congr 1
  apply decide_eq_decide.2
  have hcast : (((q - p : ℚ) : ℝ)) = (q : ℝ) - (p : ℝ) := by push_cast; ring
  rw [hcast]
  cases σ <;> simp only [holds, Bool.false_eq_true, if_false, if_true]
  · rw [← div_eq_mul_inv, div_le_iff₀ hp']
    constructor <;> intro h <;> nlinarith
  · rw [← div_eq_mul_inv, div_lt_iff₀ hp']
    constructor <;> intro h <;> nlinarith

/-- A function of degree two in the axis: a rational multiple of its square, a
partial multiple of the axis and a partial value that does not mention it. -/
structure Parabola (f : ℝ → Option ℝ) (α : ℚ) (β γ : Option ℝ) : Prop where
  equation : ∀ x, f x =
    Value.add (Value.add (some ((α : ℝ) * x ^ 2)) (Value.mul β (some x))) γ

/-- What does not mention the axis. -/
theorem Parabola.constant (t : Option ℝ) {z : Option ℝ}
    (hz : z = some (Numeric.denote (s := .real) (0 : ℚ))) : Parabola (fun _ => t) 0 z t := by
  subst hz
  refine ⟨fun x => ?_⟩
  cases t <;> simp [Value.add, Value.mul, Numeric.denote]

/-- A function of degree one. -/
theorem Parabola.linear {g : ℝ → Option ℝ} {q : ℚ} {t k : Option ℝ} (h : Linear g q t) (d : ℚ)
    (hd : decide (d = q) = true) (hk : k = some (Numeric.denote (s := .real) d)) :
    Parabola g 0 k t := by
  obtain rfl := of_decide_eq_true hd
  subst hk
  refine ⟨fun x => ?_⟩
  rw [h.equation]
  cases t <;> simp [Value.add, Value.mul, Numeric.denote]

/-- The square of a function of degree one. -/
theorem Parabola.square {g : ℝ → Option ℝ} {p : ℚ} {s k : Option ℝ} (h : Linear g p s) (d : ℚ)
    (hd : decide (d = 2 * p) = true) (hk : k = some (Numeric.denote (s := .real) d)) :
    Parabola (fun x => Option.map (fun y : ℝ => y ^ 2) (g x)) (p * p) (Value.mul k s)
      (Value.mul s s) := by
  obtain rfl := of_decide_eq_true hd
  subst hk
  refine ⟨fun x => ?_⟩
  rw [h.equation]
  rcases s with _ | c
  · rfl
  · simp only [Value.add, Value.mul, Numeric.denote, Option.map_some', Option.some.injEq]
    push_cast
    ring

/-- The sum of two such functions. -/
theorem Parabola.add {f g : ℝ → Option ℝ} {α α' : ℚ} {β β' γ γ' : Option ℝ}
    (hf : Parabola f α β γ) (hg : Parabola g α' β' γ') :
    Parabola (fun x => Value.add (f x) (g x)) (α + α') (Value.add β β') (Value.add γ γ') := by
  refine ⟨fun x => ?_⟩
  show Value.add (f x) (g x) = _
  rw [hf.equation, hg.equation]
  rcases β with _ | b <;> rcases β' with _ | b' <;> rcases γ with _ | c <;> rcases γ' with _ | c' <;>
    first
      | rfl
      | (simp only [Value.add, Value.mul, Option.some.injEq]; push_cast; ring)

/-- A rational multiple of such a function. -/
theorem Parabola.scale {f : ℝ → Option ℝ} {α : ℚ} {β γ k : Option ℝ} (c : ℚ)
    (hk : k = some (Numeric.denote (s := .real) c)) (h : Parabola f α β γ) :
    Parabola (fun x => Value.mul k (f x)) (c * α) (Value.mul k β) (Value.mul k γ) := by
  subst hk
  refine ⟨fun x => ?_⟩
  show Value.mul _ (f x) = _
  rw [h.equation]
  rcases β with _ | b <;> rcases γ with _ | d <;>
    first
      | rfl
      | (simp only [Value.add, Value.mul, Numeric.denote, Option.some.injEq]; push_cast; ring)

/-- The same with the number behind the function. -/
theorem Parabola.scaled {f : ℝ → Option ℝ} {α : ℚ} {β γ k : Option ℝ} (c : ℚ)
    (hk : k = some (Numeric.denote (s := .real) c)) (h : Parabola f α β γ) :
    Parabola (fun x => Value.mul (f x) k) (c * α) (Value.mul k β) (Value.mul k γ) := by
  subst hk
  refine ⟨fun x => ?_⟩
  show Value.mul (f x) _ = _
  rw [h.equation]
  rcases β with _ | b <;> rcases γ with _ | d <;>
    first
      | rfl
      | (simp only [Value.add, Value.mul, Numeric.denote, Option.some.injEq]; push_cast; ring)

private theorem and_some (p q : Bool) : Value.and (some p) (some q) = some (p && q) := by
  cases p <;> rfl

private theorem or_some (p q : Bool) : Value.or (some p) (some q) = some (p || q) := by
  cases p <;> rfl

private theorem sqrt_apply (D : ℝ) :
    Functions.sqrtR.apply (some D) = if 0 ≤ D then some (Real.sqrt D) else none := by
  simp [Function1.apply, Functions.sqrtR]

/-- A square is below a number exactly where the number is not negative
and the argument is between the two square roots, and strictly so. -/
private theorem holds_inside (σ : Bool) (h d x : ℝ) :
    holds σ ((x + h) ^ 2) d ↔
      holds σ 0 d ∧ holds σ (-h - Real.sqrt d) x ∧ holds σ x (-h + Real.sqrt d) := by
  cases σ <;> simp only [holds, Bool.false_eq_true, if_false, if_true]
  · constructor
    · intro hs
      have habs := abs_le.1 (Real.abs_le_sqrt hs)
      exact ⟨le_trans (sq_nonneg _) hs, by linarith [habs.1], by linarith [habs.2]⟩
    · rintro ⟨hd, hl, hu⟩
      have habs : |x + h| ≤ Real.sqrt d := abs_le.2 ⟨by linarith, by linarith⟩
      have := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rwa [sq_abs, Real.sq_sqrt hd] at this
  · constructor
    · intro hs
      have habs : |x + h| < Real.sqrt d := by
        rw [Real.lt_sqrt (abs_nonneg _), sq_abs]; exact hs
      have habs' := abs_lt.1 habs
      exact ⟨lt_of_le_of_lt (sq_nonneg _) hs, by linarith [habs'.1], by linarith [habs'.2]⟩
    · rintro ⟨_, hl, hu⟩
      have habs : |x + h| < Real.sqrt d := abs_lt.2 ⟨by linarith, by linarith⟩
      rw [Real.lt_sqrt (abs_nonneg _), sq_abs] at habs
      exact habs

/-- And it is above the number outside them, by negation. -/
private theorem holds_outside (σ : Bool) (h d x : ℝ) :
    holds σ d ((x + h) ^ 2) ↔
      holds σ d 0 ∨ holds σ x (-h - Real.sqrt d) ∨ holds σ (-h + Real.sqrt d) x := by
  have hi := holds_inside (!σ) h d x
  cases σ
  · simp only [holds, Bool.not_false, if_true, Bool.false_eq_true, if_false] at hi ⊢
    rw [← not_lt, hi, not_and_or, not_and_or, not_lt, not_lt, not_lt]
  · simp only [holds, Bool.not_true, if_true, Bool.false_eq_true, if_false] at hi ⊢
    rw [← not_le, hi, not_and_or, not_and_or, not_le, not_le, not_le]

/-- A comparison of a function of degree two with a number, as one of the
square of the axis moved by `h = β·κ` with the number
`d = h·h + ν·(γ + (-1)·r)`, where `κ` is the inverse of `2·α` and
`ν = -2·κ`: the same way round where `α` is positive. -/
private theorem holds_vertex (σ : Bool) {α κ : ℚ} (hκ : 2 * α * κ = 1) (hpos : 0 < κ)
    (b c r x : ℝ) :
    (holds σ ((α : ℝ) * x ^ 2 + b * x + c) r ↔
        holds σ ((x + b * (κ : ℝ)) ^ 2)
          (b * (κ : ℝ) * (b * (κ : ℝ)) + ((-2 * κ : ℚ) : ℝ) * (c + ((-1 : ℚ) : ℝ) * r))) ∧
      (holds σ r ((α : ℝ) * x ^ 2 + b * x + c) ↔
        holds σ (b * (κ : ℝ) * (b * (κ : ℝ)) + ((-2 * κ : ℚ) : ℝ) * (c + ((-1 : ℚ) : ℝ) * r))
          ((x + b * (κ : ℝ)) ^ 2)) := by
  have hk : 2 * (α : ℝ) * (κ : ℝ) = 1 := by exact_mod_cast hκ
  have hkp : (0 : ℝ) < (κ : ℝ) := by exact_mod_cast hpos
  have hα : (0 : ℝ) < (α : ℝ) := by nlinarith
  have key : (α : ℝ) * x ^ 2 + b * x + c - r = (α : ℝ) * ((x + b * (κ : ℝ)) ^ 2 -
      (b * (κ : ℝ) * (b * (κ : ℝ)) + ((-2 * κ : ℚ) : ℝ) * (c + ((-1 : ℚ) : ℝ) * r))) := by
    push_cast
    have e1 : (α : ℝ) * (2 * b * (κ : ℝ)) = b := by linear_combination b * hk
    have e2 : (α : ℝ) * (2 * (κ : ℝ)) = 1 := by linear_combination hk
    linear_combination (-x) * e1 + (-(c - r)) * e2
  cases σ <;> simp only [holds, Bool.false_eq_true, if_false, if_true] <;> constructor <;>
    constructor <;> intro h <;> nlinarith

/-- The other way round where `α` is negative. -/
private theorem holds_vertex_neg (σ : Bool) {α κ : ℚ} (hκ : 2 * α * κ = 1) (hneg : κ < 0)
    (b c r x : ℝ) :
    (holds σ ((α : ℝ) * x ^ 2 + b * x + c) r ↔
        holds σ (b * (κ : ℝ) * (b * (κ : ℝ)) + ((-2 * κ : ℚ) : ℝ) * (c + ((-1 : ℚ) : ℝ) * r))
          ((x + b * (κ : ℝ)) ^ 2)) ∧
      (holds σ r ((α : ℝ) * x ^ 2 + b * x + c) ↔
        holds σ ((x + b * (κ : ℝ)) ^ 2)
          (b * (κ : ℝ) * (b * (κ : ℝ)) + ((-2 * κ : ℚ) : ℝ) * (c + ((-1 : ℚ) : ℝ) * r))) := by
  have hk : 2 * (α : ℝ) * (κ : ℝ) = 1 := by exact_mod_cast hκ
  have hkn : (κ : ℝ) < 0 := by exact_mod_cast hneg
  have hα : (α : ℝ) < 0 := by nlinarith
  have key : (α : ℝ) * x ^ 2 + b * x + c - r = (α : ℝ) * ((x + b * (κ : ℝ)) ^ 2 -
      (b * (κ : ℝ) * (b * (κ : ℝ)) + ((-2 * κ : ℚ) : ℝ) * (c + ((-1 : ℚ) : ℝ) * r))) := by
    push_cast
    have e1 : (α : ℝ) * (2 * b * (κ : ℝ)) = b := by linear_combination b * hk
    have e2 : (α : ℝ) * (2 * (κ : ℝ)) = 1 := by linear_combination hk
    linear_combination (-x) * e1 + (-(c - r)) * e2
  cases σ <;> simp only [holds, Bool.false_eq_true, if_false, if_true] <;> constructor <;>
    constructor <;> intro h <;> nlinarith

/-- A comparison with a function of degree two on its left whose leading
coefficient is positive: a number `d` is not negative and the axis is
between the roots. With `h = β·κ`, where `κ` is the inverse of `2·α`, that
number is `d = h·h + ν·(γ + (-1)·r)` with `ν = -2·κ`, and the roots are
`-h - sqrt(d)` and `-h + sqrt(d)`. The conjunction is evaluated from the
left, so the roots are asked for only where they exist. -/
theorem solve_square_left (σ : Bool) {f : ℝ → Option ℝ} {α : ℚ} {β γ m n k z : Option ℝ}
    (r : Option ℝ) (κ ν : ℚ) (hf : Parabola f α β γ)
    (hκ : decide (2 * α * κ = 1 ∧ 0 < κ ∧ ν = -2 * κ) = true)
    (hm : m = some (Numeric.denote (s := .real) (-1 : ℚ)))
    (hn : n = some (Numeric.denote (s := .real) ν))
    (hk : k = some (Numeric.denote (s := .real) κ))
    (hz : z = some (Numeric.denote (s := .real) (0 : ℚ))) (x : ℝ) :
    compare σ (f x) r =
      Value.and (compare σ z (Value.add (Value.mul (Value.mul β k) (Value.mul β k)) (Value.mul n
        (Value.add γ (Value.mul m r))))) (Value.and (compare σ (Value.add (Value.mul m (Value.mul
        β k)) (Value.mul m (Functions.sqrtR.apply (Value.add (Value.mul (Value.mul β k)
        (Value.mul β k)) (Value.mul n (Value.add γ (Value.mul m r))))))) (some x)) (compare σ
        (some x) (Value.add (Value.mul m (Value.mul β k)) (Functions.sqrtR.apply (Value.add
        (Value.mul (Value.mul β k) (Value.mul β k)) (Value.mul n (Value.add γ (Value.mul m
        r)))))))) := by
  obtain ⟨hκ1, hsign, rfl⟩ := of_decide_eq_true hκ
  subst hm hn hk hz
  rw [hf.equation]
  rcases β with _ | b
  · simp [Value.add, Value.mul, Value.and, compare_missing_left, compare_missing_right]
  rcases γ with _ | c
  · simp [Value.add, Value.mul, Value.and, compare_missing_left, compare_missing_right]
  rcases r with _ | r
  · simp [Value.add, Value.mul, Value.and, compare_missing_left, compare_missing_right]
  have key := (holds_vertex σ hκ1 hsign b c r x).1.trans (holds_inside σ _ _ x)
  simp only [Value.add, Value.mul, Numeric.denote, sqrt_apply, Rat.cast_zero]
  have e1 : ((-1 : ℚ) : ℝ) * (b * (κ : ℝ)) + ((-1 : ℚ) : ℝ) * Real.sqrt (b * (κ : ℝ) * (b * (κ : ℝ)) +
      ((-2 * κ : ℚ) : ℝ) * (c + ((-1 : ℚ) : ℝ) * r)) = -(b * (κ : ℝ)) - Real.sqrt (b * (κ : ℝ) *
      (b * (κ : ℝ)) + ((-2 * κ : ℚ) : ℝ) * (c + ((-1 : ℚ) : ℝ) * r)) := by push_cast; ring
  have e2 : ((-1 : ℚ) : ℝ) * (b * (κ : ℝ)) + Real.sqrt (b * (κ : ℝ) * (b * (κ : ℝ)) +
      ((-2 * κ : ℚ) : ℝ) * (c + ((-1 : ℚ) : ℝ) * r)) = -(b * (κ : ℝ)) + Real.sqrt (b * (κ : ℝ) *
      (b * (κ : ℝ)) + ((-2 * κ : ℚ) : ℝ) * (c + ((-1 : ℚ) : ℝ) * r)) := by push_cast; ring
  rw [← e1, ← e2] at key
  generalize b * (κ : ℝ) * (b * (κ : ℝ)) + ((-2 * κ : ℚ) : ℝ) * (c + ((-1 : ℚ) : ℝ) * r) = D at key ⊢
  by_cases h : 0 ≤ D
  · simp only [if_pos h, compare_real, and_some]
    congr 1
    rw [← Bool.decide_and, ← Bool.decide_and]
    exact decide_eq_decide.2 key
  · have hno : ¬ holds σ 0 D := by
      intro h0
      apply h
      cases σ
      · exact h0
      · exact le_of_lt h0
    simp only [if_neg h, compare_real, compare_missing_left, compare_missing_right,
      decide_eq_false hno]
    show _ = some false
    congr 1
    exact decide_eq_false (fun hP => hno (key.1 hP).1)

/-- With the function on the right: `d` is not positive, or the axis is
outside the roots. The disjunction is evaluated from the left, so here too
the roots are asked for only where they exist. -/
theorem solve_square_right (σ : Bool) {f : ℝ → Option ℝ} {α : ℚ} {β γ m n k z : Option ℝ}
    (r : Option ℝ) (κ ν : ℚ) (hf : Parabola f α β γ)
    (hκ : decide (2 * α * κ = 1 ∧ 0 < κ ∧ ν = -2 * κ) = true)
    (hm : m = some (Numeric.denote (s := .real) (-1 : ℚ)))
    (hn : n = some (Numeric.denote (s := .real) ν))
    (hk : k = some (Numeric.denote (s := .real) κ))
    (hz : z = some (Numeric.denote (s := .real) (0 : ℚ))) (x : ℝ) :
    compare σ r (f x) =
      Value.or (compare σ (Value.add (Value.mul (Value.mul β k) (Value.mul β k)) (Value.mul n
        (Value.add γ (Value.mul m r)))) z) (Value.or (compare σ (some x) (Value.add (Value.mul m
        (Value.mul β k)) (Value.mul m (Functions.sqrtR.apply (Value.add (Value.mul (Value.mul β
        k) (Value.mul β k)) (Value.mul n (Value.add γ (Value.mul m r)))))))) (compare σ
        (Value.add (Value.mul m (Value.mul β k)) (Functions.sqrtR.apply (Value.add (Value.mul
        (Value.mul β k) (Value.mul β k)) (Value.mul n (Value.add γ (Value.mul m r)))))) (some
        x))) := by
  obtain ⟨hκ1, hsign, rfl⟩ := of_decide_eq_true hκ
  subst hm hn hk hz
  rw [hf.equation]
  rcases β with _ | b
  · cases r <;> simp [Value.add, Value.mul, Value.or, compare_missing_left, compare_missing_right]
  rcases γ with _ | c
  · cases r <;> simp [Value.add, Value.mul, Value.or, compare_missing_left, compare_missing_right]
  rcases r with _ | r
  · simp [Value.add, Value.mul, Value.or, compare_missing_left, compare_missing_right]
  have key := (holds_vertex σ hκ1 hsign b c r x).2.trans (holds_outside σ _ _ x)
  simp only [Value.add, Value.mul, Numeric.denote, sqrt_apply, Rat.cast_zero]
  have e1 : ((-1 : ℚ) : ℝ) * (b * (κ : ℝ)) + ((-1 : ℚ) : ℝ) * Real.sqrt (b * (κ : ℝ) * (b * (κ : ℝ)) +
      ((-2 * κ : ℚ) : ℝ) * (c + ((-1 : ℚ) : ℝ) * r)) = -(b * (κ : ℝ)) - Real.sqrt (b * (κ : ℝ) *
      (b * (κ : ℝ)) + ((-2 * κ : ℚ) : ℝ) * (c + ((-1 : ℚ) : ℝ) * r)) := by push_cast; ring
  have e2 : ((-1 : ℚ) : ℝ) * (b * (κ : ℝ)) + Real.sqrt (b * (κ : ℝ) * (b * (κ : ℝ)) +
      ((-2 * κ : ℚ) : ℝ) * (c + ((-1 : ℚ) : ℝ) * r)) = -(b * (κ : ℝ)) + Real.sqrt (b * (κ : ℝ) *
      (b * (κ : ℝ)) + ((-2 * κ : ℚ) : ℝ) * (c + ((-1 : ℚ) : ℝ) * r)) := by push_cast; ring
  rw [← e1, ← e2] at key
  generalize b * (κ : ℝ) * (b * (κ : ℝ)) + ((-2 * κ : ℚ) : ℝ) * (c + ((-1 : ℚ) : ℝ) * r) = D at key ⊢
  by_cases h : 0 ≤ D
  · simp only [if_pos h, compare_real, or_some]
    congr 1
    rw [← Bool.decide_or, ← Bool.decide_or]
    exact decide_eq_decide.2 key
  · have hyes : holds σ D 0 := by
      have hlt : D < 0 := not_le.1 h
      cases σ
      · exact le_of_lt hlt
      · exact hlt
    simp only [if_neg h, compare_real, compare_missing_left, compare_missing_right,
      decide_eq_true hyes]
    show _ = some true
    congr 1
    exact decide_eq_true (key.2 (Or.inl hyes))

/-- With a negative leading coefficient and the function on the left: outside
the roots too. -/
theorem solve_square_left_neg (σ : Bool) {f : ℝ → Option ℝ} {α : ℚ} {β γ m n k z : Option ℝ}
    (r : Option ℝ) (κ ν : ℚ) (hf : Parabola f α β γ)
    (hκ : decide (2 * α * κ = 1 ∧ κ < 0 ∧ ν = -2 * κ) = true)
    (hm : m = some (Numeric.denote (s := .real) (-1 : ℚ)))
    (hn : n = some (Numeric.denote (s := .real) ν))
    (hk : k = some (Numeric.denote (s := .real) κ))
    (hz : z = some (Numeric.denote (s := .real) (0 : ℚ))) (x : ℝ) :
    compare σ (f x) r =
      Value.or (compare σ (Value.add (Value.mul (Value.mul β k) (Value.mul β k)) (Value.mul n
        (Value.add γ (Value.mul m r)))) z) (Value.or (compare σ (some x) (Value.add (Value.mul m
        (Value.mul β k)) (Value.mul m (Functions.sqrtR.apply (Value.add (Value.mul (Value.mul β
        k) (Value.mul β k)) (Value.mul n (Value.add γ (Value.mul m r)))))))) (compare σ
        (Value.add (Value.mul m (Value.mul β k)) (Functions.sqrtR.apply (Value.add (Value.mul
        (Value.mul β k) (Value.mul β k)) (Value.mul n (Value.add γ (Value.mul m r)))))) (some
        x))) := by
  obtain ⟨hκ1, hsign, rfl⟩ := of_decide_eq_true hκ
  subst hm hn hk hz
  rw [hf.equation]
  rcases β with _ | b
  · simp [Value.add, Value.mul, Value.or, compare_missing_left, compare_missing_right]
  rcases γ with _ | c
  · simp [Value.add, Value.mul, Value.or, compare_missing_left, compare_missing_right]
  rcases r with _ | r
  · simp [Value.add, Value.mul, Value.or, compare_missing_left, compare_missing_right]
  have key := (holds_vertex_neg σ hκ1 hsign b c r x).1.trans (holds_outside σ _ _ x)
  simp only [Value.add, Value.mul, Numeric.denote, sqrt_apply, Rat.cast_zero]
  have e1 : ((-1 : ℚ) : ℝ) * (b * (κ : ℝ)) + ((-1 : ℚ) : ℝ) * Real.sqrt (b * (κ : ℝ) * (b * (κ : ℝ)) +
      ((-2 * κ : ℚ) : ℝ) * (c + ((-1 : ℚ) : ℝ) * r)) = -(b * (κ : ℝ)) - Real.sqrt (b * (κ : ℝ) *
      (b * (κ : ℝ)) + ((-2 * κ : ℚ) : ℝ) * (c + ((-1 : ℚ) : ℝ) * r)) := by push_cast; ring
  have e2 : ((-1 : ℚ) : ℝ) * (b * (κ : ℝ)) + Real.sqrt (b * (κ : ℝ) * (b * (κ : ℝ)) +
      ((-2 * κ : ℚ) : ℝ) * (c + ((-1 : ℚ) : ℝ) * r)) = -(b * (κ : ℝ)) + Real.sqrt (b * (κ : ℝ) *
      (b * (κ : ℝ)) + ((-2 * κ : ℚ) : ℝ) * (c + ((-1 : ℚ) : ℝ) * r)) := by push_cast; ring
  rw [← e1, ← e2] at key
  generalize b * (κ : ℝ) * (b * (κ : ℝ)) + ((-2 * κ : ℚ) : ℝ) * (c + ((-1 : ℚ) : ℝ) * r) = D at key ⊢
  by_cases h : 0 ≤ D
  · simp only [if_pos h, compare_real, or_some]
    congr 1
    rw [← Bool.decide_or, ← Bool.decide_or]
    exact decide_eq_decide.2 key
  · have hyes : holds σ D 0 := by
      have hlt : D < 0 := not_le.1 h
      cases σ
      · exact le_of_lt hlt
      · exact hlt
    simp only [if_neg h, compare_real, compare_missing_left, compare_missing_right,
      decide_eq_true hyes]
    show _ = some true
    congr 1
    exact decide_eq_true (key.2 (Or.inl hyes))

/-- And with the function on the right: between the roots. -/
theorem solve_square_right_neg (σ : Bool) {f : ℝ → Option ℝ} {α : ℚ} {β γ m n k z : Option ℝ}
    (r : Option ℝ) (κ ν : ℚ) (hf : Parabola f α β γ)
    (hκ : decide (2 * α * κ = 1 ∧ κ < 0 ∧ ν = -2 * κ) = true)
    (hm : m = some (Numeric.denote (s := .real) (-1 : ℚ)))
    (hn : n = some (Numeric.denote (s := .real) ν))
    (hk : k = some (Numeric.denote (s := .real) κ))
    (hz : z = some (Numeric.denote (s := .real) (0 : ℚ))) (x : ℝ) :
    compare σ r (f x) =
      Value.and (compare σ z (Value.add (Value.mul (Value.mul β k) (Value.mul β k)) (Value.mul n
        (Value.add γ (Value.mul m r))))) (Value.and (compare σ (Value.add (Value.mul m (Value.mul
        β k)) (Value.mul m (Functions.sqrtR.apply (Value.add (Value.mul (Value.mul β k)
        (Value.mul β k)) (Value.mul n (Value.add γ (Value.mul m r))))))) (some x)) (compare σ
        (some x) (Value.add (Value.mul m (Value.mul β k)) (Functions.sqrtR.apply (Value.add
        (Value.mul (Value.mul β k) (Value.mul β k)) (Value.mul n (Value.add γ (Value.mul m
        r)))))))) := by
  obtain ⟨hκ1, hsign, rfl⟩ := of_decide_eq_true hκ
  subst hm hn hk hz
  rw [hf.equation]
  rcases β with _ | b
  · cases r <;> simp [Value.add, Value.mul, Value.and, compare_missing_left, compare_missing_right]
  rcases γ with _ | c
  · cases r <;> simp [Value.add, Value.mul, Value.and, compare_missing_left, compare_missing_right]
  rcases r with _ | r
  · simp [Value.add, Value.mul, Value.and, compare_missing_left, compare_missing_right]
  have key := (holds_vertex_neg σ hκ1 hsign b c r x).2.trans (holds_inside σ _ _ x)
  simp only [Value.add, Value.mul, Numeric.denote, sqrt_apply, Rat.cast_zero]
  have e1 : ((-1 : ℚ) : ℝ) * (b * (κ : ℝ)) + ((-1 : ℚ) : ℝ) * Real.sqrt (b * (κ : ℝ) * (b * (κ : ℝ)) +
      ((-2 * κ : ℚ) : ℝ) * (c + ((-1 : ℚ) : ℝ) * r)) = -(b * (κ : ℝ)) - Real.sqrt (b * (κ : ℝ) *
      (b * (κ : ℝ)) + ((-2 * κ : ℚ) : ℝ) * (c + ((-1 : ℚ) : ℝ) * r)) := by push_cast; ring
  have e2 : ((-1 : ℚ) : ℝ) * (b * (κ : ℝ)) + Real.sqrt (b * (κ : ℝ) * (b * (κ : ℝ)) +
      ((-2 * κ : ℚ) : ℝ) * (c + ((-1 : ℚ) : ℝ) * r)) = -(b * (κ : ℝ)) + Real.sqrt (b * (κ : ℝ) *
      (b * (κ : ℝ)) + ((-2 * κ : ℚ) : ℝ) * (c + ((-1 : ℚ) : ℝ) * r)) := by push_cast; ring
  rw [← e1, ← e2] at key
  generalize b * (κ : ℝ) * (b * (κ : ℝ)) + ((-2 * κ : ℚ) : ℝ) * (c + ((-1 : ℚ) : ℝ) * r) = D at key ⊢
  by_cases h : 0 ≤ D
  · simp only [if_pos h, compare_real, and_some]
    congr 1
    rw [← Bool.decide_and, ← Bool.decide_and]
    exact decide_eq_decide.2 key
  · have hno : ¬ holds σ 0 D := by
      intro h0
      apply h
      cases σ
      · exact h0
      · exact le_of_lt h0
    simp only [if_neg h, compare_real, compare_missing_left, compare_missing_right,
      decide_eq_false hno]
    show _ = some false
    congr 1
    exact decide_eq_false (fun hP => hno (key.1 hP).1)

/-- A function of degree one times a term that does not mention the axis. -/
theorem Parabola.times {g : ℝ → Option ℝ} {α : ℚ} {β γ : Option ℝ} (t : Option ℝ)
    (hα : decide (α = 0) = true) (h : Parabola g α β γ) :
    Parabola (fun x => Value.mul t (g x)) 0 (Value.mul t β) (Value.mul t γ) := by
  obtain rfl := of_decide_eq_true hα
  refine ⟨fun x => ?_⟩
  show Value.mul t (g x) = _
  rw [h.equation]
  rcases t with _ | t <;> rcases β with _ | b <;> rcases γ with _ | c <;>
    first
      | rfl
      | (simp only [Value.add, Value.mul, Option.some.injEq]; push_cast; ring)

/-- The same with the term behind the function. -/
theorem Parabola.timed {g : ℝ → Option ℝ} {α : ℚ} {β γ : Option ℝ} (t : Option ℝ)
    (hα : decide (α = 0) = true) (h : Parabola g α β γ) :
    Parabola (fun x => Value.mul (g x) t) 0 (Value.mul t β) (Value.mul t γ) := by
  obtain rfl := of_decide_eq_true hα
  refine ⟨fun x => ?_⟩
  show Value.mul (g x) t = _
  rw [h.equation]
  rcases t with _ | t <;> rcases β with _ | b <;> rcases γ with _ | c <;>
    first
      | rfl
      | (simp only [Value.add, Value.mul, Option.some.injEq]; push_cast; ring)

/-- A comparison of a function of degree one with a number as a bound of the
axis, from the side that the sign of the slope gives. -/
private theorem slope_cases (σ : Bool) (b c r x : ℝ) :
    (0 < b → (holds σ (b * x + c) r ↔ holds σ x ((r + -1 * c) * b⁻¹))) ∧
    (b < 0 → (holds σ (b * x + c) r ↔ holds σ ((r + -1 * c) * b⁻¹) x)) ∧
    (0 < b → (holds σ r (b * x + c) ↔ holds σ ((r + -1 * c) * b⁻¹) x)) ∧
    (b < 0 → (holds σ r (b * x + c) ↔ holds σ x ((r + -1 * c) * b⁻¹))) := by
  refine ⟨fun hb => ?_, fun hb => ?_, fun hb => ?_, fun hb => ?_⟩ <;>
    cases σ <;> simp only [holds, Bool.false_eq_true, if_false, if_true] <;>
    rw [← div_eq_mul_inv]
  · rw [le_div_iff₀ hb]; constructor <;> intro h <;> linarith
  · rw [lt_div_iff₀ hb]; constructor <;> intro h <;> linarith
  · rw [div_le_iff_of_neg hb]; constructor <;> intro h <;> linarith
  · rw [div_lt_iff_of_neg hb]; constructor <;> intro h <;> linarith
  · rw [div_le_iff₀ hb]; constructor <;> intro h <;> linarith
  · rw [div_lt_iff₀ hb]; constructor <;> intro h <;> linarith
  · rw [le_div_iff_of_neg hb]; constructor <;> intro h <;> linarith
  · rw [lt_div_iff_of_neg hb]; constructor <;> intro h <;> linarith

private theorem lt_real (a b : ℝ) : Value.lt (some a) (some b) = some (decide (a < b)) := rfl

private theorem lt_none_right (a : Option ℝ) : Value.lt a none = none := by cases a <;> rfl

private theorem nonzero_real (b : ℝ) : Value.nonzero (some b) = some (decide (b ≠ 0)) := by
  simp [Value.nonzero]

private theorem inv_real {b : ℝ} (hb : b ≠ 0) : Value.inv (some b) = some b⁻¹ := by
  simp [Value.inv, hb]

/-- The three cases of a slope: the value of the disjunction. -/
private theorem slope_value (b : ℝ) (t u v : Option Bool) :
    Value.or (Value.and (Value.lt (some 0) (some b)) t)
        (Value.or (Value.and (Value.lt (some b) (some 0)) u)
          (Value.and (Value.not (Value.nonzero (some b))) v)) =
      if 0 < b then Value.or t (some false) else if b < 0 then Value.or u (some false)
        else v := by
  rw [lt_real, lt_real, nonzero_real]
  by_cases hp : 0 < b
  · have hn : ¬ b < 0 := not_lt.2 hp.le
    have h0 : b ≠ 0 := hp.ne'
    simp only [hp, hn, h0, decide_true, decide_false, ne_eq, not_false_eq_true, if_true]
    cases t <;> rfl
  · by_cases hn : b < 0
    · have h0 : b ≠ 0 := hn.ne
      simp only [hp, hn, h0, decide_true, decide_false, ne_eq, not_false_eq_true, if_true, if_false]
      rcases u with _ | _ | _ <;> rfl
    · have h0 : b = 0 := le_antisymm (not_lt.1 hp) (not_lt.1 hn)
      subst h0
      simp only [lt_self_iff_false, decide_false, ne_eq, not_true_eq_false, if_false]
      rfl

/-- A comparison with a function of degree one on its left whose slope is a
term: where the slope is positive it is an upper bound of the axis, where
the slope is negative a lower bound, and where the slope is zero it is the
comparison of what the function has beside the axis with the other side.
The disjunction and its conjunctions are evaluated from the left, so the
quotient is asked for only where the slope is not zero. -/
private theorem solve_slope_left (σ : Bool) {f : ℝ → Option ℝ} {α : ℚ} {β γ m z : Option ℝ}
    (r : Option ℝ) (hf : Parabola f α β γ) (hα : decide (α = 0) = true)
    (hm : m = some (Numeric.denote (s := .real) (-1 : ℚ)))
    (hz : z = some (Numeric.denote (s := .real) (0 : ℚ))) (x : ℝ) :
    compare σ (f x) r =
      Value.or (Value.and (Value.lt z β)
          (compare σ (some x) (Value.mul (Value.add r (Value.mul m γ)) (Value.inv β))))
        (Value.or (Value.and (Value.lt β z)
            (compare σ (Value.mul (Value.add r (Value.mul m γ)) (Value.inv β)) (some x)))
          (Value.and (Value.not (Value.nonzero β)) (compare σ γ r))) := by
  obtain rfl := of_decide_eq_true hα
  subst hm hz
  rw [hf.equation]
  rcases β with _ | b
  · rw [lt_none_right]
    cases γ <;> exact compare_missing_left σ r
  have hzero : (Numeric.denote (s := .real) (0 : ℚ)) = (0 : ℝ) := by simp [Numeric.denote]
  rw [hzero, slope_value]
  rcases γ with _ | c
  · have hl : compare σ (Value.add (Value.add (some (((0 : ℚ) : ℝ) * x ^ 2)) (Value.mul (some b) (some x))) none) r = none :=
      compare_missing_left σ r
    rw [hl]
    have ht : Value.mul (Value.add r (Value.mul (some (Numeric.denote (s := .real) (-1 : ℚ))) none)) (Value.inv (some b)) = none := by
      cases r <;> rfl
    rw [ht, compare_missing_right, compare_missing_left, compare_missing_left]
    split_ifs <;> rfl
  rcases r with _ | r
  · rw [compare_missing_right, compare_missing_right]
    have ht : Value.mul (Value.add (none : Option ℝ) (Value.mul (some (Numeric.denote (s := .real) (-1 : ℚ))) (some c))) (Value.inv (some b)) = none := rfl
    rw [ht, compare_missing_right, compare_missing_left]
    split_ifs <;> rfl
  have hl : Value.add (Value.add (some (((0 : ℚ) : ℝ) * x ^ 2)) (Value.mul (some b) (some x))) (some c) = some (b * x + c) := by
    simp [Value.add, Value.mul]
  rw [hl]
  obtain ⟨h1, h2, -, -⟩ := slope_cases σ b c r x
  by_cases hp : 0 < b
  · rw [if_pos hp, inv_real hp.ne']
    show compare σ (some (b * x + c)) (some r) = Value.or (compare σ (some x) (some ((r + Numeric.denote (s := .real) (-1 : ℚ) * c) * b⁻¹))) (some false)
    have hm1 : (Numeric.denote (s := .real) (-1 : ℚ)) = (-1 : ℝ) := by simp [Numeric.denote]
    rw [hm1, compare_real, compare_real, decide_eq_decide.2 (h1 hp)]
    cases decide (holds σ x ((r + -1 * c) * b⁻¹)) <;> rfl
  · by_cases hn : b < 0
    · rw [if_neg hp, if_pos hn, inv_real hn.ne]
      show compare σ (some (b * x + c)) (some r) = Value.or (compare σ (some ((r + Numeric.denote (s := .real) (-1 : ℚ) * c) * b⁻¹)) (some x)) (some false)
      have hm1 : (Numeric.denote (s := .real) (-1 : ℚ)) = (-1 : ℝ) := by simp [Numeric.denote]
      rw [hm1, compare_real, compare_real, decide_eq_decide.2 (h2 hn)]
      cases decide (holds σ ((r + -1 * c) * b⁻¹) x) <;> rfl
    · rw [if_neg hp, if_neg hn]
      have h0 : b = 0 := le_antisymm (not_lt.1 hp) (not_lt.1 hn)
      subst h0
      rw [compare_real, compare_real]
      congr 1
      apply decide_eq_decide.2
      rw [zero_mul, _root_.zero_add]

/-- The same with the function on the right: a lower bound where the slope
is positive, and an upper bound where it is negative. -/
private theorem solve_slope_right (σ : Bool) {f : ℝ → Option ℝ} {α : ℚ} {β γ m z : Option ℝ}
    (r : Option ℝ) (hf : Parabola f α β γ) (hα : decide (α = 0) = true)
    (hm : m = some (Numeric.denote (s := .real) (-1 : ℚ)))
    (hz : z = some (Numeric.denote (s := .real) (0 : ℚ))) (x : ℝ) :
    compare σ r (f x) =
      Value.or (Value.and (Value.lt z β)
          (compare σ (Value.mul (Value.add r (Value.mul m γ)) (Value.inv β)) (some x)))
        (Value.or (Value.and (Value.lt β z)
            (compare σ (some x) (Value.mul (Value.add r (Value.mul m γ)) (Value.inv β))))
          (Value.and (Value.not (Value.nonzero β)) (compare σ r γ))) := by
  obtain rfl := of_decide_eq_true hα
  subst hm hz
  rw [hf.equation]
  rcases β with _ | b
  · rw [lt_none_right]
    cases γ <;> exact compare_missing_right σ r
  have hzero : (Numeric.denote (s := .real) (0 : ℚ)) = (0 : ℝ) := by simp [Numeric.denote]
  rw [hzero, slope_value]
  rcases γ with _ | c
  · have hl : compare σ r (Value.add (Value.add (some (((0 : ℚ) : ℝ) * x ^ 2)) (Value.mul (some b) (some x))) none) = none :=
      compare_missing_right σ r
    rw [hl]
    have ht : Value.mul (Value.add r (Value.mul (some (Numeric.denote (s := .real) (-1 : ℚ))) none)) (Value.inv (some b)) = none := by
      cases r <;> rfl
    rw [ht, compare_missing_right, compare_missing_left, compare_missing_right]
    split_ifs <;> rfl
  rcases r with _ | r
  · rw [compare_missing_left, compare_missing_left]
    have ht : Value.mul (Value.add (none : Option ℝ) (Value.mul (some (Numeric.denote (s := .real) (-1 : ℚ))) (some c))) (Value.inv (some b)) = none := rfl
    rw [ht, compare_missing_right, compare_missing_left]
    split_ifs <;> rfl
  have hl : Value.add (Value.add (some (((0 : ℚ) : ℝ) * x ^ 2)) (Value.mul (some b) (some x))) (some c) = some (b * x + c) := by
    simp [Value.add, Value.mul]
  rw [hl]
  obtain ⟨-, -, h3, h4⟩ := slope_cases σ b c r x
  have hm1 : (Numeric.denote (s := .real) (-1 : ℚ)) = (-1 : ℝ) := by simp [Numeric.denote]
  by_cases hp : 0 < b
  · rw [if_pos hp, inv_real hp.ne']
    show compare σ (some r) (some (b * x + c)) = Value.or (compare σ (some ((r + Numeric.denote (s := .real) (-1 : ℚ) * c) * b⁻¹)) (some x)) (some false)
    rw [hm1, compare_real, compare_real, decide_eq_decide.2 (h3 hp)]
    cases decide (holds σ ((r + -1 * c) * b⁻¹) x) <;> rfl
  · by_cases hn : b < 0
    · rw [if_neg hp, if_pos hn, inv_real hn.ne]
      show compare σ (some r) (some (b * x + c)) = Value.or (compare σ (some x) (some ((r + Numeric.denote (s := .real) (-1 : ℚ) * c) * b⁻¹))) (some false)
      rw [hm1, compare_real, compare_real, decide_eq_decide.2 (h4 hn)]
      cases decide (holds σ x ((r + -1 * c) * b⁻¹)) <;> rfl
    · rw [if_neg hp, if_neg hn]
      have h0 : b = 0 := le_antisymm (not_lt.1 hp) (not_lt.1 hn)
      subst h0
      rw [compare_real, compare_real]
      congr 1
      apply decide_eq_decide.2
      rw [zero_mul, _root_.zero_add]

/-- Two guards of which the second fails where the first holds: the mask by
their disjunction is the sum of their masks. -/
private theorem exclusive_apart {c₁ c₂ : Option Bool} (h : c₁ = some true → c₂ = some false) :
    Exclusive (Value.or c₁ c₂) c₁ c₂ := by
  intro v
  rcases c₁ with _ | _ | _
  · rfl
  · exact (Value.add_zero_left _).symm
  · rw [h rfl]
    exact (Value.add_zero_right _).symm

/-- A disjunction of three guards, with the first two together. -/
private theorem disjunction_assoc (p q r : Option Bool) :
    Value.or p (Value.or q r) = Value.or (Value.or p q) r := by
  rcases p with _ | _ | _ <;> rfl

/-- Where the slope is positive or negative, it is not zero. -/
private theorem slope_flat (β : Option ℝ) (t u v : Option Bool)
    (h : Value.or (Value.and (Value.lt (some (Numeric.denote (s := .real) (0 : ℚ))) β) t)
      (Value.and (Value.lt β (some (Numeric.denote (s := .real) (0 : ℚ)))) u) = some true) :
    Value.and (Value.not (Value.nonzero β)) v = some false := by
  have hzero : (Numeric.denote (s := .real) (0 : ℚ)) = (0 : ℝ) := by simp [Numeric.denote]
  rw [hzero] at h
  rcases β with _ | b
  · rw [lt_none_right] at h
    cases h
  rw [lt_real, lt_real] at h
  by_cases hb : b = 0
  · subst hb
    rw [decide_eq_false (lt_irrefl _)] at h
    cases h
  · rw [nonzero_real, decide_eq_true hb]
    rfl

/-- A comparison with a function of degree one on its left whose slope is a
term, as the cases of a mask: a bound of the axis where the slope is positive
or negative, and what the comparison is where the slope is zero. Of the two at
most one holds. -/
theorem Exclusive.slope_left (σ : Bool) {f : ℝ → Option ℝ} {α : ℚ} {β γ m z : Option ℝ}
    (r : Option ℝ) (hf : Parabola f α β γ) (hα : decide (α = 0) = true)
    (hm : m = some (Numeric.denote (s := .real) (-1 : ℚ)))
    (hz : z = some (Numeric.denote (s := .real) (0 : ℚ))) (x : ℝ) :
    Exclusive (compare σ (f x) r)
      (Value.or (Value.and (Value.lt z β)
          (compare σ (some x) (Value.mul (Value.add r (Value.mul m γ)) (Value.inv β))))
        (Value.and (Value.lt β z)
          (compare σ (Value.mul (Value.add r (Value.mul m γ)) (Value.inv β)) (some x))))
      (Value.and (Value.not (Value.nonzero β)) (compare σ γ r)) := by
  rw [solve_slope_left σ r hf hα hm hz x, disjunction_assoc]
  subst hz
  exact exclusive_apart (slope_flat β _ _ _)

/-- The same with the function on the right. -/
theorem Exclusive.slope_right (σ : Bool) {f : ℝ → Option ℝ} {α : ℚ} {β γ m z : Option ℝ}
    (r : Option ℝ) (hf : Parabola f α β γ) (hα : decide (α = 0) = true)
    (hm : m = some (Numeric.denote (s := .real) (-1 : ℚ)))
    (hz : z = some (Numeric.denote (s := .real) (0 : ℚ))) (x : ℝ) :
    Exclusive (compare σ r (f x))
      (Value.or (Value.and (Value.lt z β)
          (compare σ (Value.mul (Value.add r (Value.mul m γ)) (Value.inv β)) (some x)))
        (Value.and (Value.lt β z)
          (compare σ (some x) (Value.mul (Value.add r (Value.mul m γ)) (Value.inv β)))))
      (Value.and (Value.not (Value.nonzero β)) (compare σ r γ)) := by
  rw [solve_slope_right σ r hf hα hm hz x, disjunction_assoc]
  subst hz
  exact exclusive_apart (slope_flat β _ _ _)

/-- The two cases of a slope that is not zero: where it is positive it is not
negative, so of the two at most one holds. -/
theorem Exclusive.signs (β : Option ℝ) (p q : Option Bool) {z : Option ℝ}
    (hz : z = some (Numeric.denote (s := .real) (0 : ℚ))) :
    Exclusive (Value.or (Value.and (Value.lt z β) p) (Value.and (Value.lt β z) q))
      (Value.and (Value.lt z β) p) (Value.and (Value.lt β z) q) := by
  subst hz
  apply exclusive_apart
  intro h
  have hzero : (Numeric.denote (s := .real) (0 : ℚ)) = (0 : ℝ) := by simp [Numeric.denote]
  rw [hzero] at h ⊢
  rcases β with _ | b
  · rw [lt_none_right] at h
    cases h
  rw [lt_real] at h
  by_cases hb : (0 : ℝ) < b
  · rw [lt_real, decide_eq_false (not_lt.2 hb.le)]
    rfl
  · rw [decide_eq_false hb] at h
    cases h

/-- At that one point it is zero. -/
theorem Linear.zero_at {f : ℝ → Option ℝ} {p : ℚ} {s : Option ℝ} (h : Linear f p s)
    (hp : p ≠ 0) {c : ℝ} (hs : s = some c) : Value.nonzero (f (-c / p)) = some false := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  have h0 : (p : ℝ) * (-c / p) + c = 0 := by field_simp; ring
  rw [h.equation, hs]
  simp [Value.add, Value.nonzero, h0]

/-- Where what the term has beside the axis is missing, the term is missing
at every point. -/
theorem Linear.missing {f : ℝ → Option ℝ} {p : ℚ} (h : Linear f p none) (x : ℝ) :
    Value.nonzero (f x) = none := by
  rw [h.equation]; rfl

/-- A weight that excludes a point of the axis, behind bounds. Under a test,
and where the point exists, it is another weight at every point but that one,
and there the two exist together. Where the test fails it is a zero at every
point, and where the test or the point is missing it is missing at some
point. The point exists where what its term has beside the axis does. -/
structure Excluded (w v : ℝ → Option ℝ) (n : Option Bool) (s : Option ℝ) : Prop where
  missing : n = none → ∃ x, w x = none
  empty : n = some false → ∀ x, w x = some 0
  undecided : n = some true → s = none → ∃ x, w x = none
  holds : n = some true → ∀ c, s = some c →
    ∃ a : ℝ, (∀ x, x ≠ a → w x = v x) ∧ (Value.Defined (w a) ↔ Value.Defined (v a))

/-- Two weights that agree at every point but one, and exist together at that
one, have the same observation. -/
theorem observation_away {w v : ℝ → Option ℝ} {a : ℝ} (away : ∀ x, x ≠ a → w x = v x)
    (point : Value.Defined (w a) ↔ Value.Defined (v a)) :
    partialIntegral volume w = partialIntegral volume v := by
  have missing : ∀ {u : ℝ → Option ℝ} {x : ℝ}, ¬ Value.Defined (u x) → u x = none := by
    intro u x hx
    cases hu : u x with
    | none => rfl
    | some y => exact absurd ⟨y, hu⟩ hx
  by_cases hd : ∀ x, Value.Defined (w x)
  · have hv : ∀ x, Value.Defined (v x) := fun x => by
      by_cases hx : x = a
      · subst hx; exact point.mp (hd x)
      · rw [← away x hx]; exact hd x
    exact partialIntegral_congr_away w v [a] hd hv (fun x hx => away x (hx a (by simp)))
  · obtain ⟨x, hx⟩ := not_forall.mp hd
    have hy : ∃ y, v y = none := by
      by_cases hxa : x = a
      · subst hxa; exact ⟨x, missing (fun h => hx (point.mpr h))⟩
      · exact ⟨x, by rw [← away x hxa]; exact missing hx⟩
    obtain ⟨y, hy⟩ := hy
    rw [partialIntegral_missing (missing hx), partialIntegral_missing hy]

/-- The observation of such a weight is that of the other weight, under the
test and where the point exists, which `s ≤ s` says of the rest of its
term. -/
theorem Excluded.integral {w v : ℝ → Option ℝ} {n : Option Bool} {s : Option ℝ}
    (h : Excluded w v n s) :
    partialIntegral volume w =
      Value.mask n (Value.mask (Value.le s s) (partialIntegral volume v)) := by
  rcases n with _ | _ | _
  · obtain ⟨x, hx⟩ := h.missing rfl
    rw [partialIntegral_missing hx]; rfl
  · rw [zero_observation w (h.empty rfl)]; rfl
  rcases s with _ | c
  · obtain ⟨x, hx⟩ := h.undecided rfl rfl
    rw [partialIntegral_missing hx]; rfl
  · obtain ⟨a, away, point⟩ := h.holds rfl c rfl
    have hle : Value.le (some c) (some c) = some true := by simp [Value.le]
    rw [hle, observation_away away point]; rfl

/-- An excluded point behind a lower and an upper bound: it leaves the weight
under the test that a point is between the bounds. What is behind the
exclusion exists at every point: at the excluded one it is asked for only
without the exclusion. -/
theorem between_excluded (lower s₁ s₂ : Bool) (t₁ t₂ : Option ℝ) {f : ℝ → Option ℝ} {p : ℚ}
    {s : Option ℝ} (hf : Linear f p s) (hp : decide (p ≠ 0) = true) {w v : ℝ → Option ℝ}
    (r : ℝ → Option ℝ)
    (h : ∀ x, w x = Value.mask (axisBound lower s₁ t₁ x)
      (Value.mask (axisBound (!lower) s₂ t₂ x) (Value.mask (Value.nonzero (f x)) (r x))))
    (hv : ∀ x, v x =
      Value.mask (axisBound lower s₁ t₁ x) (Value.mask (axisBound (!lower) s₂ t₂ x) (r x)))
    (hr : ∀ x, Value.Defined (r x)) :
    Excluded w v (boundsMeet lower s₁ s₂ t₁ t₂) s := by
  refine ⟨fun hN => ?_, fun hN x => ?_, fun hN hs => ?_, fun hN c hs => ?_⟩
  · obtain ⟨x, hx⟩ := meet_missing hN (fun x => Value.mask (Value.nonzero (f x)) (r x))
    exact ⟨x, by rw [h x]; exact hx⟩
  · rw [h x]; exact meet_empty hN (fun x => Value.mask (Value.nonzero (f x)) (r x)) x
  · obtain ⟨a, b, x, rfl, rfl, h₁, h₂⟩ := meet_point hN
    subst hs
    refine ⟨x, ?_⟩
    rw [h x, axisBound_real, axisBound_real, decide_eq_true h₁, decide_eq_true h₂, hf.missing]; rfl
  · obtain ⟨a, b, _, rfl, rfl, _, _⟩ := meet_point hN
    have hp' := of_decide_eq_true hp
    refine ⟨-c / p, fun x hx => ?_, ?_⟩
    · rw [h x, hv x, hf.nonzero_away hp' hs hx]; rfl
    · obtain ⟨y, hy⟩ := hr (-c / p)
      rw [h, hv, axisBound_real, axisBound_real, hf.zero_at hp' hs, hy]
      by_cases h₁ : meets lower s₁ a (-c / p) <;> by_cases h₂ : meets (!lower) s₂ b (-c / p) <;>
        simp [h₁, h₂, Value.mask, Value.Defined]

/-- An excluded point behind a single bound: a half-line is never empty, so
the test is only that the term of the bound exists. -/
theorem beyond_excluded (lower σ : Bool) (t : Option ℝ) {f : ℝ → Option ℝ} {p : ℚ}
    {s : Option ℝ} (hf : Linear f p s) (hp : decide (p ≠ 0) = true) {w v : ℝ → Option ℝ}
    (r : ℝ → Option ℝ)
    (h : ∀ x, w x = Value.mask (axisBound lower σ t x) (Value.mask (Value.nonzero (f x)) (r x)))
    (hv : ∀ x, v x = Value.mask (axisBound lower σ t x) (r x))
    (hr : ∀ x, Value.Defined (r x)) :
    Excluded w v (Value.le t t) s := by
  rcases t with _ | a
  · refine ⟨fun _ => ⟨0, by rw [h 0, axisBound_missing]; rfl⟩, fun hN => ?_, fun hN => ?_,
      fun hN => ?_⟩ <;> cases hN
  · have hle : Value.le (some a) (some a) = some true := by simp [Value.le]
    have hp' := of_decide_eq_true hp
    refine ⟨fun hN => ?_, fun hN => ?_, fun _ hs => ?_, fun _ c hs => ?_⟩
    · rw [hle] at hN; cases hN
    · rw [hle] at hN; cases hN
    · obtain ⟨x, hx⟩ := meets_beyond lower σ a
      subst hs
      exact ⟨x, by rw [h x, axisBound_real, decide_eq_true hx, hf.missing]; rfl⟩
    · refine ⟨-c / p, fun x hx => ?_, ?_⟩
      · rw [h x, hv x, hf.nonzero_away hp' hs hx]; rfl
      · obtain ⟨y, hy⟩ := hr (-c / p)
        rw [h, hv, axisBound_real, hf.zero_at hp' hs, hy]
        by_cases h₁ : meets lower σ a (-c / p) <;> simp [h₁, Value.mask, Value.Defined]

/-- An excluded point at the front of a weight: there is no test. -/
theorem front_excluded {f : ℝ → Option ℝ} {p : ℚ} {s : Option ℝ} (hf : Linear f p s)
    (hp : decide (p ≠ 0) = true) {w v : ℝ → Option ℝ} (r : ℝ → Option ℝ)
    (h : ∀ x, w x = Value.mask (Value.nonzero (f x)) (r x)) (hv : ∀ x, v x = r x)
    (hr : ∀ x, Value.Defined (r x)) :
    Excluded w v (some true) s := by
  have hp' := of_decide_eq_true hp
  refine ⟨fun hN => ?_, fun hN => ?_, fun _ hs => ?_, fun _ c hs => ?_⟩
  · cases hN
  · cases hN
  · subst hs
    exact ⟨0, by rw [h 0, hf.missing]; rfl⟩
  · refine ⟨-c / p, fun x hx => ?_, ?_⟩
    · rw [h x, hv x, hf.nonzero_away hp' hs hx]; rfl
    · rw [h, hv, hf.zero_at hp' hs]
      exact ⟨fun _ => hr _, fun _ => ⟨0, rfl⟩⟩

/-- A weight on a point only, behind a lower and an upper bound: the negation
of an exclusion. Under the same test, and where the point exists, it is a zero
at every point but that one. -/
theorem between_only (lower s₁ s₂ : Bool) (t₁ t₂ : Option ℝ) {f : ℝ → Option ℝ} {p : ℚ}
    {s : Option ℝ} (hf : Linear f p s) (hp : decide (p ≠ 0) = true) {w : ℝ → Option ℝ}
    (r : ℝ → Option ℝ)
    (h : ∀ x, w x = Value.mask (axisBound lower s₁ t₁ x)
      (Value.mask (axisBound (!lower) s₂ t₂ x)
        (Value.mask (Value.not (Value.nonzero (f x))) (r x))))
    (hr : ∀ x, Value.Defined (r x)) :
    Excluded w (fun _ => some 0) (boundsMeet lower s₁ s₂ t₁ t₂) s := by
  refine ⟨fun hN => ?_, fun hN x => ?_, fun hN hs => ?_, fun hN c hs => ?_⟩
  · obtain ⟨x, hx⟩ :=
      meet_missing hN (fun x => Value.mask (Value.not (Value.nonzero (f x))) (r x))
    exact ⟨x, by rw [h x]; exact hx⟩
  · rw [h x]
    exact meet_empty hN (fun x => Value.mask (Value.not (Value.nonzero (f x))) (r x)) x
  · obtain ⟨a, b, x, rfl, rfl, h₁, h₂⟩ := meet_point hN
    subst hs
    refine ⟨x, ?_⟩
    rw [h x, axisBound_real, axisBound_real, decide_eq_true h₁, decide_eq_true h₂, hf.missing]; rfl
  · obtain ⟨a, b, _, rfl, rfl, _, _⟩ := meet_point hN
    have hp' := of_decide_eq_true hp
    refine ⟨-c / p, fun x hx => ?_, ?_⟩
    · rw [h x, axisBound_real, axisBound_real, hf.nonzero_away hp' hs hx]
      by_cases h₁ : meets lower s₁ a x <;> by_cases h₂ : meets (!lower) s₂ b x <;>
        simp [h₁, h₂, Value.mask, Value.not]
    · obtain ⟨y, hy⟩ := hr (-c / p)
      rw [h, axisBound_real, axisBound_real, hf.zero_at hp' hs, hy]
      by_cases h₁ : meets lower s₁ a (-c / p) <;> by_cases h₂ : meets (!lower) s₂ b (-c / p) <;>
        simp [h₁, h₂, Value.mask, Value.not, Value.Defined]

/-- The same behind a single bound. -/
theorem beyond_only (lower σ : Bool) (t : Option ℝ) {f : ℝ → Option ℝ} {p : ℚ}
    {s : Option ℝ} (hf : Linear f p s) (hp : decide (p ≠ 0) = true) {w : ℝ → Option ℝ}
    (r : ℝ → Option ℝ)
    (h : ∀ x, w x = Value.mask (axisBound lower σ t x)
      (Value.mask (Value.not (Value.nonzero (f x))) (r x)))
    (hr : ∀ x, Value.Defined (r x)) :
    Excluded w (fun _ => some 0) (Value.le t t) s := by
  rcases t with _ | a
  · refine ⟨fun _ => ⟨0, by rw [h 0, axisBound_missing]; rfl⟩, fun hN => ?_, fun hN => ?_,
      fun hN => ?_⟩ <;> cases hN
  · have hle : Value.le (some a) (some a) = some true := by simp [Value.le]
    have hp' := of_decide_eq_true hp
    refine ⟨fun hN => ?_, fun hN => ?_, fun _ hs => ?_, fun _ c hs => ?_⟩
    · rw [hle] at hN; cases hN
    · rw [hle] at hN; cases hN
    · obtain ⟨x, hx⟩ := meets_beyond lower σ a
      subst hs
      exact ⟨x, by rw [h x, axisBound_real, decide_eq_true hx, hf.missing]; rfl⟩
    · refine ⟨-c / p, fun x hx => ?_, ?_⟩
      · rw [h x, axisBound_real, hf.nonzero_away hp' hs hx]
        by_cases h₁ : meets lower σ a x <;> simp [h₁, Value.mask, Value.not]
      · obtain ⟨y, hy⟩ := hr (-c / p)
        rw [h, axisBound_real, hf.zero_at hp' hs, hy]
        by_cases h₁ : meets lower σ a (-c / p) <;> simp [h₁, Value.mask, Value.not, Value.Defined]

/-- The same at the front of a weight. -/
theorem front_only {f : ℝ → Option ℝ} {p : ℚ} {s : Option ℝ} (hf : Linear f p s)
    (hp : decide (p ≠ 0) = true) {w : ℝ → Option ℝ} (r : ℝ → Option ℝ)
    (h : ∀ x, w x = Value.mask (Value.not (Value.nonzero (f x))) (r x))
    (hr : ∀ x, Value.Defined (r x)) :
    Excluded w (fun _ => some 0) (some true) s := by
  have hp' := of_decide_eq_true hp
  refine ⟨fun hN => ?_, fun hN => ?_, fun _ hs => ?_, fun _ c hs => ?_⟩
  · cases hN
  · cases hN
  · subst hs
    exact ⟨0, by rw [h 0, hf.missing]; rfl⟩
  · refine ⟨-c / p, fun x hx => ?_, ?_⟩
    · rw [h x, hf.nonzero_away hp' hs hx]; rfl
    · rw [h, hf.zero_at hp' hs]
      exact ⟨fun _ => ⟨0, rfl⟩, fun _ => hr _⟩

/-- The observation of a weight on a point only: a zero under the tests. -/
theorem Excluded.zero {w : ℝ → Option ℝ} {n : Option Bool} {s z : Option ℝ}
    (h : Excluded w (fun _ => some 0) n s)
    (hz : z = some (Numeric.denote (s := .real) (0 : ℚ))) :
    partialIntegral volume w = Value.mask n (Value.mask (Value.le s s) z) := by
  rw [h.integral, zero_observation (fun _ => some 0) (fun _ => rfl), hz]
  simp [Numeric.denote]

/-- A value under the guard of its own domain is the value, however the
domain is written: the guard holds wherever the value exists. -/
theorem guard_domain {α : Type} (x : Option α) (d e : Option Bool)
    (hd : Domain.Correct x d) (h : Value.Refines d e) : Binding.guardValue e x = x := by
  cases x with
  | none => unfold Binding.guardValue; split <;> rfl
  | some v =>
    have he : e = some true := h true (by rw [hd]; rfl)
    rw [he]; rfl

/-- A value under a guard that its domain implies is the value: where the
value exists its domain holds, and then the guard does. The evidence is one
condition that is true: the domain fails or the guard holds. -/
theorem guard_implied {α : Type} (x : Option α) (d g : Option Bool) {t : Option Bool}
    (hd : Domain.Correct x d) (ht : t = some true)
    (h : Value.or (Value.not d) g = t) : Binding.guardValue g x = x := by
  cases x with
  | none => unfold Binding.guardValue; split <;> rfl
  | some v =>
    have hdv : d = some true := by rw [hd]; rfl
    rw [hdv, ht] at h
    have hg : g = some true := h
    rw [hg]; rfl

/-- A guard under a mask is one around the mask, by the condition of the
mask as well: where the mask is off its value is not asked for, and neither
is the guard; where the mask is on the guard is the one that was under it. -/
theorem mask_guard {α : Type} [Zero α] (c p : Option Bool) (x : Option α) :
    Value.mask c (Binding.guardValue p x) =
      Binding.guardValue (Value.or (Value.not c) p) (Value.mask c x) := by
  cases c with
  | none => rfl
  | some b => cases b <;> rfl

/-- A partial value whose test for being other than zero holds cannot
vanish. -/
theorem Nonvanishing.of_holds {c : Option ℝ} (h : Value.nonzero c = some true) :
    Nonvanishing c := by
  rintro s rfl
  simpa [Value.nonzero] using h

/-- Nor can one a multiple of which passes that test. -/
theorem Nonvanishing.of_holds_scaled {k c : Option ℝ}
    (h : Value.nonzero (Value.mul k c) = some true) : Nonvanishing c := by
  rintro s rfl hs
  subst hs
  rcases k with _ | k
  · cases h
  · simp [Value.mul, Value.nonzero] at h

/-- A guard whose condition holds is what is under it. -/
theorem guard_holds {α : Type} {p : Option Bool} (h : p = some true) (x : Option α) :
    Binding.guardValue p x = x := by
  subst h
  rfl

/-- Where a conjunction holds, so does its first conjunct. -/
theorem and_holds_left {a b : Option Bool} (h : Value.and a b = some true) : a = some true := by
  rcases a with _ | _ | _
  · cases h
  · cases h
  · rfl

/-- Where a conjunction holds, so does its second conjunct. -/
theorem and_holds_right {a b : Option Bool} (h : Value.and a b = some true) : b = some true := by
  rcases a with _ | _ | _
  · cases h
  · cases h
  · exact h

/-- A value whose absolute value has the normal form that the value has is
not negative. So the scalar simplifier says that a weight is nowhere
negative: it writes the absolute value of the weight as it writes the
weight. -/
theorem nonneg_of_abs {x y : Option ℝ} (h : Value.Refines x y)
    (ha : Value.Refines (Value.abs x) y) : ∀ v, x = some v → 0 ≤ v := by
  intro v hv
  have h1 := h v hv
  have h2 := ha |v| (by rw [hv]; rfl)
  rw [h1] at h2
  have he : v = |v| := Option.some.inj h2
  rw [he]
  exact abs_nonneg v

/-- An observation of a weight that is nowhere negative, in a form that adds
whether the weight is integrable or not. A weight that is defined and not
integrable is no `Piece`: beside another such weight the sum may be
integrable. Not so where neither is negative: the sum is then at least each
of them. -/
def Positive (f : ℝ → Option ℝ) (out : Option ℝ) : Prop :=
  (∀ x v, f x = some v → 0 ≤ v) ∧ BorelReal f ∧ partialIntegral volume f = out

/-- The sum of two such observations is one, for every definedness pattern
and whether the weights are integrable or not. -/
theorem Positive.add {f g : ℝ → Option ℝ} {s t : Option ℝ} (hf : Positive f s)
    (hg : Positive g t) : Positive (fun x => Value.add (f x) (g x)) (Value.add s t) := by
  obtain ⟨hf0, hfm, hfs⟩ := hf
  obtain ⟨hg0, hgm, hgt⟩ := hg
  refine ⟨?_, hfm.add hgm, ?_⟩
  · intro x v hv
    have hs : Value.add (f x) (g x) = some v := hv
    cases ha : f x with
    | none => rw [ha] at hs; cases hs
    | some a =>
      cases hb : g x with
      | none => rw [ha, hb] at hs; cases hs
      | some b =>
        rw [ha, hb] at hs
        have he : a + b = v := Option.some.inj hs
        rw [← he]
        exact add_nonneg (hf0 x a ha) (hg0 x b hb)
  · rw [← hfs, ← hgt]
    by_cases hfd : ∀ x, Value.Defined (f x)
    · by_cases hgd : ∀ x, Value.Defined (g x)
      · have he : (fun x => (Value.add (f x) (g x)).getD 0) =
            fun x => (f x).getD 0 + (g x).getD 0 := by
          funext x
          obtain ⟨a, ha⟩ := hfd x
          obtain ⟨b, hb⟩ := hgd x
          rw [ha, hb]
          rfl
        have hsd : ∀ x, Value.Defined (Value.add (f x) (g x)) := fun x => by
          obtain ⟨a, ha⟩ := hfd x
          obtain ⟨b, hb⟩ := hgd x
          exact ⟨a + b, by rw [ha, hb]; rfl⟩
        have hf' : ∀ x, 0 ≤ (f x).getD 0 := fun x => by
          obtain ⟨a, ha⟩ := hfd x
          rw [ha]
          exact hf0 x a ha
        have hg' : ∀ x, 0 ≤ (g x).getD 0 := fun x => by
          obtain ⟨b, hb⟩ := hgd x
          rw [hb]
          exact hg0 x b hb
        by_cases hfi : Integrable (fun x => (f x).getD 0) volume
        · by_cases hgi : Integrable (fun x => (g x).getD 0) volume
          · have hsi : Integrable (fun x => (Value.add (f x) (g x)).getD 0) volume := by
              rw [he]
              exact hfi.add hgi
            rw [partialIntegral_valid volume f hfd hfi, partialIntegral_valid volume g hgd hgi,
              partialIntegral_valid volume (fun x => Value.add (f x) (g x)) hsd hsi, he,
              integral_add hfi hgi]
            rfl
          · have hn : ¬ Integrable (fun x => (Value.add (f x) (g x)).getD 0) volume := by
              rw [he]
              intro hs
              refine hgi (hs.mono' hgm.val.aestronglyMeasurable
                (Filter.Eventually.of_forall fun x => ?_))
              rw [Real.norm_of_nonneg (hg' x)]
              linarith [hf' x]
            rw [partialIntegral_invalid volume (fun x => Value.add (f x) (g x)) hn,
              partialIntegral_invalid volume g hgi]
            cases partialIntegral volume f <;> rfl
        · have hn : ¬ Integrable (fun x => (Value.add (f x) (g x)).getD 0) volume := by
            rw [he]
            intro hs
            refine hfi (hs.mono' hfm.val.aestronglyMeasurable
              (Filter.Eventually.of_forall fun x => ?_))
            rw [Real.norm_of_nonneg (hf' x)]
            linarith [hg' x]
          rw [partialIntegral_invalid volume (fun x => Value.add (f x) (g x)) hn,
            partialIntegral_invalid volume f hfi]
          rfl
      · obtain ⟨x, hx⟩ := not_forall.mp hgd
        have hgx : g x = none := by
          cases h : g x with
          | none => rfl
          | some b => exact absurd ⟨b, h⟩ hx
        have hsx : Value.add (f x) (g x) = none := by
          rw [hgx]
          cases f x <;> rfl
        rw [partialIntegral_missing (f := fun x => Value.add (f x) (g x)) (x := x) hsx,
          partialIntegral_missing hgx]
        cases partialIntegral volume f <;> rfl
    · obtain ⟨x, hx⟩ := not_forall.mp hfd
      have hfx : f x = none := by
        cases h : f x with
        | none => rfl
        | some a => exact absurd ⟨a, h⟩ hx
      have hsx : Value.add (f x) (g x) = none := by
        rw [hfx]
        rfl
      rw [partialIntegral_missing (f := fun x => Value.add (f x) (g x)) (x := x) hsx,
        partialIntegral_missing hfx]
      rfl

/-- Another weight at every point is such an observation as that one is. -/
theorem Positive.of_same {f v : ℝ → Option ℝ} {out : Option ℝ} (h : Positive v out)
    (hf : ∀ x, f x = v x) : Positive f out := by
  have he : f = v := funext hf
  rw [he]
  exact h

/-- Under a guard an equation is asked only where the guard holds: where it
does not, both sides are undefined whatever is under the guard. -/
theorem guard_given {α : Type} (g : Option Bool) {x y : Option α}
    (h : g = some true → x = y) : Binding.guardValue g x = Binding.guardValue g y := by
  rcases g with _ | _ | _
  · rfl
  · rfl
  · rw [h rfl]

end QSym.Distribution.StepSource

namespace QSym.Distribution.DensityProgram
open MeasureTheory

/-- The first condition is the second where `c` holds, and where the first
holds so does `c`: `A∧c∨B∧c` and `A∨B`. The conditions are evaluated from
the left, and a conjunct behind one that is missing is not asked for; that
is why this is said of what holds only. -/
def Split (c p q : Option Bool) : Prop :=
  (c = some true → p = q) ∧ (p = some true → c = some true)

theorem Split.andRight (c a : Option Bool) : Split c (Value.and a c) a := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · subst h
    rcases a with _ | _ | _ <;> rfl
  · rcases a with _ | _ | _
    · cases h
    · cases h
    · exact h

theorem Split.andLeft (c a : Option Bool) : Split c (Value.and c a) a := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · subst h
    rfl
  · rcases c with _ | _ | _
    · cases h
    · cases h
    · rfl

theorem Split.inLeft {c p q : Option Bool} (r : Option Bool) (h : Split c p q) :
    Split c (Value.and p r) (Value.and q r) := by
  refine ⟨fun hc => ?_, fun hp => h.2 ?_⟩
  · rw [h.1 hc]
  · rcases p with _ | _ | _
    · cases hp
    · cases hp
    · rfl

theorem Split.inRight {c p q : Option Bool} (r : Option Bool) (h : Split c p q) :
    Split c (Value.and r p) (Value.and r q) := by
  refine ⟨fun hc => ?_, fun hp => h.2 ?_⟩
  · rw [h.1 hc]
  · rcases r with _ | _ | _
    · cases hp
    · cases hp
    · exact hp

theorem Split.or {c p q p' q' : Option Bool} (h : Split c p q) (h' : Split c p' q') :
    Split c (Value.or p p') (Value.or q q') := by
  refine ⟨fun hc => ?_, fun hp => ?_⟩
  · rw [h.1 hc, h'.1 hc]
  · rcases p with _ | _ | _
    · cases hp
    · exact h'.2 hp
    · exact h.2 rfl

/-- A guard is the guard by a part of its condition around the guard by the
rest: where the part does not hold, neither does the condition. With
`mass_strict_guard` the part leaves an observation where it does not mention
the axis. -/
theorem Hoists.split {g : Option Bool} {p q : ℝ → Option Bool} (f : ℝ → Option ℝ)
    (h : ∀ x, Split g (p x) (q x)) :
    Hoists g (fun x => Binding.guardValue (p x) (f x)) (fun x => Binding.guardValue (q x) (f x)) := by
  intro x
  show Binding.guardValue (p x) (f x) = Binding.guardValue g (Binding.guardValue (q x) (f x))
  by_cases hg : g = some true
  · rw [(h x).1 hg, hg]
    rfl
  · have hp : p x ≠ some true := fun hp => hg ((h x).2 hp)
    have left : Binding.guardValue (p x) (f x) = none := by
      unfold Binding.guardValue
      rw [if_neg]
      simpa using hp
    have right : Binding.guardValue g (Binding.guardValue (q x) (f x)) = none := by
      unfold Binding.guardValue
      rw [if_neg]
      simpa using hg
    rw [left, right]

/-- The mass of a single weight of the line is its observation. -/
theorem mass_weight (w : ℝ → Option ℝ) :
    massValue (DensityProgram.weight w .lebesgue).presentation = partialIntegral volume w := by
  rw [mass_bridge, DensityProgram.mass, Model.densityMassValue_eq]
  have hw : (DensityProgram.weight w .lebesgue).density = w := by
    funext x; simp only [density, Value.mul_one_left]
  rw [hw]
  rfl

/-- An observation of any kind, of a weight that is nowhere negative and
measurable, is one that adds as such. -/
theorem positive_observed {f : ℝ → Option ℝ} {out : Option ℝ}
    (h : massValue (DensityProgram.weight f .lebesgue).presentation = out)
    (h0 : ∀ x v, f x = some v → 0 ≤ v) (hm : BorelReal f) : StepSource.Positive f out :=
  ⟨h0, hm, by rw [← h, mass_weight]⟩

/-- The mass of a weight that is such an observation, as of a sum of them. -/
theorem presentation_mass_positive {w f : ℝ → Option ℝ} {out : Option ℝ}
    (h : StepSource.Positive f out) (hw : ∀ x, w x = f x) :
    massValue (DensityProgram.weight w .lebesgue).presentation = out := by
  have he : w = f := funext hw
  rw [he, mass_weight]
  exact h.2.2

theorem mass_same_side (lower s₁ s₂ : Bool) (t₁ t₂ : Option ℝ) {w w₁ w₂ : ℝ → Option ℝ}
    (r : ℝ → Option ℝ)
    (h : ∀ x, w x = Value.mask (StepSource.axisBound lower s₁ t₁ x)
      (Value.mask (StepSource.axisBound lower s₂ t₂ x) (r x)))
    (h₁ : ∀ x, w₁ x = Value.mask (StepSource.axisBound lower s₁ t₁ x) (r x))
    (h₂ : ∀ x, w₂ x = Value.mask (StepSource.axisBound lower s₂ t₂ x) (r x)) :
    massValue (DensityProgram.weight w .lebesgue).presentation =
      Value.add
        (Value.mask (StepSource.boundImplies lower s₁ s₂ t₁ t₂)
          (massValue (DensityProgram.weight w₁ .lebesgue).presentation))
        (Value.mask (StepSource.boundImplied lower s₁ s₂ t₁ t₂)
          (massValue (DensityProgram.weight w₂ .lebesgue).presentation)) := by
  rw [mass_weight, mass_weight, mass_weight]
  exact (StepSource.same_side_cases lower s₁ s₂ t₁ t₂ r h h₁ h₂).integral

theorem mass_third_second (lower s₁ s₂ s₃ : Bool) (t₁ t₂ t₃ : Option ℝ)
    {w w₁ w₂ : ℝ → Option ℝ} (r : ℝ → Option ℝ)
    (h : ∀ x, w x = Value.mask (StepSource.axisBound lower s₁ t₁ x)
      (Value.mask (StepSource.axisBound (!lower) s₂ t₂ x)
        (Value.mask (StepSource.axisBound (!lower) s₃ t₃ x) (r x))))
    (h₁ : ∀ x, w₁ x = Value.mask (StepSource.axisBound lower s₁ t₁ x)
      (Value.mask (StepSource.axisBound (!lower) s₂ t₂ x) (r x)))
    (h₂ : ∀ x, w₂ x = Value.mask (StepSource.axisBound lower s₁ t₁ x)
      (Value.mask (StepSource.axisBound (!lower) s₃ t₃ x) (r x))) :
    massValue (DensityProgram.weight w .lebesgue).presentation =
      Value.mask (StepSource.boundsMeet lower s₁ s₂ t₁ t₂)
        (Value.add
          (Value.mask (StepSource.boundImplies (!lower) s₂ s₃ t₂ t₃)
            (massValue (DensityProgram.weight w₁ .lebesgue).presentation))
          (Value.mask (StepSource.boundImplied (!lower) s₂ s₃ t₂ t₃)
            (massValue (DensityProgram.weight w₂ .lebesgue).presentation))) := by
  rw [mass_weight, mass_weight, mass_weight]
  exact (StepSource.third_second_cases lower s₁ s₂ s₃ t₁ t₂ t₃ r h h₁ h₂).integral

theorem mass_third_first (lower s₁ s₂ s₃ : Bool) (t₁ t₂ t₃ : Option ℝ)
    {w w₁ w₂ : ℝ → Option ℝ} (r : ℝ → Option ℝ)
    (h : ∀ x, w x = Value.mask (StepSource.axisBound lower s₁ t₁ x)
      (Value.mask (StepSource.axisBound (!lower) s₂ t₂ x)
        (Value.mask (StepSource.axisBound lower s₃ t₃ x) (r x))))
    (h₁ : ∀ x, w₁ x = Value.mask (StepSource.axisBound lower s₁ t₁ x)
      (Value.mask (StepSource.axisBound (!lower) s₂ t₂ x) (r x)))
    (h₂ : ∀ x, w₂ x = Value.mask (StepSource.axisBound lower s₃ t₃ x)
      (Value.mask (StepSource.axisBound (!lower) s₂ t₂ x) (r x))) :
    massValue (DensityProgram.weight w .lebesgue).presentation =
      Value.mask (StepSource.boundsMeet lower s₁ s₂ t₁ t₂)
        (Value.add
          (Value.mask (StepSource.boundImplies lower s₁ s₃ t₁ t₃)
            (massValue (DensityProgram.weight w₁ .lebesgue).presentation))
          (Value.mask (StepSource.boundImplied lower s₁ s₃ t₁ t₃)
            (massValue (DensityProgram.weight w₂ .lebesgue).presentation))) := by
  rw [mass_weight, mass_weight, mass_weight]
  exact (StepSource.third_first_cases lower s₁ s₂ s₃ t₁ t₂ t₃ r h h₁ h₂).integral

/-- A condition that does not mention the axis leaves the observation from
behind a lower and an upper bound, under the test that a point is between
them, and from behind a single bound, under the test that its term exists. -/
theorem mass_between_guard (lower s₁ s₂ : Bool) (t₁ t₂ : Option ℝ) (g : Option Bool)
    {w v : ℝ → Option ℝ} (r : ℝ → Option ℝ)
    (h : ∀ x, w x = Value.mask (StepSource.axisBound lower s₁ t₁ x)
      (Value.mask (StepSource.axisBound (!lower) s₂ t₂ x) (Value.mask g (r x))))
    (hv : ∀ x, v x = Value.mask (StepSource.axisBound lower s₁ t₁ x)
      (Value.mask (StepSource.axisBound (!lower) s₂ t₂ x) (r x))) :
    massValue (DensityProgram.weight w .lebesgue).presentation =
      Value.mask (StepSource.boundsMeet lower s₁ s₂ t₁ t₂)
        (Value.mask g (massValue (DensityProgram.weight v .lebesgue).presentation)) := by
  rw [mass_weight, mass_weight]
  exact (StepSource.between_guarded lower s₁ s₂ t₁ t₂ g r h hv).integral

theorem mass_beyond_guard (lower s : Bool) (t : Option ℝ) (g : Option Bool)
    {w v : ℝ → Option ℝ} (r : ℝ → Option ℝ)
    (h : ∀ x, w x = Value.mask (StepSource.axisBound lower s t x) (Value.mask g (r x)))
    (hv : ∀ x, v x = Value.mask (StepSource.axisBound lower s t x) (r x)) :
    massValue (DensityProgram.weight w .lebesgue).presentation =
      Value.mask (Value.le t t)
        (Value.mask g (massValue (DensityProgram.weight v .lebesgue).presentation)) := by
  rw [mass_weight, mass_weight]
  exact (StepSource.beyond_guarded lower s t g r h hv).integral

/-- The guard of the domain of a term of a bound leaves the observation from
behind the bounds in front of that bound: the negations of those bounds, or
a domain that does not mention the axis. Behind a lower and an upper bound
under the test that a point is between them, and behind a single bound under
the test that its term exists. -/
theorem mass_between_domain (lower s₁ s₂ : Bool) (t₁ t₂ : Option ℝ) (d : Option Bool)
    {w v : ℝ → Option ℝ} (r : ℝ → Option ℝ)
    (h : ∀ x, w x = Binding.guardValue (Value.or (StepSource.axisBound (!lower) (!s₁) t₁ x)
      (Value.or (StepSource.axisBound (!(!lower)) (!s₂) t₂ x) d)) (v x))
    (hv : ∀ x, v x = Value.mask (StepSource.axisBound lower s₁ t₁ x)
      (Value.mask (StepSource.axisBound (!lower) s₂ t₂ x) (r x))) :
    massValue (DensityProgram.weight w .lebesgue).presentation =
      Value.mask (StepSource.boundsMeet lower s₁ s₂ t₁ t₂)
        (Binding.guardValue d (massValue (DensityProgram.weight v .lebesgue).presentation)) := by
  rw [mass_weight, mass_weight]
  exact (StepSource.between_defended lower s₁ s₂ t₁ t₂ d r h hv).integral

theorem mass_beyond_domain (lower s : Bool) (t : Option ℝ) (d : Option Bool)
    {w v : ℝ → Option ℝ} (r : ℝ → Option ℝ)
    (h : ∀ x, w x =
      Binding.guardValue (Value.or (StepSource.axisBound (!lower) (!s) t x) d) (v x))
    (hv : ∀ x, v x = Value.mask (StepSource.axisBound lower s t x) (r x)) :
    massValue (DensityProgram.weight w .lebesgue).presentation =
      Value.mask (Value.le t t)
        (Binding.guardValue d (massValue (DensityProgram.weight v .lebesgue).presentation)) := by
  rw [mass_weight, mass_weight]
  exact (StepSource.beyond_defended lower s t d r h hv).integral

/-- A guard of a weight that can fail at the origin only: `x ≠ 0` or a
condition that does not mention the axis. Where the condition holds the guard
holds at every point; where it fails or is missing, so does the guard at the
origin, and the observation is missing. -/
theorem mass_guard_origin (g : Option Bool) {w m : ℝ → Option ℝ}
    (h : ∀ x, w x = Binding.guardValue (Value.or (Value.nonzero (some x)) g) (m x)) :
    massValue (DensityProgram.weight w .lebesgue).presentation =
      Binding.guardValue g (massValue (DensityProgram.weight m .lebesgue).presentation) := by
  rw [mass_weight, mass_weight]
  rcases g with _ | _ | _
  · rw [StepSource.partialIntegral_missing (x := 0)
      (by rw [h 0]; simp [Value.nonzero, Value.or, Binding.guardValue])]
    rfl
  · rw [StepSource.partialIntegral_missing (x := 0)
      (by rw [h 0]; simp [Value.nonzero, Value.or, Binding.guardValue])]
    rfl
  · have hw : w = m := funext fun x => by
      rw [h x]
      by_cases hx : x = 0 <;> simp [hx, Value.nonzero, Value.or, Binding.guardValue]
    rw [hw]
    rfl

/-- A point of the axis that a weight excludes: `x ≠ a`, which is the term
`x - a`, of degree one in the axis, being not zero. Where the exclusion holds,
the weight is the weight with the exclusion taken to hold. That is at every
point but one, so the two have the same observation where both exist at
every point and so does what the term has beside the axis. Without that, a
missing value could be asked for at the excluded point only, or the point
itself could be missing. -/
theorem mass_null_point {w v f : ℝ → Option ℝ} {p : ℚ} {s : Option ℝ}
    (hf : StepSource.Linear f p s) (hp : decide (p ≠ 0) = true) (hs : Value.Defined s)
    (tw : ∀ x, Value.Defined (w x)) (tv : ∀ x, Value.Defined (v x))
    (h : ∀ x, Value.nonzero (f x) = some true → w x = v x) :
    massValue (DensityProgram.weight w .lebesgue).presentation =
      massValue (DensityProgram.weight v .lebesgue).presentation := by
  rw [mass_weight, mass_weight]
  obtain ⟨c, hc⟩ := hs
  exact partialIntegral_congr_away w v [-c / p] tw tv
    (fun x hx => h x (hf.nonzero_away (of_decide_eq_true hp) hc (hx _ (by simp))))

/-- The same for weights that may be missing. Where the exclusion holds they
are the same weight, and at every point one exists where the other does. So
where they exist at every point they differ at one point, and where one of
them is missing somewhere so is the other. -/
theorem mass_null_point_partial {w v f : ℝ → Option ℝ} {p : ℚ} {s : Option ℝ}
    (hf : StepSource.Linear f p s) (hp : decide (p ≠ 0) = true) (hs : Value.Defined s)
    (h : ∀ x, Value.nonzero (f x) = some true → w x = v x)
    (hd : ∀ x, (w x).isSome = (v x).isSome) :
    massValue (DensityProgram.weight w .lebesgue).presentation =
      massValue (DensityProgram.weight v .lebesgue).presentation := by
  rw [mass_weight, mass_weight]
  obtain ⟨c, hc⟩ := hs
  by_cases hw : ∀ x, Value.Defined (w x)
  · have hv : ∀ x, Value.Defined (v x) := by
      intro x
      obtain ⟨a, ha⟩ := hw x
      have hx := hd x
      rw [ha] at hx
      cases hvx : v x with
      | none => rw [hvx] at hx; simp at hx
      | some b => exact ⟨b, rfl⟩
    exact partialIntegral_congr_away w v [-c / p] hw hv
      (fun x hx => h x (hf.nonzero_away (of_decide_eq_true hp) hc (hx _ (by simp))))
  · have hwx : ∃ x, w x = none := by
      by_contra hn
      apply hw
      intro x
      cases hwx : w x with
      | none => exact absurd ⟨x, hwx⟩ hn
      | some a => exact ⟨a, rfl⟩
    obtain ⟨x, hx⟩ := hwx
    have hvx : v x = none := by
      have hk := hd x
      rw [hx] at hk
      cases hv : v x with
      | none => rfl
      | some b => rw [hv] at hk; simp at hk
    rw [StepSource.partialIntegral_missing hx, StepSource.partialIntegral_missing hvx]

/-- A point of the axis that a weight excludes, where the point may be
missing: the term of the exclusion is of degree one in the axis, and the
point exists where what the term has beside the axis does, which `s ≤ s`
says. The exclusion leaves the observation as that test, under the test that
the bounds in front of it leave a point: where they leave none the weight is
a zero whatever the point is, and where they leave one the exclusion is
asked for there. What is behind the exclusion exists at every point. Behind
a lower and an upper bound, behind a single bound, and at the front. -/
theorem mass_between_excluded (lower s₁ s₂ : Bool) (t₁ t₂ : Option ℝ) {f : ℝ → Option ℝ}
    {p : ℚ} {s : Option ℝ} (hf : StepSource.Linear f p s) (hp : decide (p ≠ 0) = true)
    {w v : ℝ → Option ℝ} (r : ℝ → Option ℝ)
    (h : ∀ x, w x = Value.mask (StepSource.axisBound lower s₁ t₁ x)
      (Value.mask (StepSource.axisBound (!lower) s₂ t₂ x)
        (Value.mask (Value.nonzero (f x)) (r x))))
    (hv : ∀ x, v x = Value.mask (StepSource.axisBound lower s₁ t₁ x)
      (Value.mask (StepSource.axisBound (!lower) s₂ t₂ x) (r x)))
    (hr : ∀ x, Value.Defined (r x)) :
    massValue (DensityProgram.weight w .lebesgue).presentation =
      Value.mask (StepSource.boundsMeet lower s₁ s₂ t₁ t₂)
        (Value.mask (Value.le s s) (massValue (DensityProgram.weight v .lebesgue).presentation)) := by
  rw [mass_weight, mass_weight]
  exact (StepSource.between_excluded lower s₁ s₂ t₁ t₂ hf hp r h hv hr).integral

theorem mass_beyond_excluded (lower σ : Bool) (t : Option ℝ) {f : ℝ → Option ℝ}
    {p : ℚ} {s : Option ℝ} (hf : StepSource.Linear f p s) (hp : decide (p ≠ 0) = true)
    {w v : ℝ → Option ℝ} (r : ℝ → Option ℝ)
    (h : ∀ x, w x = Value.mask (StepSource.axisBound lower σ t x)
      (Value.mask (Value.nonzero (f x)) (r x)))
    (hv : ∀ x, v x = Value.mask (StepSource.axisBound lower σ t x) (r x))
    (hr : ∀ x, Value.Defined (r x)) :
    massValue (DensityProgram.weight w .lebesgue).presentation =
      Value.mask (Value.le t t)
        (Value.mask (Value.le s s) (massValue (DensityProgram.weight v .lebesgue).presentation)) := by
  rw [mass_weight, mass_weight]
  exact (StepSource.beyond_excluded lower σ t hf hp r h hv hr).integral

theorem mass_front_excluded {f : ℝ → Option ℝ} {p : ℚ} {s : Option ℝ}
    (hf : StepSource.Linear f p s) (hp : decide (p ≠ 0) = true) {w v : ℝ → Option ℝ}
    (r : ℝ → Option ℝ) (h : ∀ x, w x = Value.mask (Value.nonzero (f x)) (r x))
    (hv : ∀ x, v x = r x) (hr : ∀ x, Value.Defined (r x)) :
    massValue (DensityProgram.weight w .lebesgue).presentation =
      Value.mask (Value.le s s) (massValue (DensityProgram.weight v .lebesgue).presentation) := by
  rw [mass_weight, mass_weight]
  exact (StepSource.front_excluded hf hp r h hv hr).integral

/-- A weight on a point of the axis only, where the point may be missing:
`x = a`, the negation of an exclusion. Its observation is a zero under the
same tests: that the bounds in front of it leave a point, and that the point
exists. What is behind it exists at every point. -/
theorem mass_between_only (lower s₁ s₂ : Bool) (t₁ t₂ : Option ℝ) {f : ℝ → Option ℝ}
    {p : ℚ} {s : Option ℝ} (hf : StepSource.Linear f p s) (hp : decide (p ≠ 0) = true)
    {z : Option ℝ} (hz : z = some (Numeric.denote (s := .real) (0 : ℚ)))
    {w : ℝ → Option ℝ} (r : ℝ → Option ℝ)
    (h : ∀ x, w x = Value.mask (StepSource.axisBound lower s₁ t₁ x)
      (Value.mask (StepSource.axisBound (!lower) s₂ t₂ x)
        (Value.mask (Value.not (Value.nonzero (f x))) (r x))))
    (hr : ∀ x, Value.Defined (r x)) :
    massValue (DensityProgram.weight w .lebesgue).presentation =
      Value.mask (StepSource.boundsMeet lower s₁ s₂ t₁ t₂) (Value.mask (Value.le s s) z) := by
  rw [mass_weight]
  exact (StepSource.between_only lower s₁ s₂ t₁ t₂ hf hp r h hr).zero hz

theorem mass_beyond_only (lower σ : Bool) (t : Option ℝ) {f : ℝ → Option ℝ}
    {p : ℚ} {s : Option ℝ} (hf : StepSource.Linear f p s) (hp : decide (p ≠ 0) = true)
    {z : Option ℝ} (hz : z = some (Numeric.denote (s := .real) (0 : ℚ)))
    {w : ℝ → Option ℝ} (r : ℝ → Option ℝ)
    (h : ∀ x, w x = Value.mask (StepSource.axisBound lower σ t x)
      (Value.mask (Value.not (Value.nonzero (f x))) (r x)))
    (hr : ∀ x, Value.Defined (r x)) :
    massValue (DensityProgram.weight w .lebesgue).presentation =
      Value.mask (Value.le t t) (Value.mask (Value.le s s) z) := by
  rw [mass_weight]
  exact (StepSource.beyond_only lower σ t hf hp r h hr).zero hz

theorem mass_front_only {f : ℝ → Option ℝ} {p : ℚ} {s : Option ℝ}
    (hf : StepSource.Linear f p s) (hp : decide (p ≠ 0) = true)
    {z : Option ℝ} (hz : z = some (Numeric.denote (s := .real) (0 : ℚ)))
    {w : ℝ → Option ℝ} (r : ℝ → Option ℝ)
    (h : ∀ x, w x = Value.mask (Value.not (Value.nonzero (f x))) (r x))
    (hr : ∀ x, Value.Defined (r x)) :
    massValue (DensityProgram.weight w .lebesgue).presentation =
      Value.mask (Value.le s s) z := by
  rw [mass_weight]
  exact (StepSource.front_only hf hp r h hr).zero hz

end QSym.Distribution.DensityProgram

namespace QSym.Distribution
namespace StepSource

/-- A total density factor preserves an exceptional point and the definedness
of the two weights there, including where the factor vanishes. -/
theorem Excluded.mul_total {w v n s} (h : Excluded w v n s) (j : ℝ → ℝ) :
    Excluded (fun x => Value.mul (some (j x)) (w x))
      (fun x => Value.mul (some (j x)) (v x)) n s := by
  have dom (c : ℝ) (z : Option ℝ) : Value.Defined (Value.mul (some c) z) ↔ Value.Defined z := by
    cases z <;> simp [Value.Defined, Value.mul]
  refine ⟨fun hn => ?_, fun hn x => ?_, fun hn hs => ?_, fun hn c hs => ?_⟩
  · obtain ⟨x, hx⟩ := h.missing hn
    exact ⟨x, by rw [hx]; rfl⟩
  · rw [h.empty hn x]; simp [Value.mul]
  · obtain ⟨x, hx⟩ := h.undecided hn hs
    exact ⟨x, by rw [hx]; rfl⟩
  · obtain ⟨a, away, point⟩ := h.holds hn c hs
    exact ⟨a, fun x hx => congrArg (Value.mul (some (j x))) (away x hx),
      (dom _ _).trans (point.trans (dom _ _).symm)⟩

end StepSource
namespace GraphFibre.Coordinates.Grid
open MeasureTheory StepSource

/-- Remove an isolated point from a mass observation of a smooth coordinate.
The source test for reaching the exclusion and the existence of its location
are retained in their original order. -/
theorem SmoothSource.excluded_mass {f w v : Scalar} (hf : SmoothSource f) {n s}
    (hw : Excluded w v n s) {z : Option ℝ}
    (hz : massValue (weightValue (some v) (value (Tensor.consValue (some f) Tensor.nilValue))) = z) :
    massValue (weightValue (some w) (value (Tensor.consValue (some f) Tensor.nilValue))) =
      Value.mask n (Value.mask (Value.le s s) z) := by
  obtain ⟨k, hk, src⟩ := hf
  rw [← hz, singleton_length hk src (w := fun x => some |deriv k x|) (fun _ => rfl)]
  simp only [weight_weight_lebesgue, weighted_lebesgue_mass_bridge, Model.densityMassValue_eq]
  exact (hw.mul_total (fun x => |deriv k x|)).integral

end GraphFibre.Coordinates.Grid
end QSym.Distribution
