import QSym.RecursionShift
import QSym.RecursionGuard

namespace QSym.Recursion
open OmegaCompletePartialOrder
attribute [local instance] Classical.propDecidable

variable {α β γ δ ε : Type}

/-- At an input satisfying `Q`, the program consults the recursive function
only at inputs satisfying `S`. Branches on tests that do not consult it
refine `Q` by their outcome. -/
def Program.LocalOn (Q S : α → Prop) (p : Program α β γ) : Prop :=
  ∀ g k x, Q x → (∀ y, S y → g y = k y) → p.eval g x = p.eval k x

theorem Program.LocalOn.constant {Q S : α → Prop} {v : α → Option γ} :
    (Program.constant (β := β) v).LocalOn Q S :=
  fun _ _ _ _ _ => rfl

theorem Program.LocalOn.call {Q S : α → Prop} {a : Program α β α} (ha : a.LocalOn Q S)
    (hin : ∀ g x y, Q x → a.eval g x = some y → S y) : (Program.call a).LocalOn Q S := by
  intro g k x hx hk
  change (a.eval g x).bind g = (a.eval k x).bind k
  rw [← ha g k x hx hk]
  cases h : a.eval g x with
  | none => rfl
  | some y => exact hk y (hin g x y hx h)

theorem Program.LocalOn.unary {Q S : α → Prop} {op : Option γ → Option δ} {strict}
    {a : Program α β γ} (ha : a.LocalOn Q S) : (Program.unary op strict a).LocalOn Q S :=
  fun g k x hx hk => congrArg op (ha g k x hx hk)

theorem Program.LocalOn.binary {Q S : α → Prop} {op : Option γ → Option δ → Option ε} {left right}
    {a : Program α β γ} {b : Program α β δ} (ha : a.LocalOn Q S) (hb : b.LocalOn Q S) :
    (Program.binary op left right a b).LocalOn Q S :=
  fun g k x hx hk => congrArg₂ op (ha g k x hx hk) (hb g k x hx hk)

/-- A branch on a test that does not consult the recursive function. -/
theorem Program.LocalOn.branch {Q S : α → Prop} {t : α → Option Bool} {a b : Program α β γ}
    (ha : a.LocalOn (fun x => Q x ∧ t x = some true) S)
    (hb : b.LocalOn (fun x => Q x ∧ t x = some false) S) :
    (Program.branch (.constant t) a b).LocalOn Q S := by
  intro g k x hx hk
  change (t x).bind (fun c => if c then a.eval g x else b.eval g x) =
    (t x).bind (fun c => if c then a.eval k x else b.eval k x)
  cases ht : t x with
  | none => rfl
  | some c =>
    cases c
    · exact hb g k x ⟨hx, ht⟩ hk
    · exact ha g k x ⟨hx, ht⟩ hk

/-- A branch on a test that the locality does not depend on. -/
theorem Program.LocalOn.branchAny {Q S : α → Prop} {p : Program α β Bool} {a b : Program α β γ}
    (hp : p.LocalOn Q S) (ha : a.LocalOn Q S) (hb : b.LocalOn Q S) :
    (Program.branch p a b).LocalOn Q S := by
  intro g k x hx hk
  simp only [Program.eval, hp g k x hx hk, ha g k x hx hk, hb g k x hx hk]

/-- A countdown from the step side of a bound `n < c' + k` stays at `c'` or above. -/
theorem peel_lt_call (c' k j : ℕ) (hj : j ≤ k) (x y : ℕ)
    (hx : c' ≤ x ∧ Value.not (Functions.ltN.apply (some x) (some (c' + k))) = some true)
    (hy : Functions.subN.apply (some x) (some j) = some y) : c' ≤ y := by
  obtain ⟨_, h⟩ := hx
  simp [Value.not, Function2.apply, Functions.ltN, Functions.subN] at h hy
  omega

theorem peel_le_call (c' k j : ℕ) (hj : j ≤ k) (x y : ℕ)
    (hx : c' ≤ x ∧ Value.not (Functions.leN.apply (some x) (some (c' + k - 1))) = some true)
    (hy : Functions.subN.apply (some x) (some j) = some y) : c' ≤ y := by
  obtain ⟨_, h⟩ := hx
  simp [Value.not, Function2.apply, Functions.leN, Functions.subN] at h hy
  omega

/-- Below `c'`, the step side of a bound `n < c' + k` is never reached. -/
theorem peel_lt_absurd (c' k : ℕ) (x y : ℕ)
    (hx : x < c' ∧ Value.not (Functions.ltN.apply (some x) (some (c' + k))) = some true) : y < 0 := by
  obtain ⟨h1, h⟩ := hx
  simp [Value.not, Function2.apply, Functions.ltN] at h
  omega

theorem peel_le_absurd (c' k : ℕ) (hk : 1 ≤ k) (x y : ℕ)
    (hx : x < c' ∧ Value.not (Functions.leN.apply (some x) (some (c' + k - 1))) = some true) : y < 0 := by
  obtain ⟨h1, h⟩ := hx
  simp [Value.not, Function2.apply, Functions.leN] at h
  omega

/-- The base test `n < c'+1` at `n = m + c'` is the test `m = 0`. -/
theorem peel_lt_zero (m c' c : ℕ) (hc : c = c' + 1) :
    Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply (some m))) =
      Functions.ltN.apply (some (m + c')) (some c) := by
  subst hc
  by_cases h : m = 0 <;> simp [h, Value.not, Function1.apply, Function2.apply, Functions.nonzeroZ,
    Functions.castNZ, Functions.ltN] <;> omega

theorem peel_le_zero (m c' d : ℕ) (hd : d = c') :
    Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply (some m))) =
      Functions.leN.apply (some (m + c')) (some d) := by
  subst hd
  by_cases h : m = 0 <;> simp [h, Value.not, Function1.apply, Function2.apply, Functions.nonzeroZ,
    Functions.castNZ, Functions.leN]

/-- The base test `n < c' + k` at `n = m + c'` is the test `m < k`. -/
theorem peel_lt (m c' c k : ℕ) (hc : c = c' + k) :
    Functions.ltN.apply (some m) (some k) = Functions.ltN.apply (some (m + c')) (some c) := by
  subst hc
  simp only [Function2.apply, Functions.ltN, Option.some_bind, if_true, Option.some.injEq]
  apply decide_eq_decide.mpr
  omega

theorem peel_le (m c' d e : ℕ) (hd : d = c' + e) :
    Functions.leN.apply (some m) (some e) = Functions.leN.apply (some (m + c')) (some d) := by
  subst hd
  simp only [Function2.apply, Functions.leN, Option.some_bind, if_true, Option.some.injEq]
  apply decide_eq_decide.mpr
  omega

private theorem functional_apply (p : Program α β β) (h : α → Part β) (x : α) :
    p.functional h x = Part.ofOption (p.eval (fun y => (h y).toOption) x) := by
  change p.continuous x h = _
  rw [← p.toOption_continuous x h, Part.of_toOption]

/-- The least fixed point evaluates the program at itself. -/
theorem value_unfold (p : Program α β β) (x : α) :
    FixedPoint.value p.functional x = p.eval (FixedPoint.value p.functional) x := by
  classical
  have h := congrFun (FixedPoint.unfold p.functional) x
  change (FixedPoint.least p.functional x).toOption = _
  rw [← h, functional_apply]
  exact @toOption_ofOption β _ (Classical.propDecidable _)

/-- A recursion whose calls from `c'` on stay at `c'` or above, and which
consults nothing below `c'`, is its recursion shifted down by `c'` from `c'`
on, and its body at the undefined function below. -/
theorem fixed_peel (p q : Program ℕ β β) (c' : ℕ)
    (hq : ∀ g m, q.eval g m = p.eval (fun y => (Functions.subN.apply (some y) (some c')).bind g) (m + c'))
    (hl : p.LocalOn (fun x => c' ≤ x) (fun y => c' ≤ y))
    (hb : p.LocalOn (fun x => x < c') (fun y => y < 0)) (x : ℕ) :
    FixedPoint.value p.functional x =
      if c' ≤ x then FixedPoint.value q.functional (x - c') else p.eval (fun _ => none) x := by
  classical
  let t : ℕ → Option Bool := fun y => some (decide (c' ≤ y))
  let p' : Program ℕ β β := .branch (.constant t) p (.constant (fun _ => none))
  have hloc : p.Local (fun y => t y = some true) := by
    intro g k y hy hk
    apply hl g k y (by simpa [t] using hy)
    intro z hz
    exact hk z (by simp [t, hz])
  have hguard : ∀ y, FixedPoint.value p'.functional y =
      Binding.guardValue (t y) (FixedPoint.value p.functional y) :=
    fun y => fixed_guard p' t p p rfl (fun _ _ => rfl) hloc y
  have hshift : ∀ y, FixedPoint.value p'.functional y =
      (Functions.subN.apply (some y) (some c')).bind (FixedPoint.value q.functional) := by
    apply fixed_shift p' q c'
    · intro g m
      rw [hq]
      change _ = (t (m + c')).bind (fun b => if b then p.eval _ (m + c') else none)
      simp [t]
    · intro y hy
      by_contra hn
      rw [hguard y] at hy
      simp [t, hn, Binding.guardValue, Value.Defined] at hy
  by_cases hx : c' ≤ x
  · simp only [hx, if_true]
    have h1 := hguard x
    rw [hshift x] at h1
    simp only [t, hx, decide_true, Binding.guardValue, beq_self_eq_true, if_true] at h1
    rw [← h1, subN_some]
    simp [hx]
  · simp only [hx, if_false]
    rw [value_unfold]
    exact hb _ _ x (by omega) (fun y hy => absurd hy (by omega))

/-- Read the peeled recursion as a conditional on `c' ≤ x`. -/
theorem peel_read (c' x : ℕ) (v : ℕ → Option β) (e e' : Option β) (he : x < c' → e = e') :
    (if c' ≤ x then v (x - c') else e) =
      Binding.conditionalValue (Functions.leN.apply (some c') (some x))
        ((Functions.subN.apply (some x) (some c')).bind v) e' := by
  by_cases hx : c' ≤ x
  · simp [hx, Binding.conditionalValue, Function2.apply, Functions.leN, Functions.subN]
  · have h := he (by omega)
    simp [hx, h, Binding.conditionalValue, Function2.apply, Functions.leN]

/-- Below `c'`, a body `[n<c]·b+[¬(n<c)]·s` with `c' ≤ c` is its base value. -/
theorem peel_base_lt [AddZeroClass β] (add : Option β → Option β → Option β) (ha : add = Value.add)
    (c' c x : ℕ) (hc : c' ≤ c) (hx : x < c') (b s : Option β) :
    add (Value.mask (Functions.ltN.apply (some x) (some c)) b)
      (Value.mask (Value.not (Functions.ltN.apply (some x) (some c))) s) = b := by
  subst ha
  have h : x < c := by omega
  cases b <;> simp [h, Function2.apply, Functions.ltN, Value.mask, Value.not, Value.add]

theorem peel_base_lt_swap [AddZeroClass β] (add : Option β → Option β → Option β) (ha : add = Value.add)
    (c' c x : ℕ) (hc : c' ≤ c) (hx : x < c') (b s : Option β) :
    add (Value.mask (Value.not (Functions.ltN.apply (some x) (some c))) s)
      (Value.mask (Functions.ltN.apply (some x) (some c)) b) = b := by
  subst ha
  have h : x < c := by omega
  cases b <;> simp [h, Function2.apply, Functions.ltN, Value.mask, Value.not, Value.add]

theorem peel_base_le [AddZeroClass β] (add : Option β → Option β → Option β) (ha : add = Value.add)
    (c' d x : ℕ) (hd : c' ≤ d + 1) (hx : x < c') (b s : Option β) :
    add (Value.mask (Functions.leN.apply (some x) (some d)) b)
      (Value.mask (Value.not (Functions.leN.apply (some x) (some d))) s) = b := by
  subst ha
  have h : x ≤ d := by omega
  cases b <;> simp [h, Function2.apply, Functions.leN, Value.mask, Value.not, Value.add]

theorem peel_base_le_swap [AddZeroClass β] (add : Option β → Option β → Option β) (ha : add = Value.add)
    (c' d x : ℕ) (hd : c' ≤ d + 1) (hx : x < c') (b s : Option β) :
    add (Value.mask (Value.not (Functions.leN.apply (some x) (some d))) s)
      (Value.mask (Functions.leN.apply (some x) (some d)) b) = b := by
  subst ha
  have h : x ≤ d := by omega
  cases b <;> simp [h, Function2.apply, Functions.leN, Value.mask, Value.not, Value.add]

/-- A countdown from the step side of a bound `c' + k ≤ n` stays at `c'` or above. -/
theorem peel_ge_call (c' k j : ℕ) (hj : j ≤ k) (x y : ℕ)
    (hx : c' ≤ x ∧ Functions.leN.apply (some (c' + k)) (some x) = some true)
    (hy : Functions.subN.apply (some x) (some j) = some y) : c' ≤ y := by
  obtain ⟨_, h⟩ := hx
  simp [Function2.apply, Functions.leN, Functions.subN] at h hy
  omega

theorem peel_gt_call (c' k j : ℕ) (hj : j ≤ k) (x y : ℕ)
    (hx : c' ≤ x ∧ Functions.ltN.apply (some (c' + k - 1)) (some x) = some true)
    (hy : Functions.subN.apply (some x) (some j) = some y) : c' ≤ y := by
  obtain ⟨_, h⟩ := hx
  simp [Function2.apply, Functions.ltN, Functions.subN] at h hy
  omega

theorem peel_ge_absurd (c' k : ℕ) (x y : ℕ)
    (hx : x < c' ∧ Functions.leN.apply (some (c' + k)) (some x) = some true) : y < 0 := by
  obtain ⟨h1, h⟩ := hx
  simp [Function2.apply, Functions.leN] at h
  omega

theorem peel_gt_absurd (c' k : ℕ) (hk : 1 ≤ k) (x y : ℕ)
    (hx : x < c' ∧ Functions.ltN.apply (some (c' + k - 1)) (some x) = some true) : y < 0 := by
  obtain ⟨h1, h⟩ := hx
  simp [Function2.apply, Functions.ltN] at h
  omega

/-- The step test `c ≤ n` at `n = m + c'` is the test `c - c' ≤ m`. -/
theorem peel_ge (m c' c k : ℕ) (hc : c = c' + k) :
    Functions.leN.apply (some k) (some m) = Functions.leN.apply (some c) (some (m + c')) := by
  subst hc
  simp only [Function2.apply, Functions.leN, Option.some_bind, if_true, Option.some.injEq]
  apply decide_eq_decide.mpr
  omega

theorem peel_gt (m c' d e : ℕ) (hd : d = c' + e) :
    Functions.ltN.apply (some e) (some m) = Functions.ltN.apply (some d) (some (m + c')) := by
  subst hd
  simp only [Function2.apply, Functions.ltN, Option.some_bind, if_true, Option.some.injEq]
  apply decide_eq_decide.mpr
  omega

theorem peel_base_ge [AddZeroClass β] (add : Option β → Option β → Option β) (ha : add = Value.add)
    (c' c x : ℕ) (hc : c' ≤ c) (hx : x < c') (b s : Option β) :
    add (Value.mask (Functions.leN.apply (some c) (some x)) s)
      (Value.mask (Value.not (Functions.leN.apply (some c) (some x))) b) = b := by
  subst ha
  have h : ¬ c ≤ x := by omega
  cases b <;> simp [h, Function2.apply, Functions.leN, Value.mask, Value.not, Value.add]

theorem peel_base_ge_swap [AddZeroClass β] (add : Option β → Option β → Option β) (ha : add = Value.add)
    (c' c x : ℕ) (hc : c' ≤ c) (hx : x < c') (b s : Option β) :
    add (Value.mask (Value.not (Functions.leN.apply (some c) (some x))) b)
      (Value.mask (Functions.leN.apply (some c) (some x)) s) = b := by
  subst ha
  have h : ¬ c ≤ x := by omega
  cases b <;> simp [h, Function2.apply, Functions.leN, Value.mask, Value.not, Value.add]

theorem peel_base_gt [AddZeroClass β] (add : Option β → Option β → Option β) (ha : add = Value.add)
    (c' d x : ℕ) (hd : c' ≤ d + 1) (hx : x < c') (b s : Option β) :
    add (Value.mask (Functions.ltN.apply (some d) (some x)) s)
      (Value.mask (Value.not (Functions.ltN.apply (some d) (some x))) b) = b := by
  subst ha
  have h : ¬ d < x := by omega
  cases b <;> simp [h, Function2.apply, Functions.ltN, Value.mask, Value.not, Value.add]

theorem peel_base_gt_swap [AddZeroClass β] (add : Option β → Option β → Option β) (ha : add = Value.add)
    (c' d x : ℕ) (hd : c' ≤ d + 1) (hx : x < c') (b s : Option β) :
    add (Value.mask (Value.not (Functions.ltN.apply (some d) (some x))) b)
      (Value.mask (Functions.ltN.apply (some d) (some x)) s) = b := by
  subst ha
  have h : ¬ d < x := by omega
  cases b <;> simp [h, Function2.apply, Functions.ltN, Value.mask, Value.not, Value.add]

/-- A branch on a positivity test `t = ¬z` reads as a branch on the zero
test `z`, with the two masks exchanged. -/
theorem zero_test_canon [AddZeroClass β] (add : Option β → Option β → Option β) (ha : add = Value.add)
    (t z : Option Bool) (h : t = Value.not z) (s b : Option β) :
    add (Value.mask t s) (Value.mask (Value.not t) b) = add (Value.mask z b) (Value.mask (Value.not z) s) := by
  subst ha; subst h
  rcases z with _ | _ | _ <;> cases s <;> cases b <;> simp [Value.mask, Value.not, Value.add]

theorem zero_test_canon_swap [AddZeroClass β] (add : Option β → Option β → Option β) (ha : add = Value.add)
    (t z : Option Bool) (h : t = Value.not z) (s b : Option β) :
    add (Value.mask (Value.not t) b) (Value.mask t s) = add (Value.mask z b) (Value.mask (Value.not z) s) := by
  subst ha; subst h
  rcases z with _ | _ | _ <;> cases s <;> cases b <;> simp [Value.mask, Value.not, Value.add]

theorem positive_lt (v : Option ℕ) :
    Functions.ltN.apply (some 0) v =
      Value.not (Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply v))) := by
  rcases v with _ | n
  · rfl
  · by_cases h : n = 0 <;> simp [h, Value.not, Function1.apply, Function2.apply, Functions.ltN,
      Functions.nonzeroZ, Functions.castNZ, Nat.pos_iff_ne_zero]

theorem positive_le (v : Option ℕ) :
    Functions.leN.apply (some 1) v =
      Value.not (Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply v))) := by
  rcases v with _ | n
  · rfl
  · by_cases h : n = 0 <;> simp [h, Value.not, Function1.apply, Function2.apply, Functions.leN,
      Functions.nonzeroZ, Functions.castNZ, Nat.one_le_iff_ne_zero]

theorem positive_nonzero (v : Option ℕ) :
    Functions.nonzeroZ.apply (Functions.castNZ.apply v) =
      Value.not (Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply v))) := by
  rcases v with _ | n
  · rfl
  · by_cases h : n = 0 <;> simp [h, Value.not, Function1.apply, Functions.nonzeroZ, Functions.castNZ]

/-- Normalizing the scalar leaves in a recursive kernel can already
have moved the nonzero test through the natural-to-integer cast. -/
private theorem nonzero_nat_cast (v : Option ℕ) :
    Functions.nonzeroN.apply v = Functions.nonzeroZ.apply (Functions.castNZ.apply v) := by
  rcases v with _ | n
  · rfl
  · by_cases h : n = 0 <;> simp [h, Function1.apply, Functions.nonzeroN, Functions.nonzeroZ, Functions.castNZ]

theorem positive_nat (v : Option ℕ) :
    Functions.nonzeroN.apply v =
      Value.not (Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply v))) :=
  (nonzero_nat_cast v).trans (positive_nonzero v)

theorem zero_nat (v : Option ℕ) :
    Value.not (Functions.nonzeroN.apply v) =
      Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply v)) :=
  congrArg Value.not (nonzero_nat_cast v)

/-- A base test `n<1` or `n≤0` is the base test `n=0`, the masks in place. -/
theorem zero_test_base [AddZeroClass β] (add : Option β → Option β → Option β) (ha : add = Value.add)
    (t z : Option Bool) (h : t = z) (s b : Option β) :
    add (Value.mask t b) (Value.mask (Value.not t) s) = add (Value.mask z b) (Value.mask (Value.not z) s) := by
  subst ha; subst h; rfl

theorem zero_test_base_swap [AddZeroClass β] (add : Option β → Option β → Option β) (ha : add = Value.add)
    (t z : Option Bool) (h : t = z) (s b : Option β) :
    add (Value.mask (Value.not t) s) (Value.mask t b) = add (Value.mask z b) (Value.mask (Value.not z) s) := by
  subst ha; subst h
  rcases t with _ | _ | _ <;> cases s <;> cases b <;> simp [Value.mask, Value.not, Value.add]

theorem zero_lt (v : Option ℕ) :
    Functions.ltN.apply v (some 1) = Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply v)) := by
  rcases v with _ | n
  · rfl
  · by_cases h : n = 0 <;> simp [h, Value.not, Function1.apply, Function2.apply, Functions.ltN,
      Functions.nonzeroZ, Functions.castNZ, Nat.lt_one_iff]

theorem zero_le (v : Option ℕ) :
    Functions.leN.apply v (some 0) = Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply v)) := by
  rcases v with _ | n
  · rfl
  · by_cases h : n = 0 <;> simp [h, Value.not, Function1.apply, Function2.apply, Functions.leN,
      Functions.nonzeroZ, Functions.castNZ]

end QSym.Recursion
