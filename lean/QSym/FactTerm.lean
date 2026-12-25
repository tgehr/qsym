import QSym.PieceTerm
import QSym.ErrorBounds

/-!
What follows from the conditions on an expression: that other expressions in
them are not negative, positive, or not zero. This is found by the form of an
expression, where every part of it can be a multiple of a side of a condition
with a number added.
-/
set_option linter.unusedSectionVars false
noncomputable section
namespace QSym.RealTerm
open AlgebraCertificate (Monomial)

section
variable [Values]

/-- What is known of a number: that it is not negative, positive, or not zero. -/
inductive Bound where
  | least | above | apart
  deriving DecidableEq

def Bound.says : Bound → ℝ → Prop
  | least, x => 0 ≤ x
  | above, x => 0 < x
  | apart, x => x ≠ 0

abbrev Fact := Bound × Term
def Fact.holds (xs : List ℝ) (f : Fact) : Prop := f.1.says (f.2.denote xs)

/-- They are the same polynomial in the atoms and the parameters. -/
def Term.alike (s t : Term) : Bool := match s.form, t.form with
  | some p, some q => decide (p = q)
  | _, _ => false

theorem Term.alike_value {s t : Term} (h : s.alike t = true) (xs : List ℝ) : s.denote xs = t.denote xs := by
  unfold alike at h
  split at h
  · rename_i hs ht
    rw [form_value xs s hs, form_value xs t ht, of_decide_eq_true h]
  · cases h

/-- Two comparisons of the same numbers in both directions, which do not both hold. -/
def Cond.unequal : Cond → Cond → List Fact
  | .le a b, .le c d => if (Term.sub b a).alike (.sub c d) then [(.apart, .sub b a)] else []
  | _, _ => []

/-- What a condition says if it holds, or if it does not. -/
def Cond.facts : Bool → Cond → List Fact
  | true, .le a b => [(.least, .sub b a)]
  | false, .le a b => [(.above, .sub a b)]
  | true, .lt a b => [(.above, .sub b a)]
  | false, .lt a b => [(.least, .sub a b)]
  | b, .not p => p.facts !b
  | true, .and p q => p.facts true ++ q.facts true
  | false, .or p q => p.facts false ++ q.facts false
  | false, .and p q => p.unequal q
  | _, _ => []

theorem Cond.facts_spec {xs : List ℝ} : ∀ {p : Cond} {b : Bool}, p.holds xs = b → ∀ f ∈ p.facts b, Fact.holds xs f
  | .truth _, true, _, _, hf | .truth _, false, _, _, hf => absurd hf List.not_mem_nil
  | .le a b, true, h, f, hf => by rw [List.mem_singleton.1 hf]; exact sub_nonneg.2 (of_decide_eq_true h)
  | .le a b, false, h, f, hf => by rw [List.mem_singleton.1 hf]; exact sub_pos.2 (not_le.1 (of_decide_eq_false h))
  | .lt a b, true, h, f, hf => by rw [List.mem_singleton.1 hf]; exact sub_pos.2 (of_decide_eq_true h)
  | .lt a b, false, h, f, hf => by rw [List.mem_singleton.1 hf]; exact sub_nonneg.2 (not_lt.1 (of_decide_eq_false h))
  | .not p, b, h, f, hf => by
    have h : (!p.holds xs) = b := h
    have hf : f ∈ p.facts !b := by cases b <;> exact hf
    exact facts_spec (p := p) (by rw [← h, Bool.not_not]) f hf
  | .and p q, true, h, f, hf => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    exact (List.mem_append.1 hf).elim (facts_spec h1 f) (facts_spec h2 f)
  | .or p q, false, h, f, hf => by
    obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.1 h
    exact (List.mem_append.1 hf).elim (facts_spec h1 f) (facts_spec h2 f)
  | .or _ _, true, _, _, hf => absurd hf List.not_mem_nil
  | .and p q, false, h, f, hf => by
    replace hf : f ∈ p.unequal q := hf
    unfold unequal at hf
    split at hf
    · rename_i a b c d
      split_ifs at hf with hs
      · rw [List.mem_singleton.1 hf]
        have e : b.denote xs - a.denote xs = c.denote xs - d.denote xs := Term.alike_value hs xs
        have h : (decide (a.denote xs ≤ b.denote xs) && decide (c.denote xs ≤ d.denote xs)) = false := h
        show b.denote xs - a.denote xs ≠ 0
        intro z
        have h1 : a.denote xs ≤ b.denote xs := by linarith
        have h2 : c.denote xs ≤ d.denote xs := by linarith
        simp [h1, h2] at h
      · exact absurd hf List.not_mem_nil
    · exact absurd hf List.not_mem_nil

/-- The coefficient of a monomial. -/
def coefficient (m : Monomial) : Poly → ℚ
  | [] => 0
  | t :: p => if t.1 = m then t.2 else coefficient m p

/-- The numbers `c` and `r` for which `p` is `c·q + r`. -/
def multiple (q p : Poly) : Option (ℚ × ℚ) := match q.find? fun x => !x.1.isEmpty with
  | some (m, a) => (RealTerm.number (add p (scaled [] (-(coefficient m p / a)) q))).map fun r => (coefficient m p / a, r)
  | none => none

private theorem without {xs : List ℝ} (q p : Poly) (c : ℚ) : value (formAt xs) (add p (scaled [] (-c) q)) = value (formAt xs) p - c * value (formAt xs) q := by
  rw [add_value, scaled_value]
  simp only [monomialValue, mul_one, Rat.cast_neg]
  ring

theorem multiple_spec {xs : List ℝ} {q p : Poly} {c r : ℚ} (h : multiple q p = some (c, r)) : value (formAt xs) p = c * value (formAt xs) q + r := by
  unfold multiple at h
  split at h
  · rename_i m a _
    obtain ⟨r', hr, e⟩ := Option.map_eq_some_iff.1 h
    cases e
    have e := number_value (formAt xs) hr
    rw [without] at e
    linarith
  · cases h

/-- The numbers `c`, `d` and `r` for which `p` is `c·q + d·s + r`. -/
def combined (q s p : Poly) : Option (ℚ × ℚ × ℚ) := match q.find? fun x => !x.1.isEmpty with
  | some (m, a) => (multiple (add s (scaled [] (-(coefficient m s / a)) q)) (add p (scaled [] (-(coefficient m p / a)) q))).map fun x =>
      (coefficient m p / a - x.1 * (coefficient m s / a), x)
  | none => none

theorem combined_spec {xs : List ℝ} {q s p : Poly} {c d r : ℚ} (h : combined q s p = some (c, d, r)) :
    value (formAt xs) p = c * value (formAt xs) q + d * value (formAt xs) s + r := by
  unfold combined at h
  split at h
  · rename_i m a _
    obtain ⟨⟨d', r'⟩, hr, e⟩ := Option.map_eq_some_iff.1 h
    cases e
    have e := multiple_spec (xs := xs) hr
    rw [without, without] at e
    simp only [Rat.cast_sub, Rat.cast_mul]
    linear_combination e
  · cases h

/-- What the sign of `x` says of the one of `c·x + r`. -/
def follows : Bound → Bound → ℚ → ℚ → Bool
  | .least, .least, c, r | .above, .least, c, r => decide (0 ≤ c) && decide (0 ≤ r)
  | .least, .above, c, r => decide (0 ≤ c) && decide (0 < r)
  | .above, .above, c, r => (decide (0 < c) && decide (0 ≤ r)) || (decide (0 ≤ c) && decide (0 < r))
  | .least, .apart, c, r => (decide (0 ≤ c) && decide (0 < r)) || (decide (c ≤ 0) && decide (r < 0))
  | .above, .apart, c, r => (decide (0 ≤ c) && decide (0 < r)) || (decide (c ≤ 0) && decide (r < 0)) || (decide (c ≠ 0) && decide (r = 0))
  | .apart, .apart, c, r => decide (c ≠ 0) && decide (r = 0)
  | .apart, _, _, _ => false

theorem follows_spec {k g : Bound} {c r : ℚ} {x : ℝ} (h : follows k g c r = true) (hx : k.says x) : g.says (c * x + r) := by
  have cast_le {q : ℚ} (h : 0 ≤ q) : (0 : ℝ) ≤ q := by exact_mod_cast h
  have cast_lt {q : ℚ} (h : 0 < q) : (0 : ℝ) < q := by exact_mod_cast h
  have cast_ge {q : ℚ} (h : q ≤ 0) : (q : ℝ) ≤ 0 := by exact_mod_cast h
  have cast_gt {q : ℚ} (h : q < 0) : (q : ℝ) < 0 := by exact_mod_cast h
  have cast_ne {q : ℚ} (h : q ≠ 0) : (q : ℝ) ≠ 0 := by exact_mod_cast h
  cases k <;> cases g <;> simp only [follows, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, reduceCtorEq] at h <;> simp only [Bound.says] at hx ⊢
  · have := mul_nonneg (cast_le h.1) hx; linarith [cast_le h.2]
  · have := mul_nonneg (cast_le h.1) hx; linarith [cast_lt h.2]
  · rcases h with h | h
    · have := mul_nonneg (cast_le h.1) hx; exact ne_of_gt (by linarith [cast_lt h.2])
    · have := mul_nonpos_of_nonpos_of_nonneg (cast_ge h.1) hx; exact ne_of_lt (by linarith [cast_gt h.2])
  · have := mul_nonneg (cast_le h.1) hx.le; linarith [cast_le h.2]
  · rcases h with h | h
    · have := mul_pos (cast_lt h.1) hx; linarith [cast_le h.2]
    · have := mul_nonneg (cast_le h.1) hx.le; linarith [cast_lt h.2]
  · rcases h with (h | h) | h
    · have := mul_nonneg (cast_le h.1) hx.le; exact ne_of_gt (by linarith [cast_lt h.2])
    · have := mul_nonpos_of_nonpos_of_nonneg (cast_ge h.1) hx.le; exact ne_of_lt (by linarith [cast_gt h.2])
    · rw [h.2, Rat.cast_zero, add_zero]; exact mul_ne_zero (cast_ne h.1) hx.ne'
  · rw [h.2, Rat.cast_zero, add_zero]; exact mul_ne_zero (cast_ne h.1) hx

def implies (f : Fact) (g : Bound) (t : Term) : Bool := match f.2.form, t.form with
  | some q, some p => match multiple q p with
    | some (c, r) => follows f.1 g c r
    | none => false
  | _, _ => decide (f.2 = t) && follows f.1 g 1 0

theorem implies_spec {xs : List ℝ} {f : Fact} {g : Bound} {t : Term} (h : implies f g t = true) (hf : f.holds xs) : g.says (t.denote xs) := by
  unfold implies at h
  split at h
  · rename_i q p hq hp
    split at h
    · rename_i c r e
      rw [form_value xs t hp, multiple_spec e, ← form_value xs f.2 hq]; exact follows_spec h hf
    · cases h
  · obtain ⟨e, h⟩ := Bool.and_eq_true_iff.1 h
    have := follows_spec h hf
    rw [of_decide_eq_true e] at this
    simpa using this

/-- What the signs of `x` and `y` say of the one of `c·x + d·y + r`. -/
def adds : Bound → Bound → Bound → ℚ → ℚ → ℚ → Bool
  | .apart, _, _, _, _, _ | _, .apart, _, _, _, _ => false
  | _, _, .least, c, d, r => decide (0 ≤ c) && decide (0 ≤ d) && decide (0 ≤ r)
  | k, l, _, c, d, r => decide (0 ≤ c) && decide (0 ≤ d) && decide (0 ≤ r) &&
      (decide (0 < r) || (decide (k = .above) && decide (0 < c)) || (decide (l = .above) && decide (0 < d)))

theorem adds_spec {k l g : Bound} {c d r : ℚ} {x y : ℝ} (h : adds k l g c d r = true) (hx : k.says x) (hy : l.says y) : g.says (c * x + d * y + r) := by
  have cast_le {q : ℚ} (h : 0 ≤ q) : (0 : ℝ) ≤ q := by exact_mod_cast h
  have cast_lt {q : ℚ} (h : 0 < q) : (0 : ℝ) < q := by exact_mod_cast h
  have weak : ∀ {b : Bound} {x : ℝ}, b ≠ .apart → b.says x → 0 ≤ x := fun {b} {x} hb hx => by
    cases b with
    | least => exact hx
    | above => exact le_of_lt hx
    | apart => exact absurd rfl hb
  have hk : k ≠ .apart := by rintro rfl; cases l <;> cases g <;> exact absurd h Bool.false_ne_true
  have hl : l ≠ .apart := by rintro rfl; cases k <;> cases g <;> exact absurd h Bool.false_ne_true
  have x0 := weak hk hx
  have y0 := weak hl hy
  have signs : 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ r := by
    cases k <;> cases l <;> cases g <;> simp only [adds, Bool.and_eq_true, decide_eq_true_eq, reduceCtorEq] at h <;> tauto
  have hc := mul_nonneg (cast_le signs.1) x0
  have hd := mul_nonneg (cast_le signs.2.1) y0
  have hr := cast_le signs.2.2
  by_cases hg : g = .least
  · subst hg; exact add_nonneg (add_nonneg hc hd) hr
  · have more : 0 < r ∨ (k = .above ∧ 0 < c) ∨ (l = .above ∧ 0 < d) := by
      cases k <;> cases l <;> cases g <;> simp only [adds, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, reduceCtorEq] at h <;> first | exact absurd rfl hg | tauto
    have : 0 < (c : ℝ) * x + d * y + r := by
      rcases more with p | ⟨rfl, p⟩ | ⟨rfl, p⟩
      · linarith [cast_lt p]
      · linarith [mul_pos (cast_lt p) hx]
      · linarith [mul_pos (cast_lt p) hy]
    cases g with
    | least => exact absurd rfl hg
    | above => exact this
    | apart => exact this.ne'

/-- By two facts together. -/
def implied (f h : Fact) (g : Bound) (t : Term) : Bool := match f.2.form, h.2.form, t.form with
  | some q, some s, some p => match combined q s p with
    | some (c, d, r) => adds f.1 h.1 g c d r || (decide (g = .apart) && adds f.1 h.1 g (-c) (-d) (-r))
    | none => false
  | _, _, _ => false

theorem implied_spec {xs : List ℝ} {f h : Fact} {g : Bound} {t : Term} (i : implied f h g t = true) (hf : f.holds xs) (hh : h.holds xs) : g.says (t.denote xs) := by
  unfold implied at i
  split at i
  · rename_i q s p hq hs hp
    split at i
    · rename_i c d r e
      rw [form_value xs t hp, combined_spec e, ← form_value xs f.2 hq, ← form_value xs h.2 hs]
      rcases Bool.or_eq_true_iff.1 i with i | i
      · exact adds_spec i hf hh
      · obtain ⟨hg, i⟩ := Bool.and_eq_true_iff.1 i
        have := adds_spec i hf hh
        rw [of_decide_eq_true hg] at this ⊢
        refine fun z => this ?_
        push_cast
        linear_combination -z
    · cases i
  · cases i

/-- By one of the facts, or by two of them. -/
def anyOf (g : Bound) (t : Term) : List Fact → Bool
  | [] => false
  | f :: hs => implies f g t || (hs.any fun h => implied f h g t) || anyOf g t hs

theorem anyOf_spec {g : Bound} {t : Term} {xs : List ℝ} : ∀ {hs : List Fact}, (∀ f ∈ hs, Fact.holds xs f) → anyOf g t hs = true → g.says (t.denote xs)
  | [], _, h => absurd h Bool.false_ne_true
  | f :: hs, k, h => by
    rcases Bool.or_eq_true_iff.1 h with h | h
    · rcases Bool.or_eq_true_iff.1 h with h | h
      · exact implies_spec h (k f (List.mem_cons_self ..))
      · obtain ⟨e, he, i⟩ := List.any_eq_true.1 h
        exact implied_spec i (k f (List.mem_cons_self ..)) (k e (List.mem_cons_of_mem _ he))
    · exact anyOf_spec (fun e he => k e (List.mem_cons_of_mem _ he)) h

/-- Of a number. -/
def Bound.number : Bound → ℚ → Bool
  | least, q => decide (0 ≤ q)
  | above, q => decide (0 < q)
  | apart, q => decide (q ≠ 0)

theorem Bound.number_spec : ∀ {g : Bound} {q : ℚ}, g.number q = true → g.says (q : ℝ)
  | least, _, h => by show (0 : ℝ) ≤ _; exact_mod_cast of_decide_eq_true h
  | above, _, h => by show (0 : ℝ) < _; exact_mod_cast of_decide_eq_true h
  | apart, _, h => by show _ ≠ (0 : ℝ); exact_mod_cast of_decide_eq_true h

/-- A variable whose square a polynomial has with a positive factor. -/
def leading : Poly → Option (ℕ × ℚ)
  | [] => none
  | (m, a) :: p => match m with
    | [(x, 2)] => if 0 < a then some (x, a) else leading p
    | _ => leading p

/-- The number `q` for which `p - a·q²` does not have `x` in it, if `p` is quadratic in `x` with the factor `a`. -/
def centre (x : ℕ) (a : ℚ) (p : Poly) : Poly :=
  add (p.filterMap fun m => if (x, 1) ∈ m.1 then some (m.1.erase (x, 1), m.2 / (2 * a)) else none) [([(x, 1)], 1)]

private def ends (strict : Bool) (p : Poly) : Bool := match RealTerm.number p with
  | some c => if strict then decide (0 < c) else decide (0 ≤ c)
  | none => false

/-- A sum of squares and a number that is not negative, or positive. -/
def sumOfSquares (strict : Bool) : ℕ → Poly → Bool
  | 0, p => ends strict p
  | n + 1, p => ends strict p || (match leading p with
    | some (x, a) => sumOfSquares strict n (add p (scaled [] (-a) (mul (centre x a p) (centre x a p))))
    | none => false)

private theorem leading_spec : ∀ {p : Poly} {x : ℕ} {a : ℚ}, leading p = some (x, a) → 0 < a
  | [], _, _, h => absurd h (by simp [leading])
  | (m, b) :: p, x, a, h => by
    unfold leading at h
    split at h
    · split_ifs at h with hb
      · cases h; exact hb
      · exact leading_spec h
    · exact leading_spec h

private theorem ends_spec {v : ℕ → ℝ} {strict : Bool} {p : Poly} (h : ends strict p = true) : 0 ≤ value v p ∧ (strict = true → 0 < value v p) := by
  unfold ends at h
  split at h
  · rename_i c hc
    rw [number_value v hc]
    cases strict
    · exact ⟨by exact_mod_cast of_decide_eq_true h, fun h => absurd h Bool.false_ne_true⟩
    · have : (0 : ℝ) < c := by exact_mod_cast of_decide_eq_true h
      exact ⟨this.le, fun _ => this⟩
  · cases h

theorem sumOfSquares_spec {v : ℕ → ℝ} {strict : Bool} : ∀ {n : ℕ} {p : Poly}, sumOfSquares strict n p = true → 0 ≤ value v p ∧ (strict = true → 0 < value v p)
  | 0, _, h => ends_spec h
  | n + 1, p, h => by
    rcases Bool.or_eq_true_iff.1 h with h | h
    · exact ends_spec h
    · split at h
      · rename_i x a ha
        have pos : (0 : ℝ) < a := by exact_mod_cast leading_spec ha
        have i := sumOfSquares_spec (v := v) h
        rw [add_value, scaled_value, mul_value] at i
        simp only [monomialValue, mul_one, Rat.cast_neg] at i
        have s := mul_nonneg pos.le (mul_self_nonneg (value v (centre x a p)))
        exact ⟨by linarith [i.1], fun hs => by linarith [i.2 hs]⟩
      · cases h

/-- Whether this is known of a polynomial as a sum of squares. -/
def Bound.square (g : Bound) (p : Poly) : Bool := match g with
  | .least => sumOfSquares false 3 p
  | .above => sumOfSquares true 3 p
  | .apart => sumOfSquares true 3 p || sumOfSquares true 3 (scaled [] (-1) p)

theorem Bound.square_spec {v : ℕ → ℝ} {g : Bound} {p : Poly} (h : g.square p = true) : g.says (value v p) := by
  cases g with
  | least => exact (sumOfSquares_spec h).1
  | above => exact (sumOfSquares_spec h).2 rfl
  | apart =>
    rcases Bool.or_eq_true_iff.1 h with h | h
    · exact ((sumOfSquares_spec h).2 rfl).ne'
    · have := (sumOfSquares_spec (v := v) h).2 rfl
      rw [scaled_value] at this
      simp only [monomialValue, mul_one, Rat.cast_neg, Rat.cast_one] at this
      exact ne_of_lt (by linarith)

/-- For a function, where this is known of its argument. -/
def Fun.sure (f : Fun) (a : Bound → Bool) (g : Bound) : Bool := match f with
  | .exp | .cosh | .erfc | .pi => true
  | .erf | .erfi | .sinh | .tanh | .atan => a g
  | .sqrt => decide (g = .least) || a .above
  | .abs => decide (g = .least) || a .apart
  | .power _ => (decide (g = .least) && a .least) || a .above
  | .expint => a .above
  | .bessel _ => decide (g = .least) || a .above
  | _ => false

theorem Bound.of_above {x : ℝ} (h : 0 < x) : ∀ g : Bound, g.says x
  | least => h.le
  | above => h
  | apart => h.ne'

private theorem Bound.increasing {f : ℝ → ℝ} (hf : StrictMono f) (h0 : f 0 = 0) {x : ℝ} : ∀ {g : Bound}, g.says x → g.says (f x)
  | least, h => h0.symm.le.trans (hf.monotone h)
  | above, h => h0.symm.trans_lt (hf h)
  | apart, h => fun e => h (hf.injective (e.trans h0.symm))

theorem Fun.sure_spec {f : Fun} {a : Bound → Bool} {g : Bound} {x : ℝ} (ha : ∀ g, a g = true → g.says x) (h : f.sure a g = true) : g.says (f.at x) := by
  have origin (k : ℝ → ℝ) : 2 / Real.sqrt Real.pi * (∫ t in (0 : ℝ)..0, k t) = 0 := by rw [intervalIntegral.integral_same, mul_zero]
  cases f with
  | exp => exact Bound.of_above (Real.exp_pos x) g
  | cosh => exact Bound.of_above (Real.cosh_pos x) g
  | erfc => exact Bound.of_above (FunctionOrder.erfc_pos x) g
  | pi => exact Bound.of_above Real.pi_pos g
  | erf => exact Bound.increasing (fun _ _ h => FunctionOrder.erf trivial trivial h) (origin _) (ha g h)
  | erfi => exact Bound.increasing (fun _ _ h => FunctionOrder.erfi trivial trivial h) (origin _) (ha g h)
  | sinh => exact Bound.increasing Real.sinh_strictMono Real.sinh_zero (ha g h)
  | tanh => exact Bound.increasing (fun _ _ h => FunctionOrder.tanh trivial trivial h) Real.tanh_zero (ha g h)
  | atan => exact Bound.increasing Real.arctan_strictMono Real.arctan_zero (ha g h)
  | sqrt =>
    rcases Bool.or_eq_true_iff.1 h with h | h
    · rw [of_decide_eq_true h]; exact Real.sqrt_nonneg x
    · exact Bound.of_above (Real.sqrt_pos.2 (ha _ h)) g
  | abs =>
    rcases Bool.or_eq_true_iff.1 h with h | h
    · rw [of_decide_eq_true h]; exact abs_nonneg x
    · exact Bound.of_above (abs_pos.2 (ha _ h)) g
  | power q =>
    rcases Bool.or_eq_true_iff.1 h with h | h
    · obtain ⟨e, h⟩ := Bool.and_eq_true_iff.1 h
      rw [of_decide_eq_true e]; exact Real.rpow_nonneg (ha _ h) _
    · exact Bound.of_above (Real.rpow_pos_of_pos (ha _ h) _) g
  | expint => exact Bound.of_above (Special.expint_pos (ha _ h)) g
  | bessel n =>
    rcases Bool.or_eq_true_iff.1 h with h | h
    · rw [of_decide_eq_true h]; exact Special.besselK_nonneg n x
    · exact Bound.of_above (Special.besselK_pos n (ha _ h)) g
  | log | sin | cos | par => exact absurd h Bool.false_ne_true

/-- By the facts, or as a sum of squares. A number is positive if it is neither negative nor zero. -/
def Term.deduced (hs : List Fact) (t : Term) (g : Bound) : Bool :=
  anyOf g t hs || (decide (g = .above) && (anyOf .least t hs && hs.any fun f => implies f .apart t)) || (match t.form with
    | some p => g.square p
    | none => false)

theorem Term.deduced_spec {hs : List Fact} {xs : List ℝ} (h : ∀ f ∈ hs, Fact.holds xs f) (t : Term) (g : Bound) (ht : t.deduced hs g = true) : g.says (t.denote xs) := by
  rcases Bool.or_eq_true_iff.1 ht with ht | ht
  · rcases Bool.or_eq_true_iff.1 ht with ht | ht
    · exact anyOf_spec h ht
    · obtain ⟨e, ht⟩ := Bool.and_eq_true_iff.1 ht
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 ht
      obtain ⟨f, hf, i⟩ := List.any_eq_true.1 h2
      have apart : t.denote xs ≠ 0 := implies_spec i (h f hf)
      rw [of_decide_eq_true e]
      exact lt_of_le_of_ne (anyOf_spec (g := .least) h h1) (Ne.symm apart)
  · split at ht
    · rename_i p hp
      rw [form_value xs t hp]; exact Bound.square_spec ht
    · cases ht
end

/-- What is known of the parameters: conditions that hold or do not, and what
follows from them. These are data, so that computations with them are about no
real numbers. -/
class Knowledge where
  cases : List (Cond × Bool)
  facts : List Fact

/-- This is right. The atoms do not matter for it. -/
class Sound [Values] [Knowledge] : Prop where
  settled : ∀ c ∈ Knowledge.cases, ∀ xs, c.1.holds xs = c.2
  known : ∀ f ∈ Knowledge.facts, ∀ xs, Fact.holds xs f

@[reducible] def Knowledge.none : Knowledge := ⟨[], []⟩
instance (priority := low) noKnowledge : Knowledge := .none
instance (priority := low) noSound [Values] : @Sound _ .none :=
  @Sound.mk _ .none (fun _ h => absurd h List.not_mem_nil) fun _ h => absurd h List.not_mem_nil

variable [Values] [Knowledge] [Sound]

/-- By these facts and those on the parameters. -/
def Term.known (hs : List Fact) (t : Term) (g : Bound) : Bool := t.deduced (hs ++ Knowledge.facts) g

theorem Term.known_spec {hs : List Fact} {xs : List ℝ} (h : ∀ f ∈ hs, Fact.holds xs f) (t : Term) (g : Bound) (ht : t.known hs g = true) : g.says (t.denote xs) :=
  t.deduced_spec (fun f hf => (List.mem_append.1 hf).elim (h f) fun hf => Sound.known f hf xs) g ht

/-- For a number, or by the facts. -/
def Term.given (hs : List Fact) (t : Term) (g : Bound) : Bool := (match t.number with
  | some q => g.number q
  | none => false) || t.known hs g

theorem Term.given_spec {hs : List Fact} {xs : List ℝ} (h : ∀ f ∈ hs, Fact.holds xs f) {t : Term} {g : Bound} (ht : t.given hs g = true) : g.says (t.denote xs) := by
  rcases Bool.or_eq_true_iff.1 ht with ht | ht
  · split at ht
    · rename_i q hq
      rw [number_eq xs hq]; exact Bound.number_spec ht
    · cases ht
  · exact Term.known_spec h t g ht

/-- Whether this is known of an expression, by its form and these facts. A
logarithm is positive above one. -/
def Term.sure (hs : List Fact) (t : Term) (g : Bound) : Bool := (match t with
  | .zero => decide (g = .least)
  | .one => true
  | .nat n => g.number n
  | .int z => g.number z
  | .rat q => g.number q
  | .neg a => decide (g = .apart) && a.sure hs .apart
  | .inv a => a.sure hs g
  | .add a b => if g = .least then a.sure hs .least && b.sure hs .least else (a.sure hs .above && b.sure hs .least) || (a.sure hs .least && b.sure hs .above)
  | .mul a b | .div a b => a.sure hs g && b.sure hs g
  | .pow a n => a.sure hs g || (decide (n % 2 = 0) && (decide (g = .least) || a.sure hs .apart))
  | .fn .log a => (Term.sub a .one).given hs (if g = .least then .least else .above)
  | .fn f a => f.sure (a.sure hs) g
  | _ => false) || t.known hs g

private theorem Bound.mul {x y : ℝ} : ∀ {g : Bound}, g.says x → g.says y → g.says (x * y)
  | least => mul_nonneg
  | above => mul_pos
  | apart => mul_ne_zero
private theorem Bound.inv {x : ℝ} : ∀ {g : Bound}, g.says x → g.says x⁻¹
  | least => inv_nonneg.2
  | above => inv_pos.2
  | apart => inv_ne_zero

theorem Term.sure_spec {hs : List Fact} {xs : List ℝ} (h : ∀ f ∈ hs, Fact.holds xs f) : ∀ {t : Term} {g : Bound}, t.sure hs g = true → g.says (t.denote xs) := by
  have known := Term.known_spec h
  intro t
  induction t with
  | zero =>
    intro g ht; unfold Term.sure at ht
    exact (Bool.or_eq_true_iff.1 ht).elim (fun z => by rw [of_decide_eq_true z]; exact le_rfl) (known _ _)
  | one => exact fun {g} _ => Bound.of_above zero_lt_one g
  | nat n =>
    intro g ht; unfold Term.sure at ht
    exact (Bool.or_eq_true_iff.1 ht).elim (fun z => by have := Bound.number_spec z; rwa [Rat.cast_natCast] at this) (known _ _)
  | int n =>
    intro g ht; unfold Term.sure at ht
    exact (Bool.or_eq_true_iff.1 ht).elim (fun z => by have := Bound.number_spec z; rwa [Rat.cast_intCast] at this) (known _ _)
  | rat q => intro g ht; unfold Term.sure at ht; exact (Bool.or_eq_true_iff.1 ht).elim Bound.number_spec (known _ _)
  | atom i => intro g ht; unfold Term.sure at ht; exact known _ _ (by simpa using ht)
  | sub a b _ _ => intro g ht; unfold Term.sure at ht; exact known _ _ (by simpa using ht)
  | neg a ih =>
    intro g ht; unfold Term.sure at ht
    refine (Bool.or_eq_true_iff.1 ht).elim (fun z => ?_) (known _ _)
    obtain ⟨e, z⟩ := Bool.and_eq_true_iff.1 z
    rw [of_decide_eq_true e]; exact neg_ne_zero.2 (ih z)
  | inv a ih => intro g ht; unfold Term.sure at ht; exact (Bool.or_eq_true_iff.1 ht).elim (fun z => Bound.inv (ih z)) (known _ _)
  | add a b iha ihb =>
    intro g ht; unfold Term.sure at ht
    refine (Bool.or_eq_true_iff.1 ht).elim (fun z => ?_) (known _ _)
    split_ifs at z with hg
    · subst hg; exact add_nonneg (iha (Bool.and_eq_true_iff.1 z).1) (ihb (Bool.and_eq_true_iff.1 z).2)
    · refine Bound.of_above ?_ g
      rcases Bool.or_eq_true_iff.1 z with z | z
      · exact add_pos_of_pos_of_nonneg (iha (Bool.and_eq_true_iff.1 z).1) (ihb (Bool.and_eq_true_iff.1 z).2)
      · exact add_pos_of_nonneg_of_pos (iha (Bool.and_eq_true_iff.1 z).1) (ihb (Bool.and_eq_true_iff.1 z).2)
  | mul a b iha ihb =>
    intro g ht; unfold Term.sure at ht
    exact (Bool.or_eq_true_iff.1 ht).elim (fun z => Bound.mul (iha (Bool.and_eq_true_iff.1 z).1) (ihb (Bool.and_eq_true_iff.1 z).2)) (known _ _)
  | div a b iha ihb =>
    intro g ht; unfold Term.sure at ht
    refine (Bool.or_eq_true_iff.1 ht).elim (fun z => ?_) (known _ _)
    show g.says (_ / _)
    rw [div_eq_mul_inv]; exact Bound.mul (iha (Bool.and_eq_true_iff.1 z).1) (Bound.inv (ihb (Bool.and_eq_true_iff.1 z).2))
  | pow a n ih =>
    intro g ht; unfold Term.sure at ht
    refine (Bool.or_eq_true_iff.1 ht).elim (fun z => ?_) (known _ _)
    rcases Bool.or_eq_true_iff.1 z with z | z
    · cases g with
      | least => exact pow_nonneg (ih z) n
      | above => exact pow_pos (ih z) n
      | apart => exact pow_ne_zero n (ih z)
    · obtain ⟨e, z⟩ := Bool.and_eq_true_iff.1 z
      have e : Even n := Nat.even_iff.2 (of_decide_eq_true e)
      rcases Bool.or_eq_true_iff.1 z with z | z
      · rw [of_decide_eq_true z]; exact e.pow_nonneg _
      · exact Bound.of_above (e.pow_pos (ih z)) g
  | fn f a ih =>
    intro g ht
    by_cases hf : f = .log
    · subst hf
      unfold Term.sure at ht
      refine (Bool.or_eq_true_iff.1 ht).elim (fun z => ?_) (known _ _)
      have less : (if g = .least then Bound.least else .above).says (a.denote xs - 1) := Term.given_spec (t := .sub a .one) h z
      split_ifs at less with hg
      · subst hg; exact Real.log_nonneg (sub_nonneg.1 less)
      · exact Bound.of_above (Real.log_pos (sub_pos.1 less)) g
    · have e : (f.sure (a.sure hs) g || (Term.fn f a).known hs g) = true := by
        rw [← ht]; cases f <;> first | rfl | exact absurd rfl hf
      exact (Bool.or_eq_true_iff.1 e).elim (fun z => Fun.sure_spec (fun _ => ih) z) (known _ _)

/-- The same under conditions with known truth values. -/
def Given (xs : List ℝ) : List (Bool × Cond) → Prop
  | [] => True
  | c :: cs => c.2.holds xs = c.1 ∧ Given xs cs

theorem surely (xs : List ℝ) (cs : List (Bool × Cond)) (h : Given xs cs) (t : Term) (g : Bound) (ht : t.sure (cs.flatMap fun c => c.2.facts c.1) g = true) :
    g.says (t.denote xs) := by
  refine Term.sure_spec (fun f hf => ?_) ht
  obtain ⟨c, hc, hf⟩ := List.mem_flatMap.1 hf
  have all : ∀ {cs : List (Bool × Cond)}, Given xs cs → ∀ c ∈ cs, c.2.holds xs = c.1 := fun {cs} => by
    induction cs with
    | nil => exact fun _ _ h => absurd h List.not_mem_nil
    | cons c cs ih => exact fun h d hd => (List.mem_cons.1 hd).elim (fun e => e ▸ h.1) (ih h.2 d)
  exact Cond.facts_spec (all h c hc) f hf

/-- A weight that is not negative by its form and its conditions. -/
def Piece.sure (hs : List Fact) : Piece → Bool
  | .term t => t.sure hs .least
  | .mask p f => f.sure (p.facts true ++ hs)
  | .add f g | .mul f g => f.sure hs && g.sure hs

theorem Piece.sure_spec {xs : List ℝ} : ∀ {w : Piece} {hs : List Fact}, w.sure hs = true → (∀ f ∈ hs, Fact.holds xs f) → 0 ≤ w.denote xs
  | .term _, _, h, k => Term.sure_spec k h
  | .mask p f, hs, h, k => by
    show 0 ≤ if p.holds xs = true then f.denote xs else 0
    split
    · rename_i hp
      exact sure_spec (w := f) h fun s hs => (List.mem_append.1 hs).elim (Cond.facts_spec hp s) (k s)
    · exact le_rfl
  | .add f g, _, h, k => add_nonneg (sure_spec (Bool.and_eq_true_iff.1 h).1 k) (sure_spec (Bool.and_eq_true_iff.1 h).2 k)
  | .mul f g, _, h, k => mul_nonneg (sure_spec (Bool.and_eq_true_iff.1 h).1 k) (sure_spec (Bool.and_eq_true_iff.1 h).2 k)

#qsym_check_axioms surely
#qsym_check_axioms Piece.sure_spec
end QSym.RealTerm
