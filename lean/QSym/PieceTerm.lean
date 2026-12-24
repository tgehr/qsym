import QSym.RealTerm

/-! Functions of a real variable that are given piece by piece, as data. The
conditions compare expressions that are affine in the variable, with rational
coefficients. Between the numbers where they change, each condition is true or
false, so that two such functions are equal if their polynomials are on every
one of finitely many cells. -/
noncomputable section
namespace QSym.RealTerm
open AlgebraCertificate (Monomial)

inductive Cond where
  | truth (b : Bool)
  | le (a b : Term)
  | lt (a b : Term)
  | not (p : Cond)
  | and (p q : Cond)
  | or (p q : Cond)

def Cond.holds (xs : List ℝ) : Cond → Bool
  | truth b => b
  | le a b => decide (a.denote xs ≤ b.denote xs)
  | lt a b => decide (a.denote xs < b.denote xs)
  | not p => !p.holds xs
  | and p q => p.holds xs && q.holds xs
  | or p q => p.holds xs || q.holds xs

/-- An expression, sums and products, and what is zero unless a condition holds. -/
inductive Piece where
  | term (t : Term)
  | mask (p : Cond) (f : Piece)
  | add (f g : Piece)
  | mul (f g : Piece)

def Piece.denote (xs : List ℝ) : Piece → ℝ
  | term t => t.denote xs
  | mask p f => if p.holds xs then f.denote xs else 0
  | add f g => f.denote xs + g.denote xs
  | mul f g => f.denote xs * g.denote xs

/-! Cells of the line. -/

inductive Cell where
  | all
  | below (u : ℚ)
  | point (c : ℚ)
  | between (l u : ℚ)
  | above (l : ℚ)

def Cell.has : Cell → ℝ → Prop
  | all, _ => True
  | below u, x => x < u
  | point c, x => x = c
  | between l u, x => l < x ∧ x < u
  | above l, x => l < x

/-- The cells behind a number, at the ascending numbers that follow it. -/
def cellsAbove (l : ℚ) : List ℚ → List Cell
  | [] => [.above l]
  | u :: us => .between l u :: .point u :: cellsAbove u us

def cells : List ℚ → List Cell
  | [] => [.all]
  | c :: cs => .below c :: .point c :: cellsAbove c cs

private theorem covered_above : ∀ (cs : List ℚ) (l : ℚ) (x : ℝ), (l : ℝ) < x → ∃ c ∈ cellsAbove l cs, c.has x
  | [], _, _, h => ⟨_, List.mem_singleton.2 rfl, h⟩
  | u :: us, l, x, h => by
    rcases lt_trichotomy x (u : ℝ) with hu | hu | hu
    · exact ⟨.between l u, by simp [cellsAbove], h, hu⟩
    · exact ⟨.point u, by simp [cellsAbove], hu⟩
    · obtain ⟨c, hc, hx⟩ := covered_above us u x hu
      exact ⟨c, by simp [cellsAbove, hc], hx⟩

theorem covered (cs : List ℚ) (x : ℝ) : ∃ c ∈ cells cs, c.has x := by
  cases cs with
  | nil => exact ⟨.all, by simp [cells], trivial⟩
  | cons u us =>
    rcases lt_trichotomy x (u : ℝ) with hu | hu | hu
    · exact ⟨.below u, by simp [cells], hu⟩
    · exact ⟨.point u, by simp [cells], hu⟩
    · obtain ⟨c, hc, hx⟩ := covered_above us u x hu
      exact ⟨c, by simp [cells, hc], hx⟩

/-! The sign of `a * x + b` on a cell. -/

def Cell.nonneg (a b : ℚ) : Cell → Bool
  | all => decide (a = 0 ∧ 0 ≤ b)
  | below u => decide (a ≤ 0 ∧ 0 ≤ a * u + b)
  | point c => decide (0 ≤ a * c + b)
  | between l u => decide (0 ≤ a * l + b ∧ 0 ≤ a * u + b)
  | above l => decide (0 ≤ a ∧ 0 ≤ a * l + b)

def Cell.pos (a b : ℚ) : Cell → Bool
  | all => decide (a = 0 ∧ 0 < b)
  | below u => decide (a ≤ 0 ∧ 0 ≤ a * u + b ∧ (a < 0 ∨ 0 < a * u + b))
  | point c => decide (0 < a * c + b)
  | between l u => decide (0 ≤ a * l + b ∧ 0 ≤ a * u + b ∧ (0 < a * l + b ∨ 0 < a * u + b))
  | above l => decide (0 ≤ a ∧ 0 ≤ a * l + b ∧ (0 < a ∨ 0 < a * l + b))

theorem Cell.nonneg_value {c : Cell} {a b : ℚ} (h : c.nonneg a b = true) {x : ℝ} (hx : c.has x) : 0 ≤ (a : ℝ) * x + b := by
  cases c with
  | all =>
    obtain ⟨rfl, h'⟩ := of_decide_eq_true h
    have : (0 : ℝ) ≤ b := by exact_mod_cast h'
    simpa using this
  | below u =>
    obtain ⟨h1, h2⟩ := of_decide_eq_true h
    have h1 : (a : ℝ) ≤ 0 := by exact_mod_cast h1
    have h2 : (0 : ℝ) ≤ a * u + b := by exact_mod_cast h2
    have hx : x < u := hx
    nlinarith
  | point c =>
    have h : (0 : ℝ) ≤ a * c + b := by exact_mod_cast of_decide_eq_true h
    have hx : x = c := hx
    rwa [hx]
  | between l u =>
    obtain ⟨h1, h2⟩ := of_decide_eq_true h
    have h1 : (0 : ℝ) ≤ a * l + b := by exact_mod_cast h1
    have h2 : (0 : ℝ) ≤ a * u + b := by exact_mod_cast h2
    obtain ⟨hl, hu⟩ : (l : ℝ) < x ∧ x < u := hx
    rcases le_total 0 (a : ℝ) with ha | ha <;> nlinarith
  | above l =>
    obtain ⟨h1, h2⟩ := of_decide_eq_true h
    have h1 : (0 : ℝ) ≤ a := by exact_mod_cast h1
    have h2 : (0 : ℝ) ≤ a * l + b := by exact_mod_cast h2
    have hx : (l : ℝ) < x := hx
    nlinarith

theorem Cell.pos_value {c : Cell} {a b : ℚ} (h : c.pos a b = true) {x : ℝ} (hx : c.has x) : 0 < (a : ℝ) * x + b := by
  cases c with
  | all =>
    obtain ⟨rfl, h'⟩ := of_decide_eq_true h
    have : (0 : ℝ) < b := by exact_mod_cast h'
    simpa using this
  | below u =>
    obtain ⟨h1, h2, h3⟩ := of_decide_eq_true h
    have h1 : (a : ℝ) ≤ 0 := by exact_mod_cast h1
    have h2 : (0 : ℝ) ≤ a * u + b := by exact_mod_cast h2
    have hx : x < u := hx
    rcases h3 with h3 | h3
    · have h3 : (a : ℝ) < 0 := by exact_mod_cast h3
      nlinarith
    · have h3 : (0 : ℝ) < a * u + b := by exact_mod_cast h3
      nlinarith
  | point c =>
    have h : (0 : ℝ) < a * c + b := by exact_mod_cast of_decide_eq_true h
    have hx : x = c := hx
    rwa [hx]
  | between l u =>
    obtain ⟨h1, h2, h3⟩ := of_decide_eq_true h
    have h1 : (0 : ℝ) ≤ a * l + b := by exact_mod_cast h1
    have h2 : (0 : ℝ) ≤ a * u + b := by exact_mod_cast h2
    obtain ⟨hl, hu⟩ : (l : ℝ) < x ∧ x < u := hx
    have w : 0 < (u : ℝ) - l := by linarith
    have e : ((u : ℝ) - l) * (a * x + b) = (u - x) * (a * l + b) + (x - l) * (a * u + b) := by ring
    have p : 0 < ((u : ℝ) - l) * (a * x + b) := by
      rw [e]
      rcases h3 with h3 | h3
      · have h3 : (0 : ℝ) < a * l + b := by exact_mod_cast h3
        exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) h3) (mul_nonneg (by linarith) h2)
      · have h3 : (0 : ℝ) < a * u + b := by exact_mod_cast h3
        exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) h1) (mul_pos (by linarith) h3)
    exact (mul_pos_iff_of_pos_left w).1 p
  | above l =>
    obtain ⟨h1, h2, h3⟩ := of_decide_eq_true h
    have h1 : (0 : ℝ) ≤ a := by exact_mod_cast h1
    have h2 : (0 : ℝ) ≤ a * l + b := by exact_mod_cast h2
    have hx : (l : ℝ) < x := hx
    rcases h3 with h3 | h3
    · have h3 : (0 : ℝ) < a := by exact_mod_cast h3
      nlinarith
    · have h3 : (0 : ℝ) < a * l + b := by exact_mod_cast h3
      nlinarith

/-- The coefficients of a polynomial that is affine in the atom `k`. -/
def affine (k : ℕ) : Poly → Option (ℚ × ℚ)
  | [] => some (0, 0)
  | (m, c) :: p => (affine k p).bind fun (a, b) =>
    if m = [] then some (a, b + c) else if m = [(2 * k, 1)] then some (a + c, b) else none

theorem affine_value (xs : List ℝ) (k : ℕ) : ∀ {p : Poly} {a b : ℚ}, affine k p = some (a, b) →
    value (variableAt xs) p = a * atomAt xs k + b
  | [], a, b, h => by cases h; simp [value]
  | (m, c) :: p, a, b, h => by
    obtain ⟨⟨a', b'⟩, hp, h⟩ := Option.bind_eq_some_iff.1 h
    have ih := affine_value xs k hp
    simp only at h
    split_ifs at h with h1 h2
    · cases h; subst h1; rw [value, ih]; simp only [monomialValue]; push_cast; ring
    · cases h; subst h2
      have e : variableAt xs (2 * k) = atomAt xs k := by simp [variableAt]
      rw [value, ih]; simp only [monomialValue, e]; push_cast; ring

/-- The truth of a condition on a cell of the atom `k`. -/
def Cond.on (k : ℕ) (c : Cell) : Cond → Option Bool
  | truth b => some b
  | le s t => ((Term.sub t s).poly.bind (affine k)).bind fun (a, b) =>
    if c.nonneg a b then some true else if c.pos (-a) (-b) then some false else none
  | lt s t => ((Term.sub t s).poly.bind (affine k)).bind fun (a, b) =>
    if c.pos a b then some true else if c.nonneg (-a) (-b) then some false else none
  | not p => (p.on k c).map Bool.not
  | and p q => match p.on k c, q.on k c with
    | some false, _ => some false
    | _, some false => some false
    | some true, r => r
    | _, _ => none
  | or p q => match p.on k c, q.on k c with
    | some true, _ => some true
    | _, some true => some true
    | some false, r => r
    | _, _ => none

private theorem difference (xs : List ℝ) (k : ℕ) {s t : Term} {a b : ℚ} (h : (Term.sub t s).poly.bind (affine k) = some (a, b)) :
    t.denote xs - s.denote xs = a * atomAt xs k + b := by
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.1 h
  exact (poly_value xs _ hp).trans (affine_value xs k h)

theorem Cond.on_value (xs : List ℝ) (k : ℕ) {c : Cell} (hx : c.has (atomAt xs k)) : ∀ {p : Cond} {b : Bool},
    p.on k c = some b → p.holds xs = b
  | truth _, _, h => by cases h; rfl
  | le s t, r, h => by
    obtain ⟨⟨a, b⟩, hp, h⟩ := Option.bind_eq_some_iff.1 h
    have e := difference xs k hp
    simp only at h
    split_ifs at h with h1 h2
    · cases h; exact decide_eq_true (by linarith [Cell.nonneg_value h1 hx])
    · cases h
      have := Cell.pos_value h2 hx
      push_cast at this
      exact decide_eq_false (by linarith)
  | lt s t, r, h => by
    obtain ⟨⟨a, b⟩, hp, h⟩ := Option.bind_eq_some_iff.1 h
    have e := difference xs k hp
    simp only at h
    split_ifs at h with h1 h2
    · cases h; exact decide_eq_true (by linarith [Cell.pos_value h1 hx])
    · cases h
      have := Cell.nonneg_value h2 hx
      push_cast at this
      exact decide_eq_false (by linarith)
  | not p, r, h => by
    obtain ⟨b, hp, rfl⟩ := Option.map_eq_some_iff.1 h
    exact congrArg Bool.not (on_value xs k hx hp)
  | and p q, r, h => by
    unfold on at h
    show (p.holds xs && q.holds xs) = r
    cases hp : p.on k c with
    | none =>
      cases hq : q.on k c with
      | none => simp [hp, hq] at h
      | some b => cases b <;> simp [hp, hq] at h; rw [on_value xs k hx hq, Bool.and_false]; exact h.symm
    | some a =>
      rw [on_value xs k hx hp]
      cases a with
      | false => simp [hp] at h; simp [← h]
      | true =>
        cases hq : q.on k c with
        | none => simp [hp, hq] at h
        | some b => rw [on_value xs k hx hq]; cases b <;> simp [hp, hq] at h <;> simp [← h]
  | or p q, r, h => by
    unfold on at h
    show (p.holds xs || q.holds xs) = r
    cases hp : p.on k c with
    | none =>
      cases hq : q.on k c with
      | none => simp [hp, hq] at h
      | some b => cases b <;> simp [hp, hq] at h; rw [on_value xs k hx hq, Bool.or_true]; exact h.symm
    | some a =>
      rw [on_value xs k hx hp]
      cases a with
      | true => simp [hp] at h; simp [← h]
      | false =>
        cases hq : q.on k c with
        | none => simp [hp, hq] at h
        | some b => rw [on_value xs k hx hq]; cases b <;> simp [hp, hq] at h <;> simp [← h]

/-! The polynomials on a cell. -/

/-- A power of the variable `x` at the number `c`, where `x` is the atom `k` or its inverse. -/
def pointFactor (k : ℕ) (c : ℚ) : Monomial → ℚ × Monomial
  | [] => (1, [])
  | (x, e) :: m =>
    let r := pointFactor k c m
    if x = 2 * k then (c ^ e * r.1, r.2) else if x = 2 * k + 1 then ((c⁻¹) ^ e * r.1, r.2) else (r.1, (x, e) :: r.2)

def atPoint (k : ℕ) (c : ℚ) : Poly → Poly
  | [] => []
  | (m, d) :: p => insert (pointFactor k c m).2 (d * (pointFactor k c m).1) (atPoint k c p)

private theorem pointFactor_value (xs : List ℝ) (k : ℕ) (c : ℚ) (h : atomAt xs k = c) (m : Monomial) :
    ((pointFactor k c m).1 : ℝ) * monomialValue (variableAt xs) (pointFactor k c m).2 = monomialValue (variableAt xs) m := by
  induction m with
  | nil => simp [pointFactor, monomialValue]
  | cons z m ih =>
    obtain ⟨x, e⟩ := z
    simp only [pointFactor]
    split_ifs with h1 h2
    · have v : variableAt xs x = c := by rw [h1]; simp [variableAt, h]
      rw [monomialValue, v, ← ih]; push_cast; ring
    · have v : variableAt xs x = (c : ℝ)⁻¹ := by
        rw [h2]; unfold variableAt; rw [if_neg (by omega), show (2 * k + 1) / 2 = k by omega, h]
      rw [monomialValue, v, ← ih]; push_cast; ring
    · simp only [monomialValue, ← ih]; ring

private theorem atPoint_value (xs : List ℝ) (k : ℕ) (c : ℚ) (h : atomAt xs k = c) (p : Poly) :
    value (variableAt xs) (atPoint k c p) = value (variableAt xs) p := by
  induction p with
  | nil => rfl
  | cons z p ih =>
    obtain ⟨m, d⟩ := z
    rw [atPoint, insert_value, ih, value, ← pointFactor_value xs k c h m]; push_cast; ring

def Cell.simplify (k : ℕ) (p : Poly) : Cell → Poly
  | point c => atPoint k c p
  | _ => p

private theorem simplify_value (xs : List ℝ) (k : ℕ) (p : Poly) {c : Cell} (hx : c.has (atomAt xs k)) :
    value (variableAt xs) (c.simplify k p) = value (variableAt xs) p := by
  cases c with
  | point c => exact atPoint_value xs k c hx p
  | _ => rfl

def Piece.on (k : ℕ) (c : Cell) : Piece → Option Poly
  | term t => t.poly.map (c.simplify k)
  | mask p f => match p.on k c with
    | some true => f.on k c
    | some false => some []
    | none => none
  | add f g => (f.on k c).bind fun p => (g.on k c).map (RealTerm.add p)
  | mul f g => (f.on k c).bind fun p => (g.on k c).map (RealTerm.mul p)

theorem Piece.on_value (xs : List ℝ) (k : ℕ) {c : Cell} (hx : c.has (atomAt xs k)) : ∀ {f : Piece} {p : Poly},
    f.on k c = some p → f.denote xs = value (variableAt xs) p
  | term t, p, h => by
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [simplify_value xs k q hx]; exact poly_value xs t hq
  | mask q f, p, h => by
    unfold on at h
    unfold denote
    split at h
    · rename_i e; rw [Cond.on_value xs k hx e, if_pos rfl]; exact on_value xs k hx h
    · rename_i e; rw [Cond.on_value xs k hx e, if_neg Bool.false_ne_true]; cases h; rfl
    · cases h
  | add f g, p, h => by
    obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [denote, on_value xs k hx hq, on_value xs k hx hr, add_value]
  | mul f g, p, h => by
    obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [denote, on_value xs k hx hq, on_value xs k hx hr, mul_value]

/-- The same polynomials on every cell. -/
def Piece.same (k : ℕ) (cs : List ℚ) (f g : Piece) : Bool :=
  (cells cs).all fun c => match f.on k c, g.on k c with
    | some p, some q => decide (p = q)
    | _, _ => false

/-- Functions of the atom `k` that are equal piece by piece. The conditions
change at the numbers `cs`, which ascend. -/
theorem Piece.equal (xs : List ℝ) (k : ℕ) (cs : List ℚ) (f g : Piece) (h : f.same k cs g = true) : f.denote xs = g.denote xs := by
  obtain ⟨c, hc, hx⟩ := covered cs (atomAt xs k)
  have h := List.all_eq_true.1 h c hc
  cases hf : f.on k c with
  | none => simp [hf] at h
  | some p =>
    cases hg : g.on k c with
    | none => simp [hf, hg] at h
    | some q =>
      simp only [hf, hg, decide_eq_true_eq] at h
      rw [on_value xs k hx hf, on_value xs k hx hg, h]

#qsym_check_axioms Piece.equal
end QSym.RealTerm
