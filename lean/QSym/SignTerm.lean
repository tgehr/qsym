import QSym.RealTerm

/-! Signs of polynomials whose atoms have known signs. A sum of products of
nonnegative atoms with nonnegative coefficients is not negative, and positive
if one of the products is. -/
noncomputable section
namespace QSym.RealTerm
open AlgebraCertificate (Monomial)

inductive Sign where
  | free
  | nonneg
  | pos

/-- What is known of the atoms. -/
def Signs : List Sign → List ℝ → Prop
  | .pos :: ss, x :: xs => 0 < x ∧ Signs ss xs
  | .nonneg :: ss, x :: xs => 0 ≤ x ∧ Signs ss xs
  | .free :: ss, _ :: xs => Signs ss xs
  | _, _ => True

/-- The sign of an atom of a list of length `n`. Behind its end there is zero. -/
def signAt : List Sign → ℕ → ℕ → Sign
  | _, 0, _ => .nonneg
  | [], _+1, _ => .free
  | s :: _, _+1, 0 => s
  | _ :: ss, n+1, i+1 => signAt ss n i

private theorem sign_at : ∀ (ss : List Sign) (xs : List ℝ) (i : ℕ), Signs ss xs →
    (signAt ss xs.length i = .nonneg → 0 ≤ atomAt xs i) ∧ (signAt ss xs.length i = .pos → 0 < atomAt xs i)
  | ss, [], i, _ => by cases ss <;> simp [signAt, atomAt]
  | [], _ :: _, _, _ => by simp [signAt]
  | .pos :: _, _ :: _, 0, h => ⟨fun h => by simp [signAt] at h, fun _ => h.1⟩
  | .nonneg :: _, _ :: _, 0, h => ⟨fun _ => h.1, fun h => by simp [signAt] at h⟩
  | .free :: _, _ :: _, 0, _ => by simp [signAt]
  | .pos :: ss, _ :: xs, i+1, h => sign_at ss xs i h.2
  | .nonneg :: ss, _ :: xs, i+1, h => sign_at ss xs i h.2
  | .free :: ss, _ :: xs, i+1, h => sign_at ss xs i h

def powerNonneg (ss : List Sign) (n : ℕ) (p : ℕ × ℕ) : Bool :=
  p.2 % 2 == 0 || match signAt ss n (p.1 / 2) with | .free => false | _ => true
def powerPos (ss : List Sign) (n : ℕ) (p : ℕ × ℕ) : Bool := match signAt ss n (p.1 / 2) with | .pos => true | _ => false

private theorem variable_nonneg {xs : List ℝ} {x : ℕ} (h : 0 ≤ atomAt xs (x / 2)) : 0 ≤ variableAt xs x := by
  unfold variableAt; split_ifs
  · exact h
  · exact inv_nonneg.2 h
private theorem variable_pos {xs : List ℝ} {x : ℕ} (h : 0 < atomAt xs (x / 2)) : 0 < variableAt xs x := by
  unfold variableAt; split_ifs
  · exact h
  · exact inv_pos.2 h

private theorem monomial_nonneg {ss : List Sign} {xs : List ℝ} (hx : Signs ss xs) : ∀ m : Monomial,
    m.all (powerNonneg ss xs.length) = true → 0 ≤ monomialValue (variableAt xs) m
  | [], _ => zero_le_one
  | (x, k) :: m, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    refine mul_nonneg ?_ (monomial_nonneg hx m h.2)
    have h := h.1
    simp only [powerNonneg, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact (Nat.even_iff.2 h).pow_nonneg _
    · have s := sign_at ss xs (x / 2) hx
      cases e : signAt ss xs.length (x / 2) with
      | free => simp [e] at h
      | nonneg => exact pow_nonneg (variable_nonneg (s.1 e)) _
      | pos => exact pow_nonneg (variable_nonneg (s.2 e).le) _

private theorem monomial_pos {ss : List Sign} {xs : List ℝ} (hx : Signs ss xs) : ∀ m : Monomial,
    m.all (powerPos ss xs.length) = true → 0 < monomialValue (variableAt xs) m
  | [], _ => zero_lt_one
  | (x, k) :: m, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    refine mul_pos ?_ (monomial_pos hx m h.2)
    have h := h.1
    have s := sign_at ss xs (x / 2) hx
    cases e : signAt ss xs.length (x / 2) with
    | free => simp [powerPos, e] at h
    | nonneg => simp [powerPos, e] at h
    | pos => exact pow_pos (variable_pos (s.2 e)) _

def Poly.nonneg (ss : List Sign) (n : ℕ) (p : Poly) : Bool := p.all fun t => decide (0 ≤ t.2) && t.1.all (powerNonneg ss n)
def Poly.pos (ss : List Sign) (n : ℕ) (p : Poly) : Bool := Poly.nonneg ss n p && p.any fun t => decide (0 < t.2) && t.1.all (powerPos ss n)

private theorem poly_nonneg {ss : List Sign} {xs : List ℝ} (hx : Signs ss xs) : ∀ p : Poly,
    Poly.nonneg ss xs.length p = true → 0 ≤ value (variableAt xs) p
  | [], _ => le_rfl
  | (m, c) :: p, h => by
    simp only [Poly.nonneg, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have hc : (0 : ℝ) ≤ c := by exact_mod_cast h.1.1
    exact add_nonneg (mul_nonneg hc (monomial_nonneg hx m h.1.2)) (poly_nonneg hx p h.2)

private theorem poly_pos {ss : List Sign} {xs : List ℝ} (hx : Signs ss xs) : ∀ p : Poly, Poly.nonneg ss xs.length p = true →
    (p.any fun t => decide (0 < t.2) && t.1.all (powerPos ss xs.length)) = true → 0 < value (variableAt xs) p
  | [], _, h => by simp at h
  | (m, c) :: p, h, h1 => by
    simp only [Poly.nonneg, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.any_cons, Bool.or_eq_true] at h1
    have hc : (0 : ℝ) ≤ c := by exact_mod_cast h.1.1
    rcases h1 with h1 | h1
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      have hc : (0 : ℝ) < c := by exact_mod_cast h1.1
      exact add_pos_of_pos_of_nonneg (mul_pos hc (monomial_pos hx m h1.2)) (poly_nonneg hx p h.2)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hc (monomial_nonneg hx m h.1.2)) (poly_pos hx p h.2 h1)

/-- The difference of two expressions has a test. -/
def Term.gap (r : Poly → Bool) (s t : Term) : Bool := match (Term.sub t s).poly with | some p => r p | none => false

private theorem gap_value (xs : List ℝ) {r : Poly → Bool} {s t : Term} (h : s.gap r t = true) :
    ∃ p, t.denote xs - s.denote xs = value (variableAt xs) p ∧ r p = true := by
  unfold Term.gap at h
  cases hp : (Term.sub t s).poly with
  | none => simp [hp] at h
  | some p => exact ⟨p, poly_value xs _ hp, by simpa [hp] using h⟩

theorem ordered (xs : List ℝ) (ss : List Sign) (hx : Signs ss xs) (s t : Term) (h : s.gap (Poly.nonneg ss xs.length) t = true) :
    s.denote xs ≤ t.denote xs := by
  obtain ⟨p, e, h⟩ := gap_value xs h
  exact sub_nonneg.1 (e ▸ poly_nonneg hx p h)

theorem apart (xs : List ℝ) (ss : List Sign) (hx : Signs ss xs) (s t : Term) (h : s.gap (Poly.pos ss xs.length) t = true) :
    s.denote xs < t.denote xs := by
  obtain ⟨p, e, h⟩ := gap_value xs h
  rw [Poly.pos, Bool.and_eq_true] at h
  exact sub_pos.1 (e ▸ poly_pos hx p h.1 h.2)

#qsym_check_axioms ordered
#qsym_check_axioms apart
end QSym.RealTerm
