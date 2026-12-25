import QSym.RealTerm
import Mathlib.Data.Real.Pi.Bounds

/-! Signs of polynomials whose atoms have known signs. A sum of products of
nonnegative atoms with nonnegative coefficients is not negative, and positive
if one of the products is. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace QSym.RealTerm
open AlgebraCertificate (Monomial)
variable [Values]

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

/-! Rational bounds of the atoms decide what their signs leave open, as for
the square of `1 - √2`. -/

/-- Atoms that lie between two rational numbers. -/
def Within : List (Option (ℚ × ℚ)) → List ℝ → Prop
  | some b :: bs, x :: xs => ((b.1 : ℝ) ≤ x ∧ x ≤ b.2) ∧ Within bs xs
  | none :: bs, _ :: xs => Within bs xs
  | [], [] => True
  | _, _ => False

def boundsAt : List (Option (ℚ × ℚ)) → ℕ → Option (ℚ × ℚ)
  | [], _ => none
  | b :: _, 0 => b
  | _ :: bs, i+1 => boundsAt bs i

private theorem bounds_at : ∀ (bs : List (Option (ℚ × ℚ))) (xs : List ℝ), Within bs xs → ∀ i b, boundsAt bs i = some b →
    (b.1 : ℝ) ≤ atomAt xs i ∧ atomAt xs i ≤ b.2
  | [], [], _, _, _, e => by simp [boundsAt] at e
  | some _ :: _, _ :: _, h, 0, _, e => by cases e; exact h.1
  | none :: _, _ :: _, _, 0, _, e => by simp [boundsAt] at e
  | some _ :: bs, _ :: xs, h, i+1, b, e => bounds_at bs xs h.2 i b e
  | none :: bs, _ :: xs, h, i+1, b, e => bounds_at bs xs h i b e
  | [], _ :: _, h, _, _, _ => h.elim
  | some _ :: _, [], h, _, _, _ => h.elim
  | none :: _, [], h, _, _, _ => h.elim

/-- The bounds of a variable, which is an atom or the inverse of one. -/
def boundsOf (bs : List (Option (ℚ × ℚ))) (x : ℕ) : ℚ × ℚ := match boundsAt bs (x / 2) with
  | some b => if x % 2 = 0 then b else (b.2⁻¹,b.1⁻¹)
  | none => (0,0)
def boundedOf (bs : List (Option (ℚ × ℚ))) (x : ℕ) : Bool := match boundsAt bs (x / 2) with
  | some b => if x % 2 = 0 then decide (0 ≤ b.1) else decide (0 < b.1)
  | none => false

private theorem bounds_of {bs : List (Option (ℚ × ℚ))} {xs : List ℝ} (h : Within bs xs) (x : ℕ) (hx : boundedOf bs x = true) :
    0 ≤ ((boundsOf bs x).1 : ℝ) ∧ ((boundsOf bs x).1 : ℝ) ≤ variableAt xs x ∧ variableAt xs x ≤ (boundsOf bs x).2 := by
  unfold boundedOf at hx
  unfold boundsOf variableAt
  cases hb : boundsAt bs (x / 2) with
  | none => simp [hb] at hx
  | some c =>
    have b := bounds_at bs xs h (x / 2) c hb
    simp only [hb] at hx ⊢
    split_ifs at hx ⊢ with e
    · exact ⟨Rat.cast_nonneg.2 (of_decide_eq_true hx), b⟩
    · have l : (0 : ℝ) < c.1 := Rat.cast_pos.2 (of_decide_eq_true hx)
      have p := l.trans_le b.1
      push_cast
      exact ⟨inv_nonneg.2 (p.le.trans b.2), inv_anti₀ p b.2, inv_anti₀ l b.1⟩

def Monomial.least (bs : List (Option (ℚ × ℚ))) : Monomial → ℚ
  | [] => 1
  | (x, k) :: m => (boundsOf bs x).1 ^ k * Monomial.least bs m
def Monomial.greatest (bs : List (Option (ℚ × ℚ))) : Monomial → ℚ
  | [] => 1
  | (x, k) :: m => (boundsOf bs x).2 ^ k * Monomial.greatest bs m

private theorem monomial_within {bs : List (Option (ℚ × ℚ))} {xs : List ℝ} (h : Within bs xs) : ∀ m : Monomial,
    m.all (fun p => boundedOf bs p.1) = true →
    0 ≤ (Monomial.least bs m : ℝ) ∧ (Monomial.least bs m : ℝ) ≤ monomialValue (variableAt xs) m ∧
      monomialValue (variableAt xs) m ≤ Monomial.greatest bs m
  | [], _ => by simp [Monomial.least, Monomial.greatest, monomialValue]
  | (x, k) :: m, hm => by
    rw [List.all_cons, Bool.and_eq_true] at hm
    obtain ⟨b0, b1, b2⟩ := bounds_of h x hm.1
    obtain ⟨m0, m1, m2⟩ := monomial_within h m hm.2
    simp only [Monomial.least, Monomial.greatest, Rat.cast_mul, Rat.cast_pow]
    have v0 := pow_nonneg (b0.trans b1) k
    exact ⟨mul_nonneg (pow_nonneg b0 k) m0, mul_le_mul (pow_le_pow_left₀ b0 b1 k) m1 m0 v0,
      mul_le_mul (pow_le_pow_left₀ (b0.trans b1) b2 k) m2 (m0.trans m1) (v0.trans (pow_le_pow_left₀ (b0.trans b1) b2 k))⟩

/-- What a sum of products is at least. -/
def Poly.least (bs : List (Option (ℚ × ℚ))) : Poly → ℚ
  | [] => 0
  | (m, c) :: p => c * (if 0 ≤ c then Monomial.least bs m else Monomial.greatest bs m) + Poly.least bs p

private theorem poly_least {bs : List (Option (ℚ × ℚ))} {xs : List ℝ} (h : Within bs xs) : ∀ p : Poly,
    p.all (fun t => t.1.all fun p => boundedOf bs p.1) = true → (Poly.least bs p : ℝ) ≤ value (variableAt xs) p
  | [], _ => by simp [Poly.least, value]
  | (m, c) :: p, hp => by
    rw [List.all_cons, Bool.and_eq_true] at hp
    obtain ⟨_, m1, m2⟩ := monomial_within h m hp.1
    simp only [Poly.least, Rat.cast_add, Rat.cast_mul]
    refine add_le_add ?_ (poly_least h p hp.2)
    split_ifs with hc
    · exact mul_le_mul_of_nonneg_left m1 (Rat.cast_nonneg.2 hc)
    · exact mul_le_mul_of_nonpos_left m2 (Rat.cast_nonpos.2 (not_le.1 hc).le)

def Poly.above (bs : List (Option (ℚ × ℚ))) (p : Poly) : Bool :=
  p.all (fun t => t.1.all fun p => boundedOf bs p.1) && decide (0 < Poly.least bs p)

theorem bounded (xs : List ℝ) (bs : List (Option (ℚ × ℚ))) (h : Within bs xs) (s t : Term) (hp : s.gap (Poly.above bs) t = true) :
    s.denote xs < t.denote xs := by
  obtain ⟨p, e, hp⟩ := gap_value xs hp
  rw [Poly.above, Bool.and_eq_true] at hp
  exact sub_pos.1 (e ▸ (Rat.cast_pos.2 (of_decide_eq_true hp.2)).trans_le (poly_least h p hp.1))

/-- The bounds of a root. -/
theorem root_within (q r l h : ℚ) (e : (decide (0 ≤ h) && (decide (l * l ≤ q) && decide (r ≤ h * h))) = true) {x : ℝ}
    (hq : (q : ℝ) ≤ x) (hr : x ≤ r) : (l : ℝ) ≤ Real.sqrt x ∧ Real.sqrt x ≤ h := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at e
  have hl : (l : ℝ) ^ 2 ≤ q := by rw [sq]; exact_mod_cast e.2.1
  have hh : (r : ℝ) ≤ (h : ℝ) ^ 2 := by rw [sq]; exact_mod_cast e.2.2
  exact ⟨(le_abs_self _).trans (Real.abs_le_sqrt (hl.trans hq)), Real.sqrt_le_iff.2 ⟨Rat.cast_nonneg.2 e.1, hr.trans hh⟩⟩

/-- The bounds of π, to twenty decimal places. -/
theorem pi_within (l h : ℚ) (e : (decide (l ≤ 314159265358979323846 / 100000000000000000000) &&
    decide (314159265358979323847 / 100000000000000000000 ≤ h)) = true) : (l : ℝ) ≤ Real.pi ∧ Real.pi ≤ h := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at e
  have hl : (l : ℝ) ≤ ((314159265358979323846 / 100000000000000000000 : ℚ) : ℝ) := Rat.cast_le.2 e.1
  have hh : ((314159265358979323847 / 100000000000000000000 : ℚ) : ℝ) ≤ h := Rat.cast_le.2 e.2
  have a := Real.pi_gt_d20
  have b := Real.pi_lt_d20
  push_cast at hl hh
  constructor <;> linarith

#qsym_check_axioms ordered
#qsym_check_axioms apart
#qsym_check_axioms bounded
#qsym_check_axioms root_within
#qsym_check_axioms pi_within
end QSym.RealTerm
