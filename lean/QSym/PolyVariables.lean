import QSym.PieceTerm

/-! Polynomials in the variables of a program that draws numbers. The variable
that was drawn last stands in front of the others. -/
noncomputable section
namespace QSym.RealTerm
open AlgebraCertificate (Monomial)

/-! Polynomials in the variables of a program, of which the innermost one is
the first. Its powers have the variable `0`, and its inverse the variable `1`. -/

abbrev eval (xs : List ℝ) (p : Poly) : ℝ := value (variableAt xs) p

theorem variable_behind (z : ℝ) (xs : List ℝ) (x : ℕ) : variableAt (z :: xs) (x + 2) = variableAt xs x := by
  unfold variableAt
  rw [Nat.add_mod_right, Nat.add_div_right x (by decide)]; rfl

/-- A product over the outer variables alone. -/
def lowerMonomial : Monomial → Option Monomial
  | [] => some []
  | (x, k) :: m => if x < 2 then none else (lowerMonomial m).map ((x - 2, k) :: ·)

theorem lowerMonomial_value (z : ℝ) (xs : List ℝ) : ∀ {m n : Monomial}, lowerMonomial m = some n →
    monomialValue (variableAt (z :: xs)) m = monomialValue (variableAt xs) n
  | [], _, h => by cases h; rfl
  | (x, k) :: m, _, h => by
    unfold lowerMonomial at h
    split_ifs at h with hx
    obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.1 h
    show variableAt _ x ^ k * _ = variableAt _ (x - 2) ^ k * _
    rw [lowerMonomial_value z xs hn, ← variable_behind z xs (x - 2), Nat.sub_add_cancel (not_lt.1 hx)]

def lower : Poly → Option Poly
  | [] => some []
  | (m, c) :: p => (lowerMonomial m).bind fun n => (lower p).map ((n, c) :: ·)

theorem lower_value (z : ℝ) (xs : List ℝ) : ∀ {p q : Poly}, lower p = some q → eval (z :: xs) p = eval xs q
  | [], _, h => by cases h; rfl
  | (m, c) :: p, _, h => by
    obtain ⟨n, hn, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
    show (c : ℝ) * _ + eval _ p = (c : ℝ) * _ + eval _ q
    rw [lowerMonomial_value z xs hn, lower_value z xs hq]

/-- The same with one more variable behind the innermost one. -/
def raise (p : Poly) : Poly := p.map fun t => (t.1.map fun x => (if x.1 < 2 then x.1 else x.1 + 2, x.2), t.2)

theorem raise_value (z y : ℝ) (xs : List ℝ) (p : Poly) : eval (z :: y :: xs) (raise p) = eval (z :: xs) p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    obtain ⟨m, c⟩ := t
    show (c : ℝ) * _ + eval _ (raise p) = (c : ℝ) * _ + eval _ p
    rw [ih]
    congr 2
    clear ih
    induction m with
    | nil => rfl
    | cons x m ih =>
      obtain ⟨x, k⟩ := x
      show variableAt _ _ ^ k * _ = variableAt _ x ^ k * _
      rw [ih]
      congr 2
      dsimp only
      split_ifs with hx
      · have : x = 0 ∨ x = 1 := by omega
        rcases this with rfl | rfl <;> rfl
      · obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 hx)
        rw [show x + 2 + 2 = (x + 2) + 2 from rfl, variable_behind, variable_behind, variable_behind]

/-- The power of the innermost variable, and what stands behind it. -/
def order : Monomial → ℕ × Monomial
  | [] => (0, [])
  | (x, k) :: m => if x = 0 then (k, m) else (0, (x, k) :: m)

theorem order_value (z : ℝ) (xs : List ℝ) (m : Monomial) :
    monomialValue (variableAt (z :: xs)) m = z ^ (order m).1 * monomialValue (variableAt (z :: xs)) (order m).2 := by
  cases m with
  | nil => exact (one_mul _).symm
  | cons x m =>
    obtain ⟨x, k⟩ := x
    by_cases hx : x = 0
    · subst hx; rfl
    · rw [show order ((x, k) :: m) = (0, (x, k) :: m) from if_neg hx]; exact (one_mul _).symm

/-- The coefficients of the square of the innermost variable, of the variable
itself, and the rest. -/
def quadratic : Poly → Option (Poly × Poly × Poly)
  | [] => some ([], [], [])
  | (m, c) :: p => (quadratic p).bind fun q => (lowerMonomial (order m).2).bind fun n =>
      if (order m).1 = 0 then some (q.1, q.2.1, (n, c) :: q.2.2)
      else if (order m).1 = 1 then some (q.1, (n, c) :: q.2.1, q.2.2)
      else if (order m).1 = 2 then some ((n, c) :: q.1, q.2.1, q.2.2)
      else none

theorem quadratic_value (z : ℝ) (xs : List ℝ) : ∀ {p : Poly} {q : Poly × Poly × Poly}, quadratic p = some q →
    eval (z :: xs) p = eval xs q.1 * z ^ 2 + eval xs q.2.1 * z + eval xs q.2.2
  | [], _, h => by cases h; simp [eval, value]
  | (m, c) :: p, _, h => by
    obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨n, hn, h⟩ := Option.bind_eq_some_iff.1 h
    have ih := quadratic_value z xs hq
    have e : eval (z :: xs) ((m, c) :: p) = c * (z ^ (order m).1 * monomialValue (variableAt xs) n) + eval (z :: xs) p := by
      show (c : ℝ) * _ + _ = _
      rw [order_value, lowerMonomial_value z xs hn]
    rw [e, ih]
    split_ifs at h with h0 h1 h2 <;> cases h
    · rw [h0]; show _ = _ + ((c : ℝ) * _ + _); ring
    · rw [h1]; show _ = _ + ((c : ℝ) * _ + _) * z + _; ring
    · rw [h2]; show _ = ((c : ℝ) * _ + _) * z ^ 2 + _ + _; ring

/-- The innermost variable replaced by an expression in the outer ones. -/
def plug (t : Poly) : Poly → Option Poly
  | [] => some []
  | (m, c) :: p => (plug t p).bind fun q => (lowerMonomial (order m).2).map fun n =>
      if (order m).1 = 0 then insert n c q else add (scaled n c (power t (order m).1)) q

theorem plug_value (t : Poly) (xs : List ℝ) : ∀ {p q : Poly}, plug t p = some q → eval (eval xs t :: xs) p = eval xs q
  | [], _, h => by cases h; rfl
  | (m, c) :: p, _, h => by
    obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.1 h
    show (c : ℝ) * _ + eval _ p = _
    rw [plug_value t xs hq, order_value, lowerMonomial_value _ xs hn]
    split_ifs with h0
    · rw [h0, pow_zero, one_mul]; exact (insert_value _ n c q).symm
    · show _ = value _ (add _ _)
      rw [add_value, scaled_value, power_value]; ring

/-- The slope in the innermost variable, and the rest. -/
def split (c : Poly) : Option (Poly × Poly) := (quadratic c).bind fun C => if C.1.isEmpty then some C.2 else none

theorem split_value (z : ℝ) (xs : List ℝ) {c : Poly} {C : Poly × Poly} (h : split c = some C) : eval (z :: xs) c = eval xs C.1 * z + eval xs C.2 := by
  obtain ⟨Q, hQ, h⟩ := Option.bind_eq_some_iff.1 h
  split_ifs at h with hc
  cases h
  rw [quadratic_value z xs hQ, List.isEmpty_iff.1 hc]; simp only [eval, value]; ring

/-- The results of a function that is defined on all entries of a list. -/
def every {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | x :: xs => (f x).bind fun y => (every f xs).map (y :: ·)

theorem every_at {α β : Type} {f : α → Option β} {R : α → β → Prop} (h : ∀ {a b}, f a = some b → R a b) {d : α} {e : β} (r : R d e) :
    ∀ {l : List α} {l' : List β}, every f l = some l' → ∀ i, R (l.getD i d) (l'.getD i e)
  | [], _, e, _ => by cases e; exact r
  | a :: l, _, e, i => by
    obtain ⟨b, hb, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨bs, hs, rfl⟩ := Option.map_eq_some_iff.1 e
    cases i with
    | zero => exact h hb
    | succ i => exact every_at (f := f) h r hs i
end QSym.RealTerm
