import QSym.AlgebraCertificate
import QSym.AxiomCheck
import QSym.SpecialFunctions

/-! Real expressions as data. A numeral, a sum, a product or a power is read
as it is written, and so is a quotient by a product of numbers and atoms.
Anything else is an atom, one of a list of reals. Two expressions with the
same polynomial in the atoms and their inverses are equal, and one
computation on the coefficients decides that. A function can stand in an
expression, too, which has no polynomial then. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace QSym.RealTerm
open AlgebraCertificate (Monomial multiplyPowers compareMonomial)

/-- Functions of a real number, as those of the model. The constant ones are π
and the parameters of a program. -/
inductive Fun where
  | exp | log | sqrt | sin | cos | sinh | cosh | tanh | atan | erf | erfc | erfi | abs | pi | expint
  | bessel (n : ℕ)
  | power (q : ℚ)
  | par (i : ℕ)
  deriving DecidableEq

/-- The values of the parameters. -/
class Values where
  value : ℕ → ℝ

/-- Where there are none, these do not matter. -/
instance (priority := low) noValues : Values := ⟨fun _ => 0⟩

variable [Values]

def Fun.at : Fun → ℝ → ℝ
  | exp => Real.exp
  | log => Real.log
  | sqrt => Real.sqrt
  | sin => Real.sin
  | cos => Real.cos
  | sinh => Real.sinh
  | cosh => Real.cosh
  | tanh => Real.tanh
  | atan => Real.arctan
  | erf => Functions.erfR.value
  | erfc => Functions.erfcR.value
  | erfi => Functions.erfiR.value
  | abs => fun x => |x|
  | pi => fun _ => Real.pi
  | expint => Special.expint
  | bessel n => Special.besselK n
  | power q => fun x => x ^ (q : ℝ)
  | par i => fun _ => Values.value i

inductive Term where
  | zero
  | one
  | nat (n : ℕ)
  | int (z : ℤ)
  | rat (q : ℚ)
  | atom (i : ℕ)
  | neg (a : Term)
  | inv (a : Term)
  | add (a b : Term)
  | sub (a b : Term)
  | mul (a b : Term)
  | div (a b : Term)
  | pow (a : Term) (n : ℕ)
  | fn (f : Fun) (a : Term)
  deriving DecidableEq

/-- The atom at an index. -/
def atomAt : List ℝ → ℕ → ℝ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, i+1 => atomAt xs i

def Term.denote (xs : List ℝ) : Term → ℝ
  | zero => 0
  | one => 1
  | nat n => (n : ℝ)
  | int z => (z : ℝ)
  | rat q => (q : ℝ)
  | atom i => atomAt xs i
  | neg a => -a.denote xs
  | inv a => (a.denote xs)⁻¹
  | add a b => a.denote xs + b.denote xs
  | sub a b => a.denote xs - b.denote xs
  | mul a b => a.denote xs * b.denote xs
  | div a b => a.denote xs / b.denote xs
  | pow a n => a.denote xs ^ n
  | fn f a => f.at (a.denote xs)

/-! Polynomials with rational coefficients, in the order of their monomials. -/

abbrev Poly := List (Monomial × ℚ)

def insert (m : Monomial) (c : ℚ) : Poly → Poly
  | [] => if c = 0 then [] else [(m, c)]
  | (n, d) :: p =>
    if c = 0 then (n, d) :: p
    else if m = n then (if c + d = 0 then p else (m, c + d) :: p)
    else if compareMonomial m n = .lt then (m, c) :: (n, d) :: p
    else (n, d) :: insert m c p

def add : Poly → Poly → Poly
  | [], q => q
  | (m, c) :: p, q => insert m c (add p q)

def scaled (m : Monomial) (c : ℚ) : Poly → Poly
  | [] => []
  | (n, d) :: p => insert (multiplyPowers m n) (c * d) (scaled m c p)

def mul : Poly → Poly → Poly
  | [], _ => []
  | (m, c) :: p, q => add (scaled m c q) (mul p q)

def constant (c : ℚ) : Poly := if c = 0 then [] else [([], c)]

private def repeated (p : Poly) : ℕ → Poly
  | 0 => constant 1
  | n+1 => mul p (repeated p n)

private def numberPower (c : ℚ) : ℕ → ℚ
  | 0 => 1
  | n+1 => c * numberPower c n

/-- The power of a single product takes one step, so that the exponents of an
exponential can be large. -/
def power (p : Poly) (n : ℕ) : Poly := match p with
  | [(m, c)] => if n = 0 then constant 1 else [(m.map fun x => (x.1, x.2 * n), if c = 1 then 1 else numberPower c n)]
  | _ => repeated p n

/-- The number that a polynomial without atoms is. -/
def number : Poly → Option ℚ
  | [] => some 0
  | [([], c)] => some c
  | _ => none

/-- An atom has an even variable, and its inverse the odd one behind it. -/
def flip (x : ℕ) : ℕ := if x % 2 = 0 then x + 1 else x - 1

def invert : Monomial → Monomial
  | [] => []
  | (x, k) :: m => AlgebraCertificate.insertPower (flip x, k) (invert m)

/-- The inverse of a number or of a product of atoms with a coefficient. -/
def reciprocal : Poly → Option Poly
  | [] => some []
  | [(m, c)] => some [(invert m, c⁻¹)]
  | _ => none

/-- The polynomial of an expression with these variables for the atoms, and for
constant functions if they have one. -/
def Term.polyBy (place : ℕ → ℕ) (name : Fun → Option ℕ) : Term → Option Poly
  | zero => some []
  | one => some (constant 1)
  | nat n => some (constant n)
  | int z => some (constant z)
  | rat q => some (constant q)
  | atom i => some [([(place i, 1)], 1)]
  | neg a => (a.polyBy place name).map (scaled [] (-1))
  | inv a => (a.polyBy place name).bind reciprocal
  | add a b => (a.polyBy place name).bind fun p => (b.polyBy place name).map (RealTerm.add p)
  | sub a b => (a.polyBy place name).bind fun p => (b.polyBy place name).map fun q => RealTerm.add p (scaled [] (-1) q)
  | mul a b => (a.polyBy place name).bind fun p => (b.polyBy place name).map (RealTerm.mul p)
  | div a b => (a.polyBy place name).bind fun p => ((b.polyBy place name).bind reciprocal).map (RealTerm.mul p)
  | pow a n => (a.polyBy place name).map (power · n)
  | fn f _ => (name f).map fun x => [([(x, 1)], 1)]

/-- The polynomial in the atoms. -/
def Term.poly : Term → Option Poly := Term.polyBy (2 * ·) fun _ => none

def monomialValue (v : ℕ → ℝ) : Monomial → ℝ
  | [] => 1
  | (x, k) :: m => v x ^ k * monomialValue v m

def value (v : ℕ → ℝ) : Poly → ℝ
  | [] => 0
  | (m, c) :: p => (c : ℝ) * monomialValue v m + value v p

theorem insertPower_value (v : ℕ → ℝ) (x : ℕ × ℕ) (m : Monomial) :
    monomialValue v (AlgebraCertificate.insertPower x m) = v x.1 ^ x.2 * monomialValue v m := by
  induction m with
  | nil => rfl
  | cons y ys ih =>
    simp only [AlgebraCertificate.insertPower]
    split_ifs with h h
    · simp [monomialValue, h, pow_add, mul_assoc]
    · rfl
    · simp only [monomialValue, ih]; ring

theorem multiplyPowers_value (v : ℕ → ℝ) (m n : Monomial) :
    monomialValue v (multiplyPowers m n) = monomialValue v m * monomialValue v n := by
  induction m with
  | nil => simp [multiplyPowers, monomialValue]
  | cons x xs ih => simp [multiplyPowers, insertPower_value, ih, monomialValue, mul_assoc]

theorem insert_value (v : ℕ → ℝ) (m : Monomial) (c : ℚ) (p : Poly) :
    value v (insert m c p) = c * monomialValue v m + value v p := by
  induction p with
  | nil => simp only [insert]; split_ifs with h <;> simp [h, value]
  | cons t p ih =>
    rcases t with ⟨n, d⟩
    simp only [insert]
    split_ifs with hc hm he hl
    · simp [hc, value]
    · subst n
      have hz : (c : ℝ) + d = 0 := by exact_mod_cast he
      simp only [value]; linear_combination -monomialValue v m * hz
    · subst n; simp only [value, Rat.cast_add]; ring
    · rfl
    · simp only [value, ih]; ring

theorem add_value (v : ℕ → ℝ) (p q : Poly) : value v (add p q) = value v p + value v q := by
  induction p with
  | nil => simp [add, value]
  | cons t p ih => simp [add, insert_value, ih, value, add_assoc]

theorem scaled_value (v : ℕ → ℝ) (m : Monomial) (c : ℚ) (p : Poly) :
    value v (scaled m c p) = c * monomialValue v m * value v p := by
  induction p with
  | nil => simp [scaled, value]
  | cons t p ih => simp only [scaled, insert_value, multiplyPowers_value, ih, value, Rat.cast_mul]; ring

theorem mul_value (v : ℕ → ℝ) (p q : Poly) : value v (mul p q) = value v p * value v q := by
  induction p with
  | nil => simp [mul, value]
  | cons t p ih => simp only [mul, add_value, scaled_value, ih, value]; ring

theorem constant_value (v : ℕ → ℝ) (c : ℚ) : value v (constant c) = c := by
  unfold constant; split_ifs with h <;> simp [h, value, monomialValue]

private theorem repeated_value (v : ℕ → ℝ) (p : Poly) (n : ℕ) : value v (repeated p n) = value v p ^ n := by
  induction n with
  | zero => simp [repeated, constant_value]
  | succ n ih => rw [repeated, mul_value, ih, pow_succ']

private theorem numberPower_value (c : ℚ) (n : ℕ) : numberPower c n = c ^ n := by
  induction n with
  | zero => exact (pow_zero c).symm
  | succ n ih => rw [numberPower, ih, pow_succ']

theorem power_value (v : ℕ → ℝ) (p : Poly) (n : ℕ) : value v (power p n) = value v p ^ n := by
  unfold power
  split
  · rename_i m c
    split_ifs with hn hc
    · rw [hn, constant_value, pow_zero, Rat.cast_one]
    all_goals
      have e : monomialValue v (m.map fun x => (x.1, x.2 * n)) = monomialValue v m ^ n := by
        induction m with
        | nil => exact (one_pow n).symm
        | cons x m ih => simp only [List.map_cons, monomialValue, ih, mul_pow, pow_mul]
      simp only [value, e, add_zero, mul_pow, numberPower_value, hc, Rat.cast_one, one_pow, Rat.cast_pow]
  · exact repeated_value v p n

theorem number_value (v : ℕ → ℝ) {p : Poly} {c : ℚ} (h : number p = some c) : value v p = c := by
  match p, h with
  | [], h => cases h; simp [value]
  | [([], d)], h => cases h; simp [value, monomialValue]

/-- The values of the variables, where those of the even ones are given. -/
def paired (v : ℕ → ℝ) (x : ℕ) : ℝ := if x % 2 = 0 then v (x / 2) else (v (x / 2))⁻¹

theorem paired_flip (v : ℕ → ℝ) (x : ℕ) : paired v (flip x) = (paired v x)⁻¹ := by
  unfold flip paired
  by_cases h : x % 2 = 0
  · rw [if_pos h, if_pos h, if_neg (by omega), show (x + 1) / 2 = x / 2 by omega]
  · rw [if_neg h, if_neg h, if_pos (by omega), show (x - 1) / 2 = x / 2 by omega, inv_inv]

theorem paired_invert (v : ℕ → ℝ) (m : Monomial) :
    monomialValue (paired v) (invert m) = (monomialValue (paired v) m)⁻¹ := by
  induction m with
  | nil => simp [invert, monomialValue]
  | cons x m ih => simp only [invert, insertPower_value, monomialValue, paired_flip, ih, mul_inv, inv_pow]

theorem paired_reciprocal (v : ℕ → ℝ) {p q : Poly} (h : reciprocal p = some q) :
    value (paired v) q = (value (paired v) p)⁻¹ := by
  match p, h with
  | [], h => cases h; simp [value]
  | [(m, c)], h => cases h; simp [value, paired_invert, mul_inv, mul_comm]

theorem polyBy_value {xs : List ℝ} {v : ℕ → ℝ} {place : ℕ → ℕ} {name : Fun → Option ℕ} (atoms : ∀ i, paired v (place i) = atomAt xs i)
    (names : ∀ f x, name f = some x → ∀ y, f.at y = paired v x) (t : Term) {p : Poly} (h : t.polyBy place name = some p) : t.denote xs = value (paired v) p := by
  induction t generalizing p with
  | zero => cases h; rfl
  | one => cases h; rw [constant_value]; simp [Term.denote]
  | nat n => cases h; rw [constant_value]; simp [Term.denote]
  | int z => cases h; rw [constant_value]; simp [Term.denote]
  | rat q => cases h; rw [constant_value]; simp [Term.denote]
  | atom i => cases h; simp [Term.denote, value, monomialValue, atoms]
  | neg a iha =>
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [Term.denote, iha hp, scaled_value]; simp [monomialValue]
  | inv a iha =>
    obtain ⟨p, hp, hq⟩ := Option.bind_eq_some_iff.1 h
    rw [Term.denote, iha hp, paired_reciprocal _ hq]
  | add a b iha ihb =>
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [Term.denote, iha hp, ihb hq, add_value]
  | sub a b iha ihb =>
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [Term.denote, iha hp, ihb hq, add_value, scaled_value]; simp [monomialValue]; ring
  | mul a b iha ihb =>
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [Term.denote, iha hp, ihb hq, mul_value]
  | div a b iha ihb =>
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨q, hq, hr⟩ := Option.bind_eq_some_iff.1 hr
    rw [Term.denote, iha hp, ihb hq, mul_value, paired_reciprocal _ hr, div_eq_mul_inv]
  | pow a n iha =>
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [Term.denote, iha hp, power_value]
  | fn f a =>
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    simp [Term.denote, value, monomialValue, names f x hx]

/-- The value of a variable for an atom or its inverse. -/
def variableAt (xs : List ℝ) (x : ℕ) : ℝ := if x % 2 = 0 then atomAt xs (x / 2) else (atomAt xs (x / 2))⁻¹

theorem flip_value (xs : List ℝ) (x : ℕ) : variableAt xs (flip x) = (variableAt xs x)⁻¹ := paired_flip (atomAt xs) x

theorem reciprocal_value (xs : List ℝ) {p q : Poly} (h : reciprocal p = some q) : value (variableAt xs) q = (value (variableAt xs) p)⁻¹ :=
  paired_reciprocal (atomAt xs) h

theorem poly_value (xs : List ℝ) (t : Term) {p : Poly} (h : t.poly = some p) : t.denote xs = value (variableAt xs) p :=
  polyBy_value (v := atomAt xs) (fun i => by simp [paired]) (fun _ _ h => by cases h) t h

/-! The parameters can be variables, too. Then the atoms have every other place. -/

def Term.form : Term → Option Poly := Term.polyBy (4 * ·) fun f => match f with
  | .par i => some (4 * i + 2)
  | _ => none

def formAt (xs : List ℝ) : ℕ → ℝ := paired fun x => if x % 2 = 0 then atomAt xs (x / 2) else Values.value (x / 2)

theorem form_value (xs : List ℝ) (t : Term) {p : Poly} (h : t.form = some p) : t.denote xs = value (formAt xs) p := by
  refine polyBy_value (fun i => ?_) (fun f x h y => ?_) t h
  · show (if 4 * i % 2 = 0 then _ else _) = _
    rw [if_pos (by omega), show 4 * i / 2 = 2 * i by omega]
    show (if 2 * i % 2 = 0 then _ else _) = _
    rw [if_pos (by omega), show 2 * i / 2 = i by omega]
  · cases f with
    | par i =>
      cases h
      show _ = if (4 * i + 2) % 2 = 0 then _ else _
      rw [if_pos (by omega), show (4 * i + 2) / 2 = 2 * i + 1 by omega]
      show _ = if (2 * i + 1) % 2 = 0 then _ else _
      rw [if_neg (by omega), show (2 * i + 1) / 2 = i by omega]; rfl
    | _ => cases h

/-- Both have a polynomial, and it is the same. -/
def Term.same (s t : Term) : Bool :=
  match s.poly, t.poly with
  | some p, some q => decide (p = q)
  | _, _ => false

theorem equal (xs : List ℝ) (s t : Term) (h : s.same t = true) : s.denote xs = t.denote xs := by
  unfold Term.same at h
  cases hs : s.poly with
  | none => simp [hs] at h
  | some p =>
    cases ht : t.poly with
    | none => simp [hs, ht] at h
    | some q =>
      simp only [hs, ht, decide_eq_true_eq] at h
      rw [poly_value xs s hs, poly_value xs t ht, h]

/-- The value of an expression without atoms. -/
def Term.number (t : Term) : Option ℚ := t.poly.bind RealTerm.number

theorem number_eq (xs : List ℝ) {t : Term} {q : ℚ} (h : t.number = some q) : t.denote xs = q := by
  obtain ⟨p, hp, hq⟩ := Option.bind_eq_some_iff.1 h
  rw [poly_value xs t hp, number_value _ hq]

/-- Comparisons of expressions without atoms. -/
def Term.test (r : ℚ → ℚ → Bool) (s t : Term) : Bool :=
  match s.number, t.number with
  | some p, some q => r p q
  | _, _ => false

private theorem test_true {r : ℚ → ℚ → Bool} {s t : Term} (h : s.test r t = true) :
    ∃ p q, s.number = some p ∧ t.number = some q ∧ r p q = true := by
  unfold Term.test at h
  cases hs : s.number with
  | none => simp [hs] at h
  | some p =>
    cases ht : t.number with
    | none => simp [hs, ht] at h
    | some q => simp only [hs, ht] at h; exact ⟨p, q, rfl, rfl, h⟩

theorem less (xs : List ℝ) (s t : Term) (h : s.test (fun p q => decide (p < q)) t = true) :
    s.denote xs < t.denote xs := by
  obtain ⟨p, q, hp, hq, hr⟩ := test_true h
  rw [number_eq xs hp, number_eq xs hq]
  exact_mod_cast of_decide_eq_true hr

theorem atMost (xs : List ℝ) (s t : Term) (h : s.test (fun p q => decide (p ≤ q)) t = true) :
    s.denote xs ≤ t.denote xs := by
  obtain ⟨p, q, hp, hq, hr⟩ := test_true h
  rw [number_eq xs hp, number_eq xs hq]
  exact_mod_cast of_decide_eq_true hr

theorem differ (xs : List ℝ) (s t : Term) (h : s.test (fun p q => decide (p ≠ q)) t = true) :
    s.denote xs ≠ t.denote xs := by
  obtain ⟨p, q, hp, hq, hr⟩ := test_true h
  rw [number_eq xs hp, number_eq xs hq]
  exact_mod_cast of_decide_eq_true hr

/-- The atoms that are marked are positive. -/
def Signed : List Bool → List ℝ → Prop
  | true :: signs, x :: xs => 0 < x ∧ Signed signs xs
  | false :: signs, _ :: xs => Signed signs xs
  | _, _ => True

/-- The atom at an index is marked, and in a list of length `n`. -/
def markedAt : List Bool → ℕ → ℕ → Bool
  | true :: _, _+1, 0 => true
  | _ :: signs, n+1, i+1 => markedAt signs n i
  | _, _, _ => false

private theorem signed_at : ∀ (signs : List Bool) (xs : List ℝ) (i : ℕ), Signed signs xs →
    markedAt signs xs.length i = true → 0 < atomAt xs i
  | true :: _, _ :: _, 0, h, _ => h.1
  | false :: _, _ :: _, 0, _, h => by simp [markedAt] at h
  | true :: signs, _ :: xs, i+1, h, hi => signed_at signs xs i h.2 hi
  | false :: signs, _ :: xs, i+1, h, hi => signed_at signs xs i h hi
  | [], _, _, _, h => by simp [markedAt] at h
  | true :: _, [], _, _, h => by simp [markedAt] at h
  | false :: _, [], _, _, h => by simp [markedAt] at h

/-- An expression that is positive by its form where the marked atoms are. -/
def Term.positive (signs : List Bool) (n : ℕ) : Term → Bool
  | one => true
  | nat n => decide (0 < n)
  | int z => decide (0 < z)
  | rat q => decide (0 < q)
  | atom i => markedAt signs n i
  | inv a => a.positive signs n
  | add a b => a.positive signs n && b.positive signs n
  | mul a b => a.positive signs n && b.positive signs n
  | div a b => a.positive signs n && b.positive signs n
  | pow a _ => a.positive signs n
  | fn .exp _ | fn .cosh _ | fn .pi _ => true
  | _ => false

/-- The atoms that an expression reads are among the first `n`. -/
def Term.within (n : ℕ) : Term → Bool
  | atom i => decide (i < n)
  | neg a => a.within n
  | inv a => a.within n
  | add a b => a.within n && b.within n
  | sub a b => a.within n && b.within n
  | mul a b => a.within n && b.within n
  | div a b => a.within n && b.within n
  | pow a _ => a.within n
  | fn _ a => a.within n
  | _ => true

theorem positive (xs : List ℝ) (signs : List Bool) (hx : Signed signs xs) (t : Term)
    (h : t.positive signs xs.length = true) : 0 < t.denote xs := by
  induction t with
  | zero => simp [Term.positive] at h
  | one => exact one_pos
  | nat n =>
    simp only [Term.positive, decide_eq_true_eq] at h
    show (0 : ℝ) < (n : ℝ)
    exact_mod_cast h
  | int z =>
    simp only [Term.positive, decide_eq_true_eq] at h
    show (0 : ℝ) < (z : ℝ)
    exact_mod_cast h
  | rat q =>
    simp only [Term.positive, decide_eq_true_eq] at h
    show (0 : ℝ) < (q : ℝ)
    exact_mod_cast h
  | atom i => exact signed_at signs xs i hx h
  | neg a _ => simp [Term.positive] at h
  | sub a b _ _ => simp [Term.positive] at h
  | inv a iha => exact inv_pos.2 (iha h)
  | add a b iha ihb =>
    simp only [Term.positive, Bool.and_eq_true] at h
    exact add_pos (iha h.1) (ihb h.2)
  | mul a b iha ihb =>
    simp only [Term.positive, Bool.and_eq_true] at h
    exact mul_pos (iha h.1) (ihb h.2)
  | div a b iha ihb =>
    simp only [Term.positive, Bool.and_eq_true] at h
    exact div_pos (iha h.1) (ihb h.2)
  | pow a n iha => exact pow_pos (iha h) n
  | fn f a _ =>
    cases f with
    | exp => exact Real.exp_pos _
    | cosh => exact Real.cosh_pos _
    | pi => exact Real.pi_pos
    | _ => cases h

/-! Expressions in the place of atoms. -/

def Term.put (σ : ℕ → Term) : Term → Term
  | .atom i => σ i
  | .neg a => .neg (a.put σ)
  | .inv a => .inv (a.put σ)
  | .add a b => .add (a.put σ) (b.put σ)
  | .sub a b => .sub (a.put σ) (b.put σ)
  | .mul a b => .mul (a.put σ) (b.put σ)
  | .div a b => .div (a.put σ) (b.put σ)
  | .pow a n => .pow (a.put σ) n
  | .fn f a => .fn f (a.put σ)
  | t => t

section
variable {σ : ℕ → Term} {us vs : List ℝ} (h : ∀ i, (σ i).denote us = atomAt vs i)
include h

theorem Term.put_value : ∀ t : Term, (t.put σ).denote us = t.denote vs
  | .zero | .one | .nat _ | .int _ | .rat _ => rfl
  | .atom i => h i
  | .neg a => congrArg (- ·) (put_value a)
  | .inv a => congrArg (·⁻¹) (put_value a)
  | .add a b => congrArg₂ (· + ·) (put_value a) (put_value b)
  | .sub a b => congrArg₂ (· - ·) (put_value a) (put_value b)
  | .mul a b => congrArg₂ (· * ·) (put_value a) (put_value b)
  | .div a b => congrArg₂ (· / ·) (put_value a) (put_value b)
  | .pow a n => congrArg (· ^ n) (put_value a)
  | .fn f a => congrArg f.at (put_value a)

end

/-- Without the atoms for which `ok` does not hold. -/
def Term.reads (ok : ℕ → Bool) : Term → Bool
  | .atom i => ok i
  | .neg a | .inv a | .pow a _ | .fn _ a => a.reads ok
  | .add a b | .sub a b | .mul a b | .div a b => a.reads ok && b.reads ok
  | _ => true

theorem Term.reads_value {ok : ℕ → Bool} {us vs : List ℝ} (h : ∀ i, ok i = true → atomAt us i = atomAt vs i) : ∀ t : Term, t.reads ok = true → t.denote us = t.denote vs
  | .zero, _ | .one, _ | .nat _, _ | .int _, _ | .rat _, _ => rfl
  | .atom i, hi => h i hi
  | .neg a, hi => congrArg (- ·) (reads_value h a hi)
  | .inv a, hi => congrArg (·⁻¹) (reads_value h a hi)
  | .add a b, hi => congrArg₂ (· + ·) (reads_value h a (Bool.and_eq_true_iff.1 hi).1) (reads_value h b (Bool.and_eq_true_iff.1 hi).2)
  | .sub a b, hi => congrArg₂ (· - ·) (reads_value h a (Bool.and_eq_true_iff.1 hi).1) (reads_value h b (Bool.and_eq_true_iff.1 hi).2)
  | .mul a b, hi => congrArg₂ (· * ·) (reads_value h a (Bool.and_eq_true_iff.1 hi).1) (reads_value h b (Bool.and_eq_true_iff.1 hi).2)
  | .div a b, hi => congrArg₂ (· / ·) (reads_value h a (Bool.and_eq_true_iff.1 hi).1) (reads_value h b (Bool.and_eq_true_iff.1 hi).2)
  | .pow a n, hi => congrArg (· ^ n) (reads_value h a hi)
  | .fn f a, hi => congrArg f.at (reads_value h a hi)

/-- Verify a decomposition into positive summands modulo polynomial equality. -/
theorem positive_of_equal (xs : List ℝ) (s t : Term) (h : s.same t = true)
    (ht : 0 < t.denote xs) : 0 < s.denote xs :=
  lt_of_lt_of_eq ht (equal xs s t h).symm

#qsym_check_axioms positive_of_equal
#qsym_check_axioms equal
#qsym_check_axioms less
#qsym_check_axioms atMost
#qsym_check_axioms differ
#qsym_check_axioms positive
end QSym.RealTerm
