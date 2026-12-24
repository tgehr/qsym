import QSym.DistributionRatio
import QSym.GaussianAffine
import QSym.DistributionWeightedAffine
import QSym.NormalRow
import QSym.RadicalTerm
import QSym.ReportedStatistics

/-! Programs that draw real numbers with exponentials of quadratic expressions
as weights, and return numbers or rows that are affine in the draws. Such a
program is data, and one computation integrates its draws, from the inside
out: it completes the square in every draw, so that an exponential of the
outer variables is left, and a draw around an expression in them that is
independent of them. A program without choices is one such law, and every
branch of a choice adds one. -/
noncomputable section
namespace QSym.Distribution.Normal
open MeasureTheory Gaussian
open AlgebraCertificate (Monomial)
open RealTerm (Term Poly variableAt monomialValue)

/-! Polynomials in the variables of a program, of which the innermost one is
the first. Its powers have the variable `0`, and its inverse the variable `1`. -/

abbrev eval (xs : List ℝ) (p : Poly) : ℝ := RealTerm.value (variableAt xs) p

private theorem variable_behind (z : ℝ) (xs : List ℝ) (x : ℕ) : variableAt (z :: xs) (x + 2) = variableAt xs x := by
  unfold variableAt
  rw [Nat.add_mod_right, Nat.add_div_right x (by decide)]; rfl

/-- A product over the outer variables alone. -/
def lowerMonomial : Monomial → Option Monomial
  | [] => some []
  | (x, k) :: m => if x < 2 then none else (lowerMonomial m).map ((x - 2, k) :: ·)

private theorem lowerMonomial_value (z : ℝ) (xs : List ℝ) : ∀ {m n : Monomial}, lowerMonomial m = some n →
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

private theorem lower_value (z : ℝ) (xs : List ℝ) : ∀ {p q : Poly}, lower p = some q → eval (z :: xs) p = eval xs q
  | [], _, h => by cases h; rfl
  | (m, c) :: p, _, h => by
    obtain ⟨n, hn, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
    show (c : ℝ) * _ + eval _ p = (c : ℝ) * _ + eval _ q
    rw [lowerMonomial_value z xs hn, lower_value z xs hq]

/-- The same with one more variable behind the innermost one. -/
def raise (p : Poly) : Poly := p.map fun t => (t.1.map fun x => (if x.1 < 2 then x.1 else x.1 + 2, x.2), t.2)

private theorem raise_value (z y : ℝ) (xs : List ℝ) (p : Poly) : eval (z :: y :: xs) (raise p) = eval (z :: xs) p := by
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

private theorem order_value (z : ℝ) (xs : List ℝ) (m : Monomial) :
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

private theorem quadratic_value (z : ℝ) (xs : List ℝ) : ∀ {p : Poly} {q : Poly × Poly × Poly}, quadratic p = some q →
    eval (z :: xs) p = eval xs q.1 * z ^ 2 + eval xs q.2.1 * z + eval xs q.2.2
  | [], _, h => by cases h; simp [eval, RealTerm.value]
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
      if (order m).1 = 0 then RealTerm.insert n c q else RealTerm.add (RealTerm.scaled n c (RealTerm.power t (order m).1)) q

private theorem plug_value (t : Poly) (xs : List ℝ) : ∀ {p q : Poly}, plug t p = some q → eval (eval xs t :: xs) p = eval xs q
  | [], _, h => by cases h; rfl
  | (m, c) :: p, _, h => by
    obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.1 h
    show (c : ℝ) * _ + eval _ p = _
    rw [plug_value t xs hq, order_value, lowerMonomial_value _ xs hn]
    split_ifs with h0
    · rw [h0, pow_zero, one_mul]; exact (RealTerm.insert_value _ n c q).symm
    · show _ = RealTerm.value _ (RealTerm.add _ _)
      rw [RealTerm.add_value, RealTerm.scaled_value, RealTerm.power_value]; ring

/-! Programs. -/

/-- The weight `k·exp e₁·exp e₂·…`, with expressions in the variables. -/
structure Weight where
  k : ℝ
  exps : List Term

def exponentials (xs : List ℝ) : List Term → ℝ
  | [] => 1
  | [e] => Real.exp (e.denote xs)
  | e :: es => Real.exp (e.denote xs) * exponentials xs es

def Weight.at (w : Weight) (xs : List ℝ) : ℝ := match w.exps with
  | [] => w.k
  | es => w.k * exponentials xs es

def sum : List Term → Term
  | [] => .zero
  | [e] => e
  | e :: es => .add e (sum es)

private theorem exponentials_sum (xs : List ℝ) : ∀ es, exponentials xs es = Real.exp ((sum es).denote xs)
  | [] => Real.exp_zero.symm
  | [_] => rfl
  | e :: e' :: es => by
    show Real.exp (e.denote xs) * exponentials xs (e' :: es) = Real.exp (e.denote xs + (sum (e' :: es)).denote xs)
    rw [Real.exp_add, exponentials_sum xs (e' :: es)]

private theorem Weight.at_sum (w : Weight) (xs : List ℝ) {e : Poly} (h : (sum w.exps).poly = some e) : w.at xs = w.k * Real.exp (eval xs e) := by
  rw [eval, ← RealTerm.poly_value xs _ h]
  obtain ⟨k, es⟩ := w
  cases es with
  | nil => show k = k * Real.exp 0; rw [Real.exp_zero, mul_one]
  | cons e es => exact congrArg (k * ·) (exponentials_sum xs (e :: es))

/-- The density of an affine image of a draw: the draw itself stands at `u`,
and `r` is the size of the slope. -/
def Weight.observed (w : Weight) (r : ℝ) (u : Term) : Weight := ⟨r⁻¹ * w.k, w.exps.map (Term.write [u] 0)⟩

private theorem write_one (u : Term) (xs : List ℝ) (t : Term) : (t.write [u] 0).denote xs = t.denote (u.denote xs :: xs) := by
  induction t with
  | atom i => cases i <;> rfl
  | neg a ih => exact congrArg (-·) ih
  | inv a ih => exact congrArg (·⁻¹) ih
  | add a b iha ihb => exact congrArg₂ (· + ·) iha ihb
  | sub a b iha ihb => exact congrArg₂ (· - ·) iha ihb
  | mul a b iha ihb => exact congrArg₂ (· * ·) iha ihb
  | div a b iha ihb => exact congrArg₂ (· / ·) iha ihb
  | pow a n ih => exact congrArg (· ^ n) ih
  | _ => rfl

private theorem exponentials_write (u : Term) (xs : List ℝ) : ∀ es : List Term, exponentials xs (es.map (Term.write [u] 0)) = exponentials (u.denote xs :: xs) es
  | [] => rfl
  | [t] => congrArg Real.exp (write_one u xs t)
  | t :: t' :: es => congrArg₂ (fun x y => Real.exp x * y) (write_one u xs t) (exponentials_write u xs (t' :: es))

private theorem observed_at (w : Weight) (r : ℝ) (u : Term) (xs : List ℝ) : (w.observed r u).at xs = r⁻¹ * w.at (u.denote xs :: xs) := by
  obtain ⟨k, es⟩ := w
  cases es with
  | nil => rfl
  | cons t es => exact (congrArg (r⁻¹ * k * ·) (exponentials_write u xs (t :: es))).trans (mul_assoc _ _ _)

/-- An affine sensor may have an offset depending on previously sampled
coordinates. Its density at a reading is the original density evaluated at
the inverse image, with the absolute Jacobian. No Gaussian hypothesis is
needed. The two probes are only candidate coefficients, checked on all rows. -/
private def reading (k : ℝ → Option (D ℝ)) (t : ℝ) : ℝ :=
  match k t with
  | some (.dirac z) => z
  | _ => 0

private theorem affineSensor (w : ℝ → Option ℝ) (k : ℝ → Option (D ℝ)) (y : Option ℝ)
    (hw : ∀ t, Value.Defined (w t))
    (ha : reading k 1 - reading k 0 ≠ 0)
    (hk : ∀ t, k t = some (.dirac ((reading k 1-reading k 0)*t+reading k 0))) :
    densityAtValue (GraphFibre.realBindValue (weightValue (some w) lebesgueValue) (some k)) y =
      y.bind fun z => Value.mul (w ((z-reading k 0)/(reading k 1-reading k 0)))
        (some |reading k 1-reading k 0|⁻¹) := by
  let a := reading k 1-reading k 0
  let b := reading k 0
  choose g hg using hw
  have key : GraphFibre.realBindValue (weightValue (some w) lebesgueValue) (some k) =
      some (.density (fun z => some (g ((z-b)/a) * |a|⁻¹)) some) := by
    rw [← GraphFibre.affine_weighted_coordinates g a b ha]
    apply congrArg some
    apply GraphFibre.realIntegralRows_of_atoms
    intro t
    simp [hg, hk t, scaleValue, GraphFibre.atomRow, Value.mul, a, b]
  rw [key]
  cases y <;> simp [densityAtValue, hg, Value.mul, a, b]

theorem Weight.sensor {W : Weight} {w : ℝ → Option ℝ} {k : ℝ → Option (D ℝ)} {y : Option ℝ} {xs : List ℝ} {a b z r : ℝ} (u : Term)
    (hw : ∀ t, w t = some (W.at (t :: xs))) (hk : ∀ t, k t = some (.dirac (a * t + b))) (hy : y = some z) (hr : 0 < r) (ha : r * r = a * a)
    (hu : u.denote xs = (z - b) / a) :
    densityAtValue (GraphFibre.realBindValue (weightValue (some w) lebesgueValue) (some k)) y = some ((W.observed r u).at xs) := by
  have a0 : a ≠ 0 := fun h => by rw [h, mul_zero] at ha; exact hr.ne' (mul_self_eq_zero.1 ha)
  have size : |a| = r := by rw [← abs_of_pos hr]; exact (abs_eq_abs.2 (mul_self_eq_mul_self_iff.1 ha)).symm
  have r0 : reading k 0 = b := by simp only [reading, hk, mul_zero, zero_add]
  have r1 : reading k 1 - reading k 0 = a := by rw [r0]; simp only [reading, hk, mul_one, add_sub_cancel_right]
  have h := affineSensor w k y (fun t => ⟨_, hw t⟩) (r1.symm ▸ a0) (fun t => by rw [r1, r0]; exact hk t)
  rw [h, r1, r0, hy, size, observed_at, hu]
  show Value.mul (w _) _ = _
  rw [hw]
  exact congrArg some (mul_comm _ _)

/-- A program over real variables, the innermost first. It returns a number or
a row of numbers. In a bind the first program returns a number, which is one
more variable of the second one. A failure returns nothing, and `void` is a
branch without a weight. -/
inductive Program where
  | point (t : Term)
  | row (ts : List Term)
  | draw (w : Weight)
  | bind (d k : Program)
  | add (d e : Program)
  | scale (w : Weight) (d : Program)
  | fail
  | void

namespace Program

/-- The program itself, where it returns a number. -/
def run : Program → List ℝ → Option (D ℝ)
  | point t, xs => some (.dirac (t.denote xs))
  | row _, _ => none
  | draw w, xs => Convolution.law fun x => w.at (x :: xs)
  | bind d k, xs => GraphFibre.realBindValue (d.run xs) (some fun x => k.run (x :: xs))
  | add d e, xs => addValue (d.run xs) (e.run xs)
  | scale w d, xs => scaleValue (some (w.at xs)) (d.run xs)
  | fail, _ => none
  | void, _ => some .zero

variable {α : Type} {n : ℕ}

/-- The program whose results stand in another type: rows of numbers, and
results that are marked as successes, where `bad` is the mark of a failure. A
number is a row with one entry. -/
def into (embed : (Fin n → ℝ) → α) (bad : Option α) : Program → List ℝ → Option (D α)
  | point t, xs => some (.dirac (embed (rowOf n [t.denote xs])))
  | row ts, xs => some (.dirac (embed (rowOf n (ts.map fun t => t.denote xs))))
  | draw w, xs => bindValue (Convolution.law fun x => w.at (x :: xs)) (some fun x => some (.dirac (embed (rowOf n [x]))))
  | bind d k, xs => bindValue (d.run xs) (some fun x => k.into embed bad (x :: xs))
  | add d e, xs => addValue (d.into embed bad xs) (e.into embed bad xs)
  | scale w d, xs => scaleValue (some (w.at xs)) (d.into embed bad xs)
  | fail, _ => bad.map .dirac
  | void, _ => match bad with
    | some a => some (.scale 0 (.dirac a))
    | none => some .zero

end Program

/-! What is left of a program for the outer variables. -/

def every {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | x :: xs => (f x).bind fun y => (every f xs).map (y :: ·)

private theorem every_at {α β : Type} {f : α → Option β} {R : α → β → Prop} (h : ∀ {a b}, f a = some b → R a b) {d : α} {e : β} (r : R d e) :
    ∀ {l : List α} {l' : List β}, every f l = some l' → ∀ i, R (l.getD i d) (l'.getD i e)
  | [], _, e, _ => by cases e; exact r
  | a :: l, _, e, i => by
    obtain ⟨b, hb, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨bs, hs, rfl⟩ := Option.map_eq_some_iff.1 e
    cases i with
    | zero => exact h hb
    | succ i => exact every_at (f := f) h r hs i

private theorem at_map {α β : Type} (g : α → β) (d : α) : ∀ (l : List α) (i : ℕ), (l.map g).getD i (g d) = g (l.getD i d)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, i + 1 => at_map g d l i

/-- The slope in the innermost variable, and the rest. -/
def split (c : Poly) : Option (Poly × Poly) := (quadratic c).bind fun C => if C.1.isEmpty then some C.2 else none

private theorem split_value (z : ℝ) (xs : List ℝ) {c : Poly} {C : Poly × Poly} (h : split c = some C) : eval (z :: xs) c = eval xs C.1 * z + eval xs C.2 := by
  obtain ⟨Q, hQ, h⟩ := Option.bind_eq_some_iff.1 h
  split_ifs at h with hc
  cases h
  rw [quadratic_value z xs hQ, List.isEmpty_iff.1 hc]; simp only [eval, RealTerm.value]; ring

/-- With the weight `k·√(q·πⁿ)·exp r` a row around `c`, which the independent
draws `bs` move, each with its slopes and its variance, or a failure. -/
structure Leaf where
  k : ℝ
  q : ℚ
  n : ℕ
  r : Poly
  c : Option (List Poly)
  bs : List (List Poly × ℚ)

/-- The values of a row of polynomials. -/
def place (n : ℕ) (xs : List ℝ) (ps : List Poly) : Fin n → ℝ := fun i => eval xs (ps.getD i [])

def draws (n : ℕ) (xs : List ℝ) (bs : List (List Poly × ℚ)) : List ((Fin n → ℝ) × ℝ) := bs.map fun b => (place n xs b.1, (b.2 : ℝ))

variable {n : ℕ}

private theorem place_every {g : Poly → Option Poly} {xs ys : List ℝ} (h : ∀ {p q}, g p = some q → eval xs p = eval ys q) {ps qs : List Poly}
    (e : every g ps = some qs) : place n xs ps = place n ys qs :=
  funext fun i => every_at (R := fun p q => eval xs p = eval ys q) h rfl e i

private theorem draws_every {g : Poly → Option Poly} {xs ys : List ℝ} (h : ∀ {p q}, g p = some q → eval xs p = eval ys q) : ∀ {bs bs' : List (List Poly × ℚ)},
    every (fun b => (every g b.1).map (·, b.2)) bs = some bs' → draws n xs bs = draws n ys bs'
  | [], _, e => by cases e; rfl
  | b :: bs, _, e => by
    obtain ⟨b', hb, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hb
    obtain ⟨bs', hs, rfl⟩ := Option.map_eq_some_iff.1 e
    exact congrArg₂ List.cons (congrArg (·, (b.2 : ℝ)) (place_every h hc)) (draws_every h hs)

namespace Leaf

/-- The innermost variable itself. -/
def here : Leaf := ⟨1, 1, 0, [], some [[([(0, 1)], 1)]], []⟩
def failure : Leaf := ⟨1, 1, 0, [], none, []⟩

def weight (l : Leaf) (xs : List ℝ) : ℝ := l.k * Real.sqrt (l.q * Real.pi ^ l.n) * Real.exp (eval xs l.r)

/-- The mean of a test that has the value `b` at a failure. -/
def test (f : (Fin n → ℝ) → Option ℝ) (b : Option ℝ) (l : Leaf) (xs : List ℝ) : Option ℝ := match l.c with
  | some c => spread f (draws n xs l.bs) (place n xs c)
  | none => b

def law (f : (Fin n → ℝ) → Option ℝ) (b : Option ℝ) (l : Leaf) (xs : List ℝ) : Option ℝ := Value.mul (some (l.weight xs)) (l.test f b xs)

/-- One more variable behind the innermost one. -/
def behind (l : Leaf) : Leaf := ⟨l.k, l.q, l.n, raise l.r, l.c.map (·.map raise), l.bs.map fun b => (b.1.map raise, b.2)⟩

/-- The innermost variable is an expression in the outer ones. -/
def put (t : Poly) (l : Leaf) : Option Leaf :=
  (plug t l.r).bind fun r => (every (fun b => (every (plug t) b.1).map (·, b.2)) l.bs).bind fun bs => match l.c with
    | some c => (every (plug t) c).map fun c => ⟨l.k, l.q, l.n, r, some c, bs⟩
    | none => some ⟨l.k, l.q, l.n, r, none, bs⟩

def times (k : ℝ) (e : Poly) (l : Leaf) : Leaf := ⟨k * l.k, l.q, l.n, RealTerm.add e l.r, l.c, l.bs⟩

/-- The innermost variable is drawn with the weight `k·exp e`. -/
def drawn (k : ℝ) (e : Poly) (l : Leaf) : Option Leaf :=
  (quadratic (RealTerm.add e l.r)).bind fun E => (RealTerm.number E.1).bind fun a =>
    if 0 ≤ a then none
    else
      let s := (-2 * a)⁻¹
      let r := RealTerm.add E.2.2 (RealTerm.scaled [] (s / 2) (RealTerm.mul E.2.1 E.2.1))
      match l.c with
      | none => some ⟨k * l.k, l.q * (2 * s), l.n + 1, r, none, []⟩
      | some c => (every split c).bind fun C => (every (fun b => (every lower b.1).map (·, b.2)) l.bs).map fun bs =>
          ⟨k * l.k, l.q * (2 * s), l.n + 1, r, some (C.map fun C => RealTerm.add (RealTerm.scaled [] s (RealTerm.mul C.1 E.2.1)) C.2),
            (C.map Prod.fst, s) :: bs⟩

/-- All variances are positive. -/
def Sound (l : Leaf) : Prop := 0 < l.q ∧ ∀ b ∈ l.bs, 0 < b.2

end Leaf

private theorem draws_proper {l : Leaf} (h : l.Sound) (xs : List ℝ) : Proper (draws n xs l.bs) := fun b hb => by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
  show (0 : ℝ) ≤ (a.2 : ℝ)
  exact_mod_cast (h.2 a ha).le

private theorem every_sound {g : Poly → Option Poly} : ∀ {bs bs' : List (List Poly × ℚ)}, every (fun b => (every g b.1).map (·, b.2)) bs = some bs' →
    (∀ b ∈ bs, 0 < b.2) → ∀ b ∈ bs', 0 < b.2
  | [], _, e, _ => by cases e; exact fun _ h => by cases h
  | b :: bs, _, e, p => by
    obtain ⟨b', hb, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hb
    obtain ⟨bs', hs, rfl⟩ := Option.map_eq_some_iff.1 e
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact p b List.mem_cons_self
    · exact every_sound hs (fun b hb => p b (List.mem_cons_of_mem _ hb)) x hx

namespace Leaf

private theorem behind_law (f : (Fin n → ℝ) → Option ℝ) (b : Option ℝ) (l : Leaf) (z y : ℝ) (xs : List ℝ) : l.behind.law f b (z :: y :: xs) = l.law f b (z :: xs) := by
  have row (ps : List Poly) : place n (z :: y :: xs) (ps.map raise) = place n (z :: xs) ps := funext fun i => by
    show eval _ ((ps.map raise).getD i (raise [])) = _
    rw [at_map]; exact raise_value z y xs _
  have all (bs : List (List Poly × ℚ)) : draws n (z :: y :: xs) (bs.map fun b => (b.1.map raise, b.2)) = draws n (z :: xs) bs := by
    unfold draws
    rw [List.map_map]
    exact List.map_congr_left fun b _ => congrArg (·, (b.2 : ℝ)) (row b.1)
  obtain ⟨k, q, m, r, c, bs⟩ := l
  have w : (behind ⟨k, q, m, r, c, bs⟩).weight (z :: y :: xs) = weight ⟨k, q, m, r, c, bs⟩ (z :: xs) := congrArg (fun e => _ * Real.exp e) (raise_value z y xs r)
  unfold law
  rw [w]
  cases c with
  | none => rfl
  | some c => exact congrArg (Value.mul _) (congrArg₂ (spread f) (all bs) (row c))

private theorem behind_sound {l : Leaf} (h : l.Sound) : l.behind.Sound := ⟨h.1, fun b hb => by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb; exact h.2 a ha⟩

private theorem put_law (f : (Fin n → ℝ) → Option ℝ) (b : Option ℝ) {t : Poly} (xs : List ℝ) {l l' : Leaf} (h : l.put t = some l') :
    l.law f b (eval xs t :: xs) = l'.law f b xs := by
  obtain ⟨k, q, m, r, c, bs⟩ := l
  obtain ⟨r', hr, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨bs', hs, h⟩ := Option.bind_eq_some_iff.1 h
  cases c with
  | none =>
    cases h
    unfold law weight test
    simp only [plug_value t xs hr]
  | some c =>
    obtain ⟨c', hc, rfl⟩ := Option.map_eq_some_iff.1 h
    unfold law weight test
    simp only [plug_value t xs hr, place_every (n := n) (plug_value t xs) hc, draws_every (n := n) (plug_value t xs) hs]

private theorem put_sound {t : Poly} {l l' : Leaf} (h : l.put t = some l') (p : l.Sound) : l'.Sound := by
  obtain ⟨k, q, m, r, c, bs⟩ := l
  obtain ⟨r', hr, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨bs', hs, h⟩ := Option.bind_eq_some_iff.1 h
  have := every_sound hs p.2
  cases c with
  | none => cases h; exact ⟨p.1, this⟩
  | some c => obtain ⟨c', hc, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨p.1, this⟩

private theorem put_constant {t : Poly} {l l' : Leaf} (h : l.put t = some l') : l'.k = l.k := by
  obtain ⟨k, q, m, r, c, bs⟩ := l
  obtain ⟨r', _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨bs', _, h⟩ := Option.bind_eq_some_iff.1 h
  cases c with
  | none => cases h; rfl
  | some c => obtain ⟨c', _, rfl⟩ := Option.map_eq_some_iff.1 h; rfl

private theorem drawn_constant {k : ℝ} {e : Poly} {l l' : Leaf} (h : l.drawn k e = some l') : l'.k = k * l.k := by
  obtain ⟨k', q, m, r, c, bs⟩ := l
  obtain ⟨E, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨a, _, h⟩ := Option.bind_eq_some_iff.1 h
  by_cases neg : 0 ≤ a
  · rw [if_pos neg] at h; cases h
  rw [if_neg neg] at h
  cases c with
  | none => cases h; rfl
  | some c =>
    obtain ⟨C, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨bs', _, rfl⟩ := Option.map_eq_some_iff.1 h; rfl

private theorem times_law (f : (Fin n → ℝ) → Option ℝ) (b : Option ℝ) (k : ℝ) (e : Poly) (l : Leaf) (xs : List ℝ) :
    Value.mul (some (k * Real.exp (eval xs e))) (l.law f b xs) = (l.times k e).law f b xs := by
  have w : (l.times k e).weight xs = k * Real.exp (eval xs e) * l.weight xs := by
    unfold times weight
    simp only [eval, RealTerm.add_value, Real.exp_add]; ring
  show Value.mul _ (Value.mul _ (l.test f b xs)) = Value.mul (some ((l.times k e).weight xs)) (l.test f b xs)
  rw [w]
  cases l.test f b xs with
  | none => rfl
  | some t => exact congrArg some (mul_assoc _ _ _).symm

end Leaf

/-- A draw around `m`, with a factor. -/
private theorem centred {s m w : ℝ} (T : ℝ → Option ℝ) (ok : w ≠ 0 ∨ ∃ y, Affine.expect 0 s T = some y) :
    partialIntegral volume (fun z => Value.mul (some w) (Value.mul (some (pdf 0 s (z - m))) (T (z - m)))) = Value.mul (some w) (Affine.expect 0 s T) := by
  have t := StepSource.partialIntegral_translate (-m) fun u => Value.mul (some w) (Value.mul (some (pdf 0 s u)) (T u))
  refine Eq.trans t ?_
  rcases ok with h | ⟨y, h⟩
  · rw [partialIntegral_scale_nonzero volume w h]; rfl
  · exact partialIntegral_scale_defined volume w (fun u => Value.mul (some (pdf 0 s u)) (T u)) ⟨y, h⟩

private theorem square_pdf {s : ℝ} (hs : 0 < s) (u : ℝ) : Real.exp (-(2 * s)⁻¹ * u ^ 2) = Real.sqrt (2 * Real.pi * s) * pdf 0 s u := by
  unfold pdf
  rw [mul_inv_cancel_left₀ (Real.sqrt_pos.2 (by positivity)).ne', sub_zero]

/-- The square completed in the innermost variable. -/
private theorem drawn_square (xs : List ℝ) {E : Poly × Poly × Poly} {a : ℚ} (ha : RealTerm.number E.1 = some a) (neg : ¬ 0 ≤ a)
    {e r : Poly} (hE : quadratic (RealTerm.add e r) = some E) (k k' : ℝ) (q : ℚ) (n : ℕ) :
    (0 : ℝ) < ((-2 * a)⁻¹ : ℚ) ∧ ∀ z : ℝ, k * Real.exp (eval (z :: xs) e) * (k' * Real.sqrt (q * Real.pi ^ n) * Real.exp (eval (z :: xs) r)) =
      k * k' * Real.sqrt ((q * (2 * (-2 * a)⁻¹) : ℚ) * Real.pi ^ (n + 1)) *
        Real.exp (eval xs (RealTerm.add E.2.2 (RealTerm.scaled [] ((-2 * a)⁻¹ / 2) (RealTerm.mul E.2.1 E.2.1)))) *
        pdf 0 ((-2 * a)⁻¹ : ℚ) (z - ((-2 * a)⁻¹ : ℚ) * eval xs E.2.1) := by
  have na : (a : ℝ) < 0 := by exact_mod_cast not_le.1 neg
  obtain ⟨s, hs⟩ : ∃ s : ℚ, s = (-2 * a)⁻¹ := ⟨_, rfl⟩
  have es : (s : ℝ) = (-2 * (a : ℝ))⁻¹ := by rw [hs]; push_cast; rfl
  have ps : (0 : ℝ) < s := by rw [es]; exact inv_pos.2 (by linarith)
  have sa : (a : ℝ) = -(2 * (s : ℝ))⁻¹ := by rw [es]; field_simp
  rw [← hs]
  refine ⟨ps, fun z => ?_⟩
  have h := quadratic_value z xs hE
  simp only [eval, RealTerm.add_value, RealTerm.scaled_value, RealTerm.mul_value, RealTerm.number_value _ ha, monomialValue] at h ⊢
  have root : Real.sqrt ((q * (2 * s) : ℚ) * Real.pi ^ (n + 1)) = Real.sqrt (q * Real.pi ^ n) * Real.sqrt (2 * Real.pi * s) := by
    rw [← Real.sqrt_mul' _ (by positivity)]
    congr 1; push_cast; ring
  have sq : RealTerm.value (variableAt (z :: xs)) e + RealTerm.value (variableAt (z :: xs)) r =
      RealTerm.value (variableAt xs) E.2.2 + (s / 2 : ℚ) * 1 * (RealTerm.value (variableAt xs) E.2.1 * RealTerm.value (variableAt xs) E.2.1) +
        -(2 * s : ℝ)⁻¹ * (z - s * RealTerm.value (variableAt xs) E.2.1) ^ 2 := by
    rw [h, sa]; push_cast; field_simp; ring
  rw [root]
  calc _ = k * k' * Real.sqrt (q * Real.pi ^ n) * (Real.exp (RealTerm.value (variableAt (z :: xs)) e) * Real.exp (RealTerm.value (variableAt (z :: xs)) r)) := by ring
    _ = _ := by rw [← Real.exp_add, sq, Real.exp_add, square_pdf ps]; ring

namespace Leaf

private theorem drawn_law (f : (Fin n → ℝ) → Option ℝ) (b : Option ℝ) {k : ℝ} {e : Poly} (xs : List ℝ) {l l' : Leaf} (h : l.drawn k e = some l') (hl : l.Sound) :
    l'.Sound ∧ (k * l.k ≠ 0 ∨ (∃ y, l'.test f b xs = some y) →
      partialIntegral volume (fun z => Value.mul (some (k * Real.exp (eval (z :: xs) e))) (l.law f b (z :: xs))) = l'.law f b xs) := by
  obtain ⟨k', q, m, r, c, bs⟩ := l
  obtain ⟨E, hE, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
  by_cases neg : 0 ≤ a
  · rw [if_pos neg] at h; cases h
  rw [if_neg neg] at h
  obtain ⟨ps, square⟩ := drawn_square xs ha neg hE k k' q m
  have sp : 0 < (-2 * a)⁻¹ := by exact_mod_cast ps
  have q0 : 0 < q * (2 * (-2 * a)⁻¹) := mul_pos hl.1 (mul_pos two_pos sp)
  obtain ⟨w, hw⟩ : ∃ w, w = k * k' * Real.sqrt ((q * (2 * (-2 * a)⁻¹) : ℚ) * Real.pi ^ (m + 1)) *
      Real.exp (eval xs (RealTerm.add E.2.2 (RealTerm.scaled [] ((-2 * a)⁻¹ / 2) (RealTerm.mul E.2.1 E.2.1)))) := ⟨_, rfl⟩
  have nonzero : k * k' ≠ 0 → w ≠ 0 := fun h => by
    have : (0 : ℝ) < ((q * (2 * (-2 * a)⁻¹) : ℚ) : ℝ) := by exact_mod_cast q0
    rw [hw]
    exact mul_ne_zero (mul_ne_zero h (Real.sqrt_pos.2 (by positivity)).ne') (Real.exp_pos _).ne'
  simp only [← hw] at square
  have row (z : ℝ) (t : Option ℝ) : Value.mul (some (k * Real.exp (eval (z :: xs) e))) (Value.mul (some (k' * Real.sqrt (q * Real.pi ^ m) * Real.exp (eval (z :: xs) r))) t) =
      Value.mul (some w) (Value.mul (some (pdf 0 ((-2 * a)⁻¹ : ℚ) (z - ((-2 * a)⁻¹ : ℚ) * eval xs E.2.1))) t) := by
    cases t with
    | none => rfl
    | some t => exact congrArg some ((mul_assoc _ _ _).symm.trans ((congrArg (· * t) (square z)).trans (mul_assoc _ _ _)))
  cases c with
  | none =>
    cases h
    refine ⟨⟨q0, fun _ h => by cases h⟩, fun ok => ?_⟩
    have c := Affine.constant 0 ps b
    refine Eq.trans (congrArg (partialIntegral volume) (funext fun z => row z b)) ((centred (fun _ => b) ?_).trans ?_)
    · exact ok.imp nonzero fun ⟨y, h⟩ => ⟨y, c.trans h⟩
    · rw [c, hw]; rfl
  | some c =>
    obtain ⟨C, hC, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨bs', hb, rfl⟩ := Option.map_eq_some_iff.1 h
    have sound := every_sound hb hl.2
    refine ⟨⟨q0, fun b hb => ?_⟩, fun ok => ?_⟩
    · rcases List.mem_cons.1 hb with rfl | hb
      · exact sp
      · exact sound b hb
    obtain ⟨T, hT⟩ : ∃ T : ℝ → Option ℝ, T = fun u => spread f (draws n xs bs') (moved (place n xs (C.map Prod.fst)) u
        (place n xs (C.map fun C => RealTerm.add (RealTerm.scaled [] (-2 * a)⁻¹ (RealTerm.mul C.1 E.2.1)) C.2))) := ⟨_, rfl⟩
    have ends : Affine.expect 0 ((-2 * a)⁻¹ : ℚ) T = test f b ⟨k * k', q * (2 * (-2 * a)⁻¹), m + 1, RealTerm.add E.2.2 (RealTerm.scaled [] ((-2 * a)⁻¹ / 2) (RealTerm.mul E.2.1 E.2.1)),
        some (C.map fun C => RealTerm.add (RealTerm.scaled [] (-2 * a)⁻¹ (RealTerm.mul C.1 E.2.1)) C.2), (C.map Prod.fst, (-2 * a)⁻¹) :: bs'⟩ xs := by
      show _ = Affine.predict 0 _ _
      rw [Affine.predict, if_neg ps.ne', hT]; rfl
    have moves (z : ℝ) : place n (z :: xs) c = moved (place n xs (C.map Prod.fst)) (z - ((-2 * a)⁻¹ : ℚ) * eval xs E.2.1)
        (place n xs (C.map fun C => RealTerm.add (RealTerm.scaled [] (-2 * a)⁻¹ (RealTerm.mul C.1 E.2.1)) C.2)) := funext fun i => by
      have h := every_at (R := fun c C => eval (z :: xs) c = eval xs C.1 * z + eval xs C.2) (split_value z xs) (d := []) (e := ([], []))
        (by simp [eval, RealTerm.value]) hC i
      show eval (z :: xs) (c.getD i []) = eval xs ((C.map Prod.fst).getD i (Prod.fst (([], []) : Poly × Poly))) * _ +
        eval xs ((C.map fun C => RealTerm.add (RealTerm.scaled [] (-2 * a)⁻¹ (RealTerm.mul C.1 E.2.1)) C.2).getD i
          ((fun C : Poly × Poly => RealTerm.add (RealTerm.scaled [] (-2 * a)⁻¹ (RealTerm.mul C.1 E.2.1)) C.2) ([], [])))
      rw [at_map, at_map, h]
      simp only [eval, RealTerm.add_value, RealTerm.scaled_value, RealTerm.mul_value, monomialValue, mul_one]; ring
    refine Eq.trans (congrArg (partialIntegral volume) (funext fun z => (?_ : _ = Value.mul (some w) (Value.mul (some (pdf 0 ((-2 * a)⁻¹ : ℚ) (z - ((-2 * a)⁻¹ : ℚ) * eval xs E.2.1)))
      (T (z - ((-2 * a)⁻¹ : ℚ) * eval xs E.2.1)))))) ((centred T ?_).trans ?_)
    · refine (row z _).trans ?_
      rw [hT]
      show Value.mul _ (Value.mul _ (spread f (draws n (z :: xs) bs) (place n (z :: xs) c))) = _
      rw [draws_every (n := n) (lower_value z xs) hb, moves]
    · exact ok.imp nonzero fun ⟨y, h⟩ => ⟨y, ends.trans h⟩
    · rw [ends, hw]; rfl

end Leaf

/-! The sum over the leaves. -/

/-- A test that has a mean under every normal law, and a value at failures. -/
def Tame (f : (Fin n → ℝ) → Option ℝ) (b : Option ℝ) : Prop := (∀ bs c, Proper bs → ∃ y, spread f bs c = some y) ∧ ∃ y, b = some y

private theorem Tame.test {f : (Fin n → ℝ) → Option ℝ} {b : Option ℝ} (h : Tame f b) {l : Leaf} (hl : l.Sound) (xs : List ℝ) : ∃ y, l.test f b xs = some y := by
  unfold Leaf.test
  cases l.c with
  | none => exact h.2
  | some c => exact h.1 _ _ (draws_proper hl xs)

def total (f : (Fin n → ℝ) → Option ℝ) (b : Option ℝ) (xs : List ℝ) : List Leaf → Option ℝ
  | [] => some 0
  | l :: ls => Value.add (l.law f b xs) (total f b xs ls)

private theorem add_zero_left (x : Option ℝ) : Value.add (some 0) x = x := by
  cases x with
  | none => rfl
  | some x => exact congrArg some (zero_add x)

private theorem add_zero_right (x : Option ℝ) : Value.add x (some 0) = x := by
  cases x with
  | none => rfl
  | some x => exact congrArg some (add_zero x)

private theorem add_assoc_value (x y z : Option ℝ) : Value.add (Value.add x y) z = Value.add x (Value.add y z) := by
  cases x <;> cases y <;> cases z <;> first | rfl | exact congrArg some (add_assoc _ _ _)

private theorem mul_add_value (w : ℝ) (x y : Option ℝ) : Value.mul (some w) (Value.add x y) = Value.add (Value.mul (some w) x) (Value.mul (some w) y) := by
  cases x <;> cases y <;> first | rfl | exact congrArg some (mul_add _ _ _)

variable (f : (Fin n → ℝ) → Option ℝ) (b : Option ℝ)

private theorem total_append (xs : List ℝ) (ks ls : List Leaf) : total f b xs (ks ++ ls) = Value.add (total f b xs ks) (total f b xs ls) := by
  induction ks with
  | nil => exact (add_zero_left _).symm
  | cons k ks ih => show Value.add _ (total f b xs (ks ++ ls)) = Value.add (Value.add _ _) _; rw [ih, add_assoc_value]

private theorem behind_total (z y : ℝ) (xs : List ℝ) (ls : List Leaf) : total f b (z :: y :: xs) (ls.map Leaf.behind) = total f b (z :: xs) ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih => exact congrArg₂ Value.add (l.behind_law f b z y xs) ih

private theorem put_total {t : Poly} (xs : List ℝ) : ∀ {ls ls' : List Leaf}, every (Leaf.put t) ls = some ls' → total f b (eval xs t :: xs) ls = total f b xs ls'
  | [], _, h => by cases h; rfl
  | l :: ls, _, h => by
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ys, hs, rfl⟩ := Option.map_eq_some_iff.1 h
    exact congrArg₂ Value.add (Leaf.put_law f b xs hy) (put_total xs hs)

private theorem times_total (k : ℝ) (e : Poly) (xs : List ℝ) (ls : List Leaf) :
    total f b xs (ls.map (Leaf.times k e)) = Value.mul (some (k * Real.exp (eval xs e))) (total f b xs ls) := by
  induction ls with
  | nil => exact (congrArg some (mul_zero _)).symm
  | cons l ls ih =>
    show Value.add _ (total f b xs (ls.map (Leaf.times k e))) = Value.mul _ (Value.add _ _)
    rw [ih, mul_add_value, l.times_law f b k e xs]

/-- Every leaf that a step leaves is sound. -/
private theorem every_leaf {g : Leaf → Option Leaf} (h : ∀ {l l'}, g l = some l' → l.Sound → l'.Sound) :
    ∀ {ls ls' : List Leaf}, every g ls = some ls' → (∀ l ∈ ls, l.Sound) → ∀ l ∈ ls', l.Sound
  | [], _, e, _ => by cases e; exact fun _ h => by cases h
  | l :: ls, _, e, p => by
    obtain ⟨y, hy, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨ys, hs, rfl⟩ := Option.map_eq_some_iff.1 e
    intro k hk
    rcases List.mem_cons.1 hk with rfl | hk
    · exact h hy (p l List.mem_cons_self)
    · exact every_leaf h hs (fun k hk => p k (List.mem_cons_of_mem _ hk)) k hk

variable {f b}

private theorem total_defined (tame : Tame f b) (xs : List ℝ) : ∀ {ls : List Leaf}, (∀ l ∈ ls, l.Sound) → ∃ y, total f b xs ls = some y
  | [], _ => ⟨0, rfl⟩
  | l :: ls, h => by
    obtain ⟨y, hy⟩ := tame.test (h l List.mem_cons_self) xs
    obtain ⟨z, hz⟩ := total_defined tame xs (ls := ls) fun k hk => h k (List.mem_cons_of_mem _ hk)
    exact ⟨_, by unfold total Leaf.law; rw [hy, hz]; rfl⟩

/-- Every leaf has an integral of its own. -/
private theorem drawn_total (tame : Tame f b) (k : ℝ) {e : Poly} (xs : List ℝ) : ∀ {ls ls' : List Leaf}, every (Leaf.drawn k e) ls = some ls' → (∀ l ∈ ls, l.Sound) →
    partialIntegral volume (fun z => Value.mul (some (k * Real.exp (eval (z :: xs) e))) (total f b (z :: xs) ls)) = total f b xs ls'
  | [], _, h, _ => by
    cases h
    show partialIntegral volume (fun z => some (_ * 0)) = some 0
    simp_rw [mul_zero]
    exact partialIntegral_zero volume
  | l :: ls, _, h, p => by
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ys, hs, rfl⟩ := Option.map_eq_some_iff.1 h
    have here := p l List.mem_cons_self
    have others := fun k hk => p k (List.mem_cons_of_mem _ hk)
    have sound := (Leaf.drawn_law f b xs hy here).1
    have one := (Leaf.drawn_law f b xs hy here).2 (Or.inr (tame.test sound xs))
    have rest := drawn_total tame k xs hs others
    obtain ⟨u, hu⟩ : ∃ u, y.law f b xs = some u := by
      obtain ⟨t, ht⟩ := tame.test sound xs
      exact ⟨_, by unfold Leaf.law; rw [ht]; rfl⟩
    obtain ⟨v, hv⟩ := total_defined tame xs (every_leaf (fun h s => (Leaf.drawn_law f b xs h s).1) hs others)
    have sum := partialIntegral_add_defined volume _ _ ⟨_, one.trans hu⟩ ⟨_, rest.trans hv⟩
    show _ = Value.add (y.law f b xs) (total f b xs ys)
    rw [← one, ← rest]
    refine Eq.trans (congrArg (partialIntegral volume) (funext fun z => ?_)) sum
    exact mul_add_value _ _ _

namespace Program

/-- The leaves of a program whose result is the innermost variable of the
leaves `ls`. The whole program can return a row (`r`) and fail (`m`). -/
def collapse : Program → Bool → Bool → List Leaf → Option (List Leaf)
  | point t, _, _, ls => t.poly.bind fun p => every (Leaf.put p) ls
  | row ts, r, _, _ => if r then (every Term.poly ts).map fun ps => [⟨1, 1, 0, [], some ps, []⟩] else none
  | draw w, _, _, ls => (sum w.exps).poly.bind fun e => every (Leaf.drawn w.k e) ls
  | bind d k, r, m, ls => (k.collapse r m (ls.map Leaf.behind)).bind (d.collapse false false)
  | add d e, r, m, ls => (d.collapse r m ls).bind fun xs => (e.collapse r m ls).map (xs ++ ·)
  | scale w d, r, m, ls => (sum w.exps).poly.bind fun e => (d.collapse r m ls).map (·.map (Leaf.times w.k e))
  | fail, _, m, _ => if m then some [Leaf.failure] else none
  | void, _, _, _ => some []

theorem pairing {α : Type} (d : Option (D ℝ)) (k : ℝ → Option (D α)) (f : α → Option ℝ) :
    ((bindValue d (some k)).bind fun a => integrate a f) = d.bind fun a => integrate a fun x => (k x).bind fun a => integrate a f := by
  cases d with
  | none => rfl
  | some d => exact integrate_bind d k f

private theorem behind_leaves {ls : List Leaf} (h : ∀ l ∈ ls, l.Sound) : ∀ l ∈ ls.map Leaf.behind, l.Sound := fun l hl => by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hl; exact Leaf.behind_sound (h k hk)

private theorem times_leaves {k : ℝ} {e : Poly} {ls : List Leaf} (h : ∀ l ∈ ls, l.Sound) : ∀ l ∈ ls.map (Leaf.times k e), l.Sound := fun l hl => by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl; exact h m hm

private theorem density (w : Weight) {e : Poly} (he : (sum w.exps).poly = some e) (xs : List ℝ) (g : ℝ → Option ℝ) :
    ((Convolution.law fun x => w.at (x :: xs)).bind fun a => integrate a g) = partialIntegral volume fun z => Value.mul (some (w.k * Real.exp (eval (z :: xs) e))) (g z) :=
  congrArg (partialIntegral volume) (funext fun z => by rw [← w.at_sum _ he]; rfl)

/-- The integral of a test that the leaves of a program are given. -/
private theorem collapse_total (tame : Tame f b) : ∀ (p : Program) {ls ls' : List Leaf}, p.collapse false false ls = some ls' → (∀ l ∈ ls, l.Sound) →
    (∀ l ∈ ls', l.Sound) ∧ ∀ xs, ((p.run xs).bind fun a => integrate a fun z => total f b (z :: xs) ls) = total f b xs ls' := by
  intro p
  induction p with
  | point t =>
    intro ls ls' h hp
    obtain ⟨t', ht, h⟩ := Option.bind_eq_some_iff.1 h
    refine ⟨every_leaf Leaf.put_sound h hp, fun xs => ?_⟩
    show total f b (t.denote xs :: xs) ls = _
    rw [RealTerm.poly_value xs t ht, put_total f b xs h]
  | row ts => intro _ _ h; cases h
  | draw w =>
    intro ls ls' h hp
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.1 h
    refine ⟨every_leaf (fun h s => (Leaf.drawn_law f b [] h s).1) h hp, fun xs => ?_⟩
    rw [← drawn_total tame w.k xs h hp]
    exact density w he xs _
  | bind d k ihd ihk =>
    intro ls ls' h hp
    obtain ⟨ms, hm, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨pm, vm⟩ := ihk hm (behind_leaves hp)
    obtain ⟨pl, vl⟩ := ihd h pm
    refine ⟨pl, fun xs => ?_⟩
    -- A total test, whose integral over the graph of the source is the same.
    have g (z : ℝ) : ∃ y, total f b (z :: xs) ls = some y := total_defined tame _ hp
    choose v hv using g
    rw [← vl xs]
    simp_rw [hv, ← vm, behind_total, hv]
    rw [run, GraphFibre.realBind_total, pairing]
  | add d e ihd ihe =>
    intro ls ls' h hp
    obtain ⟨xs, hx, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨px, vx⟩ := ihd hx hp
    obtain ⟨py, vy⟩ := ihe hy hp
    refine ⟨fun l hl => (List.mem_append.1 hl).elim (px l) (py l), fun vs => ?_⟩
    rw [run, integrate_addValue, vx, vy, total_append]
  | scale w d ih =>
    intro ls ls' h hp
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨px, vx⟩ := ih hx hp
    refine ⟨times_leaves px, fun vs => ?_⟩
    rw [run, integrate_scaleValue, vx, times_total, w.at_sum _ he]
  | fail => intro _ _ h; cases h
  | void => intro _ _ h _; cases h; exact ⟨fun _ h => (by cases h), fun _ => rfl⟩

private theorem unit_law (f : (Fin n → ℝ) → Option ℝ) (b : Option ℝ) (c : Option (List Poly)) (xs : List ℝ) :
    total f b xs [⟨1, 1, 0, [], c, []⟩] = Leaf.test f b ⟨1, 1, 0, [], c, []⟩ xs := by
  have w : Leaf.weight ⟨1, 1, 0, [], c, []⟩ xs = 1 := by simp [Leaf.weight, eval, RealTerm.value]
  show Value.add (Value.mul (some _) _) (some 0) = _
  rw [w, add_zero_right]
  cases Leaf.test f b ⟨1, 1, 0, [], c, []⟩ xs with
  | none => rfl
  | some t => exact congrArg some (one_mul t)

private theorem here_total (f : (Fin n → ℝ) → Option ℝ) (b : Option ℝ) (z : ℝ) (xs : List ℝ) : total f b (z :: xs) [Leaf.here] = f (rowOf n [z]) := by
  refine (unit_law f b _ _).trans (congrArg f (funext fun i => ?_))
  rw [rowOf_apply]
  show eval (z :: xs) (List.getD [[([(0, 1)], 1)]] i []) = _
  obtain ⟨i, _⟩ := i
  cases i with
  | zero => show eval (z :: xs) [([(0, 1)], 1)] = z; simp [eval, RealTerm.value, monomialValue, variableAt, RealTerm.atomAt]
  | succ i => rfl

private theorem row_total (f : (Fin n → ℝ) → Option ℝ) (b : Option ℝ) {ts : List Term} {ps : List Poly} (h : every Term.poly ts = some ps) (xs : List ℝ) :
    total f b xs [⟨1, 1, 0, [], some ps, []⟩] = f (rowOf n (ts.map fun t => t.denote xs)) := by
  refine (unit_law f b _ _).trans (congrArg f (funext fun i => ?_))
  rw [rowOf_apply]
  show eval xs (ps.getD i []) = (ts.map fun t => t.denote xs).getD i ((fun t : Term => t.denote xs) .zero)
  rw [at_map]
  exact (every_at (R := fun t p => Term.denote xs t = eval xs p) (RealTerm.poly_value xs _) (d := .zero) (e := []) rfl h i).symm

private theorem one_sound (c : Option (List Poly)) : ∀ l ∈ [(⟨1, 1, 0, [], c, []⟩ : Leaf)], l.Sound := fun l hl => by
  rw [List.mem_singleton.1 hl]; exact ⟨one_pos, fun _ h => by cases h⟩

/-- The integral of a test on the numbers that are returned. -/
private theorem run_total {f : (Fin 1 → ℝ) → Option ℝ} (tame : Tame f b) (p : Program) {ls : List Leaf} (h : p.collapse false false [Leaf.here] = some ls) (xs : List ℝ) :
    ((p.run xs).bind fun a => integrate a fun z => f (rowOf 1 [z])) = total f b xs ls := by
  have := (collapse_total tame p h (one_sound _)).2 xs
  simp_rw [here_total] at this
  exact this

/-- The same for results that stand in another type. -/
private theorem into_total {α : Type} (embed : (Fin n → ℝ) → α) (bad : Option α) (g : α → Option ℝ) {b : Option ℝ} (hb : ∀ a ∈ bad, g a = b) (tame : Tame (g ∘ embed) b) :
    ∀ (p : Program) {ls : List Leaf}, p.collapse true bad.isSome [Leaf.here] = some ls →
      (∀ l ∈ ls, l.Sound) ∧ ∀ xs, ((p.into embed bad xs).bind fun a => integrate a g) = total (g ∘ embed) b xs ls := by
  intro p
  induction p with
  | point t =>
    intro ls h
    obtain ⟨pl, v⟩ := collapse_total tame (.point t) (ls' := ls) h (one_sound _)
    refine ⟨pl, fun xs => ?_⟩
    rw [← v xs]
    exact (here_total (g ∘ embed) b _ xs).symm
  | row ts =>
    intro ls h
    obtain ⟨ps, hp, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨one_sound _, fun xs => (row_total (g ∘ embed) b hp xs).symm⟩
  | draw w =>
    intro ls h
    obtain ⟨pl, v⟩ := collapse_total tame (.draw w) (ls' := ls) h (one_sound _)
    refine ⟨pl, fun xs => ?_⟩
    rw [← v xs, into, pairing]
    simp_rw [here_total]; rfl
  | bind d k ihd ihk =>
    intro ls h
    obtain ⟨ms, hm, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨pm, vm⟩ := ihk (ls := ms) hm
    obtain ⟨pl, vl⟩ := collapse_total tame d h pm
    refine ⟨pl, fun xs => ?_⟩
    rw [← vl xs, into, pairing]
    simp_rw [← vm]
  | add d e ihd ihe =>
    intro ls h
    obtain ⟨xs, hx, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨px, vx⟩ := ihd hx
    obtain ⟨py, vy⟩ := ihe hy
    refine ⟨fun l hl => (List.mem_append.1 hl).elim (px l) (py l), fun vs => ?_⟩
    rw [into, integrate_addValue, vx, vy, total_append]
  | scale w d ih =>
    intro ls h
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨px, vx⟩ := ih hx
    refine ⟨times_leaves px, fun vs => ?_⟩
    rw [into, integrate_scaleValue, vx, times_total, w.at_sum _ he]
  | fail =>
    intro ls h
    cases bad with
    | none => cases h
    | some a => cases h; exact ⟨one_sound _, fun xs => (hb a rfl).trans (unit_law (g ∘ embed) b none xs).symm⟩
  | void =>
    intro ls h
    cases h
    refine ⟨fun _ h => (by cases h), fun _ => ?_⟩
    cases bad with
    | none => rfl
    | some a =>
      obtain ⟨y, hy⟩ := tame.2
      show Value.mul (some 0) (g a) = some 0
      rw [hb a rfl, hy]; exact congrArg some (zero_mul y)

/-! A program with one leaf. All of its tests agree with those of the leaf. -/

/-- A source of draws, for the leaf behind it. -/
def source : Program → Leaf → Option Leaf
  | point t, l => t.poly.bind fun p => l.put p
  | draw w, l => (sum w.exps).poly.bind fun e => l.drawn w.k e
  | scale w d, l => (sum w.exps).poly.bind fun e => (d.source l).map (Leaf.times w.k e)
  | _, _ => none

def gone : Program → Bool
  | void => true
  | _ => false

def only : Program → Bool → Option Leaf
  | point t, _ => (point t).source Leaf.here
  | row ts, r => if r then (every Term.poly ts).map fun ps => ⟨1, 1, 0, [], some ps, []⟩ else none
  | draw w, _ => (draw w).source Leaf.here
  | bind d k, r => (k.only r).bind d.source
  | add d e, r => if d.gone then e.only r else if e.gone then d.only r else none
  | scale w d, r => (sum w.exps).poly.bind fun e => (d.only r).map (Leaf.times w.k e)
  | _, _ => none

/-- The constants of all weights are positive. -/
def Positive : Program → Prop
  | draw w => 0 < w.k
  | bind d k => d.Positive ∧ k.Positive
  | add d e => d.Positive ∧ e.Positive
  | scale w d => 0 < w.k ∧ d.Positive
  | _ => True

private theorem source_law (f : (Fin n → ℝ) → Option ℝ) (b : Option ℝ) : ∀ (d : Program) {l l' : Leaf}, d.source l = some l' → l.Sound → 0 < l.k → d.Positive →
    l'.Sound ∧ 0 < l'.k ∧ ∀ xs, ((d.run xs).bind fun a => integrate a fun z => l.law f b (z :: xs)) = l'.law f b xs := by
  intro d
  induction d with
  | point t =>
    intro l l' h hl hk _
    obtain ⟨t', ht, h⟩ := Option.bind_eq_some_iff.1 h
    refine ⟨Leaf.put_sound h hl, Leaf.put_constant h ▸ hk, fun xs => ?_⟩
    show l.law f b (t.denote xs :: xs) = _
    rw [RealTerm.poly_value xs t ht]; exact Leaf.put_law f b xs h
  | draw w =>
    intro l l' h hl hk hw
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.1 h
    refine ⟨(Leaf.drawn_law f b [] h hl).1, Leaf.drawn_constant h ▸ mul_pos hw hk, fun xs => ?_⟩
    exact (density w he xs _).trans ((Leaf.drawn_law f b xs h hl).2 (Or.inl (mul_pos hw hk).ne'))
  | scale w d ih =>
    intro l l' h hl hk hp
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨g, k, v⟩ := ih hm hl hk hp.2
    refine ⟨g, mul_pos hp.1 k, fun xs => ?_⟩
    rw [run, integrate_scaleValue, v, w.at_sum _ he, Leaf.times_law]
  | row ts => intro _ _ h; cases h
  | bind d k _ _ => intro _ _ h; cases h
  | add d e _ _ => intro _ _ h; cases h
  | fail => intro _ _ h; cases h
  | void => intro _ _ h; cases h

private theorem gone_iff {p : Program} (h : p.gone = true) : p = .void := by
  cases p <;> first | rfl | cases h

private theorem unit_leaf (f : (Fin n → ℝ) → Option ℝ) (b : Option ℝ) (c : Option (List Poly)) (xs : List ℝ) :
    Leaf.law f b ⟨1, 1, 0, [], c, []⟩ xs = Leaf.test f b ⟨1, 1, 0, [], c, []⟩ xs :=
  (add_zero_right _).symm.trans (unit_law f b c xs)

private theorem here_law (f : (Fin n → ℝ) → Option ℝ) (b : Option ℝ) (z : ℝ) (xs : List ℝ) : Leaf.here.law f b (z :: xs) = f (rowOf n [z]) :=
  (add_zero_right _).symm.trans (here_total f b z xs)

/-- All tests of a program that has a value for its failures. -/
private theorem only_law {α : Type} (embed : (Fin n → ℝ) → α) (bad : Option α) (g : α → Option ℝ) (hb : ∀ a ∈ bad, ∃ b, g a = some b) (b : Option ℝ) :
    ∀ (p : Program) {l : Leaf}, p.only true = some l → p.Positive →
      l.Sound ∧ 0 < l.k ∧ ∀ xs, ((p.into embed bad xs).bind fun a => integrate a g) = l.law (g ∘ embed) b xs := by
  have empty (xs : List ℝ) : ((void.into embed bad xs).bind fun a => integrate a g) = some 0 := by
    cases bad with
    | none => rfl
    | some a =>
      obtain ⟨y, hy⟩ := hb a rfl
      show Value.mul (some 0) (g a) = some 0
      rw [hy]; exact congrArg some (zero_mul y)
  have good : Leaf.here.Sound := one_sound _ _ (List.mem_singleton.2 rfl)
  intro p
  induction p with
  | point t =>
    intro l h hp
    obtain ⟨s, k, v⟩ := source_law (g ∘ embed) b (.point t) h good one_pos hp
    refine ⟨s, k, fun xs => ?_⟩
    rw [← v xs]
    exact (here_law (g ∘ embed) b _ xs).symm
  | row ts =>
    intro l h _
    obtain ⟨ps, hp, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨one_sound _ _ (List.mem_singleton.2 rfl), one_pos, fun xs => ((add_zero_right _).symm.trans (row_total (g ∘ embed) b hp xs)).symm⟩
  | draw w =>
    intro l h hp
    obtain ⟨s, k, v⟩ := source_law (g ∘ embed) b (.draw w) h good one_pos hp
    refine ⟨s, k, fun xs => ?_⟩
    rw [← v xs, into, pairing]
    simp_rw [here_law]; rfl
  | bind d k _ ihk =>
    intro l h hp
    obtain ⟨m, hm, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨sm, km, vm⟩ := ihk hm hp.2
    obtain ⟨s, k, v⟩ := source_law (g ∘ embed) b d h sm km hp.1
    refine ⟨s, k, fun xs => ?_⟩
    rw [← v xs, into, pairing]
    simp_rw [vm]
  | add d e ihd ihe =>
    intro l h hp
    unfold only at h
    split_ifs at h with hd he
    · obtain ⟨s, k, v⟩ := ihe h hp.2
      refine ⟨s, k, fun xs => ?_⟩
      rw [gone_iff hd, into, integrate_addValue, v, empty, add_zero_left]
    · obtain ⟨s, k, v⟩ := ihd h hp.1
      refine ⟨s, k, fun xs => ?_⟩
      rw [gone_iff he, into, integrate_addValue, v, empty, add_zero_right]
  | scale w d ih =>
    intro l h hp
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨s, k, v⟩ := ih hm hp.2
    refine ⟨s, mul_pos hp.1 k, fun xs => ?_⟩
    rw [into, integrate_scaleValue, v, w.at_sum _ he, Leaf.times_law]
  | fail => intro _ h; cases h
  | void => intro _ h; cases h

/-- The same for the numbers that a program returns, and total tests. -/
private theorem only_run (g : ℝ → ℝ) (b : Option ℝ) : ∀ (p : Program) {l : Leaf}, p.only false = some l → p.Positive →
    l.Sound ∧ 0 < l.k ∧ ∀ xs, ((p.run xs).bind fun a => integrate a fun z => some (g z)) = l.law (fun x : Fin 1 → ℝ => some (g (x 0))) b xs := by
  have good : Leaf.here.Sound := one_sound _ _ (List.mem_singleton.2 rfl)
  intro p
  induction p with
  | point t =>
    intro l h hp
    obtain ⟨s, k, v⟩ := source_law (fun x : Fin 1 → ℝ => some (g (x 0))) b (.point t) h good one_pos hp
    refine ⟨s, k, fun xs => ?_⟩
    rw [← v xs]
    exact (here_law (fun x : Fin 1 → ℝ => some (g (x 0))) b _ xs).symm
  | row ts => intro _ h; cases h
  | draw w =>
    intro l h hp
    obtain ⟨s, k, v⟩ := source_law (fun x : Fin 1 → ℝ => some (g (x 0))) b (.draw w) h good one_pos hp
    refine ⟨s, k, fun xs => ?_⟩
    rw [← v xs]
    simp_rw [here_law]; rfl
  | bind d k _ ihk =>
    intro l h hp
    obtain ⟨m, hm, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨sm, km, vm⟩ := ihk hm hp.2
    obtain ⟨s, k, v⟩ := source_law (fun x : Fin 1 → ℝ => some (g (x 0))) b d h sm km hp.1
    refine ⟨s, k, fun xs => ?_⟩
    rw [← v xs, run, GraphFibre.realBind_total, pairing]
    simp_rw [vm]
  | add d e ihd ihe =>
    intro l h hp
    unfold only at h
    split_ifs at h with hd he
    · obtain ⟨s, k, v⟩ := ihe h hp.2
      refine ⟨s, k, fun xs => ?_⟩
      rw [gone_iff hd, run, integrate_addValue, v]
      exact add_zero_left _
    · obtain ⟨s, k, v⟩ := ihd h hp.1
      refine ⟨s, k, fun xs => ?_⟩
      rw [gone_iff he, run, integrate_addValue, v]
      exact add_zero_right _
  | scale w d ih =>
    intro l h hp
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨s, k, v⟩ := ih hm hp.2
    refine ⟨s, mul_pos hp.1 k, fun xs => ?_⟩
    rw [run, integrate_scaleValue, v, w.at_sum _ he, Leaf.times_law]
  | fail => intro _ h; cases h
  | void => intro _ h; cases h

/-! The constants of the leaves, in their order. -/

def constants : Program → List ℝ → List ℝ
  | point _, ks => ks
  | row _, _ => [1]
  | draw w, ks => ks.map (w.k * ·)
  | bind d k, ks => d.constants (k.constants ks)
  | add d e, ks => d.constants ks ++ e.constants ks
  | scale w d, ks => (d.constants ks).map (w.k * ·)
  | fail, _ => [1]
  | void, _ => []

private theorem every_constants {f : Leaf → Option Leaf} {g : ℝ → ℝ} (h : ∀ {l l'}, f l = some l' → l'.k = g l.k) :
    ∀ {ls ls' : List Leaf}, every f ls = some ls' → ls'.map Leaf.k = (ls.map Leaf.k).map g
  | [], _, e => by cases e; rfl
  | l :: ls, _, e => by
    obtain ⟨y, hy, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨ys, hs, rfl⟩ := Option.map_eq_some_iff.1 e
    show y.k :: ys.map Leaf.k = g l.k :: _
    rw [h hy, every_constants h hs]

theorem collapse_constants : ∀ (p : Program) {r m : Bool} {ls ls' : List Leaf}, p.collapse r m ls = some ls' → ls'.map Leaf.k = p.constants (ls.map Leaf.k) := by
  intro p
  induction p with
  | point t =>
    intro r m ls ls' h
    obtain ⟨t', _, h⟩ := Option.bind_eq_some_iff.1 h
    exact (every_constants (g := id) Leaf.put_constant h).trans (List.map_id _)
  | row ts =>
    intro r m ls ls' h
    unfold collapse at h
    split_ifs at h
    obtain ⟨ps, _, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
  | draw w =>
    intro r m ls ls' h
    obtain ⟨e, _, h⟩ := Option.bind_eq_some_iff.1 h
    exact every_constants Leaf.drawn_constant h
  | bind d k ihd ihk =>
    intro r m ls ls' h
    obtain ⟨ms, hm, h⟩ := Option.bind_eq_some_iff.1 h
    rw [ihd h, ihk hm, List.map_map]; rfl
  | add d e ihd ihe =>
    intro r m ls ls' h
    obtain ⟨xs, hx, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [List.map_append, ihd hx, ihe hy]; rfl
  | scale w d ih =>
    intro r m ls ls' h
    obtain ⟨e, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [constants, ← ih hx, List.map_map, List.map_map]; rfl
  | fail => intro r m _ _ h; cases m <;> cases h; rfl
  | void => intro _ _ _ _ h; cases h; rfl

private theorem source_constant : ∀ (d : Program) {l l' : Leaf}, d.source l = some l' → d.constants [l.k] = [l'.k] := by
  intro d
  induction d with
  | point t =>
    intro l l' h
    obtain ⟨t', _, h⟩ := Option.bind_eq_some_iff.1 h
    exact congrArg (fun k => [k]) (Leaf.put_constant h).symm
  | draw w =>
    intro l l' h
    obtain ⟨e, _, h⟩ := Option.bind_eq_some_iff.1 h
    exact congrArg (fun k => [k]) (Leaf.drawn_constant h).symm
  | scale w d ih =>
    intro l l' h
    obtain ⟨e, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [constants, ih hm]; rfl
  | row ts => intro _ _ h; cases h
  | bind d k _ _ => intro _ _ h; cases h
  | add d e _ _ => intro _ _ h; cases h
  | fail => intro _ _ h; cases h
  | void => intro _ _ h; cases h

private theorem only_constant : ∀ (p : Program) {r : Bool} {l : Leaf}, p.only r = some l → p.constants [1] = [l.k] := by
  intro p
  induction p with
  | point t => intro r l h; exact source_constant (.point t) (l := Leaf.here) h
  | draw w => intro r l h; exact source_constant (.draw w) (l := Leaf.here) h
  | row ts =>
    intro r l h
    unfold only at h
    split_ifs at h
    obtain ⟨ps, _, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
  | bind d k _ ihk =>
    intro r l h
    obtain ⟨m, hm, h⟩ := Option.bind_eq_some_iff.1 h
    rw [constants, ihk hm, source_constant d h]
  | add d e ihd ihe =>
    intro r l h
    unfold only at h
    split_ifs at h with hd he
    · rw [gone_iff hd, constants, ihe h]; rfl
    · rw [gone_iff he, constants, ihd h]; rfl
  | scale w d ih =>
    intro r l h
    obtain ⟨e, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [constants, ih hm]; rfl
  | fail => intro _ _ h; cases h
  | void => intro _ _ h; cases h

end Program

/-! Covariances. -/

/-- The covariance of two entries. -/
def entry : List (List Poly × ℚ) → ℕ → ℕ → Poly
  | [], _, _ => []
  | b :: bs, i, j => RealTerm.add (RealTerm.scaled [] b.2 (RealTerm.mul (b.1.getD i []) (b.1.getD j []))) (entry bs i j)

/-- All of them, from the diagonal on. -/
def covariances (n : ℕ) (bs : List (List Poly × ℚ)) : List (List Poly) :=
  (List.range n).map fun i => (List.range (n - i)).map fun j => entry bs i (i + j)

def matrixOf (n : ℕ) (V : List (List ℝ)) : Fin n → Fin n → ℝ := fun i j => (V.getD (min i.1 j.1) []).getD (max i.1 j.1 - min i.1 j.1) 0

private theorem entry_value (xs : List ℝ) (i j : Fin n) : ∀ bs : List (List Poly × ℚ), eval xs (entry bs i j) = cov (draws n xs bs) i j
  | [] => rfl
  | b :: bs => by
    show eval xs (RealTerm.add _ _) = (b.2 : ℝ) * (eval xs (b.1.getD i []) * eval xs (b.1.getD j [])) + cov (draws n xs bs) i j
    rw [← entry_value xs i j bs]
    simp only [eval, RealTerm.add_value, RealTerm.scaled_value, RealTerm.mul_value, monomialValue, mul_one]

private theorem range_at {β : Type} (g : ℕ → β) (d : β) {n i : ℕ} (h : i < n) : ((List.range n).map g).getD i d = g i := by
  simp [List.getD_eq_getElem?_getD, h]

private theorem matrix_value (xs : List ℝ) (bs : List (List Poly × ℚ)) : matrixOf n ((covariances n bs).map (·.map (eval xs))) = cov (draws n xs bs) := by
  have upper (i j : Fin n) (h : i.1 ≤ j.1) : (((covariances n bs).map (·.map (eval xs))).getD i []).getD (j - i) 0 = cov (draws n xs bs) i j := by
    unfold covariances
    rw [show ([] : List ℝ) = (fun l : List Poly => l.map (eval xs)) [] from rfl, at_map, range_at _ _ i.2,
      show (0 : ℝ) = eval xs [] from rfl, at_map, range_at _ _ (Nat.sub_lt_sub_right h j.2), Nat.add_sub_cancel' h]
    exact entry_value xs i j bs
  funext i j
  unfold matrixOf
  rcases le_total i.1 j.1 with h | h
  · rw [min_eq_left h, max_eq_right h]; exact upper i j h
  · rw [min_eq_right h, max_eq_left h, upper j i h, cov_comm]

/-! What is said of a program. -/

/-- A weight, and the centre and the covariances of a row, or a failure. -/
structure Part where
  w : ℝ
  place : Option (List ℝ × List (List ℝ))

def value (G : List ℝ → List (List ℝ) → ℝ) (b : ℝ) : List Part → ℝ
  | [] => 0
  | p :: ps => p.w * (match p.place with | some c => G c.1 c.2 | none => b) + value G b ps

/-- A test with its means under all normal laws. -/
def Means (f : (Fin n → ℝ) → Option ℝ) (G : (Fin n → ℝ) → (Fin n → Fin n → ℝ) → ℝ) : Prop := ∀ bs c, Proper bs → spread f bs c = some (G c (cov bs))

variable {α : Type} {embed : (Fin n → ℝ) → α} {bad : Option α}

/-- The law is a sum of normal laws with weights, for bounded measurable tests
and for means. -/
def Mixed (embed : (Fin n → ℝ) → α) (bad : Option α) (d : Option (D α)) (ps : List Part) : Prop := ∀ (f : α → Option ℝ) (G : (Fin n → ℝ) → (Fin n → Fin n → ℝ) → ℝ) (b : ℝ),
  Means (f ∘ embed) G → (∀ a ∈ bad, f a = some b) → (d.bind fun a => integrate a f) = some (value (fun c V => G (rowOf n c) (matrixOf n V)) b ps)

/-- The draws of a row as they are written. -/
def tracks (n : ℕ) (bs : List (List ℝ × ℝ)) : List ((Fin n → ℝ) × ℝ) := bs.map fun b => (rowOf n b.1, b.2)

/-- The law is `w` times that of a row around `c` which the draws `bs` move,
for every total test. -/
def Drawn (embed : (Fin n → ℝ) → α) (bad : Option α) (d : Option (D α)) (w : ℝ) (c : List ℝ) (bs : List (List ℝ × ℝ)) : Prop :=
  0 < w ∧ Proper (tracks n bs) ∧ ∀ (g : (Fin n → ℝ) → ℝ) (f : α → Option ℝ), (∀ x, f (embed x) = some (g x)) → (∀ a ∈ bad, ∃ b, f a = some b) →
    (d.bind fun a => integrate a f) = Value.mul (some w) (spread (some ∘ g) (tracks n bs) (rowOf n c))

/-- A leaf as it is written: its weight is `k·√(q·πⁿ)·exp r`. -/
structure Key where
  q : ℚ
  n : ℕ
  r : Term
  c : Option (List Term)
  v : List (List Term)

/-- The terms have these polynomials. -/
def agree : List Term → List Poly → Bool
  | [], [] => true
  | t :: ts, p :: ps => decide (t.poly = some p) && agree ts ps
  | _, _ => false

def agrees : List (List Term) → List (List Poly) → Bool
  | [], [] => true
  | t :: ts, p :: ps => agree t p && agrees ts ps
  | _, _ => false

private theorem agree_value (xs : List ℝ) : ∀ {ts : List Term} {ps : List Poly}, agree ts ps = true → ts.map (Term.denote xs) = ps.map (eval xs)
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | t :: ts, p :: ps, h => by
    simp only [agree, Bool.and_eq_true, decide_eq_true_eq] at h
    exact congrArg₂ List.cons (RealTerm.poly_value xs t h.1) (agree_value xs h.2)

private theorem agrees_value (xs : List ℝ) : ∀ {ts : List (List Term)} {ps : List (List Poly)}, agrees ts ps = true → ts.map (·.map (Term.denote xs)) = ps.map (·.map (eval xs))
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | t :: ts, p :: ps, h => by
    simp only [agrees, Bool.and_eq_true] at h
    exact congrArg₂ List.cons (agree_value xs h.1) (agrees_value xs h.2)

private theorem row_value (xs : List ℝ) (ps : List Poly) : rowOf n (ps.map (eval xs)) = place n xs ps := funext fun i => by
  rw [rowOf_apply]; exact at_map (eval xs) [] ps i

namespace Key

def fits (n : ℕ) (k : Key) (l : Leaf) : Bool := decide (l.q = k.q) && decide (l.n = k.n) && decide (k.r.poly = some l.r) &&
  match k.c, l.c with
  | some c, some ps => agree c ps && agrees k.v (covariances n l.bs)
  | none, none => true
  | _, _ => false

def weight (k : Key) (c : ℝ) (xs : List ℝ) : ℝ := c * Real.sqrt (k.q * Real.pi ^ k.n) * Real.exp (k.r.denote xs)

def place (k : Key) (xs : List ℝ) : Option (List ℝ × List (List ℝ)) := k.c.map fun c => (c.map (Term.denote xs), k.v.map (·.map (Term.denote xs)))

private theorem fits_spec {k : Key} {l : Leaf} (h : k.fits n l = true) (xs : List ℝ) : l.weight xs = k.weight l.k xs ∧
    (l.c = none ∧ k.place xs = none ∨ ∃ ps, l.c = some ps ∧ k.place xs = some (ps.map (eval xs), (covariances n l.bs).map (·.map (eval xs)))) := by
  obtain ⟨q, m, r, c, v⟩ := k
  obtain ⟨k', q', m', r', c', bs⟩ := l
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨rfl, rfl⟩, hr⟩, hc⟩ := h
  refine ⟨by rw [Leaf.weight, Key.weight, eval, ← RealTerm.poly_value xs r hr], ?_⟩
  cases c <;> cases c'
  · exact Or.inl ⟨rfl, rfl⟩
  · cases hc
  · cases hc
  · rename_i c ps
    rw [Bool.and_eq_true] at hc
    exact Or.inr ⟨ps, rfl, congrArg some (Prod.ext (agree_value xs hc.1) (agrees_value xs hc.2))⟩

end Key

def all (n : ℕ) : List Key → List Leaf → Bool
  | [], [] => true
  | k :: ks, l :: ls => k.fits n l && all n ks ls
  | _, _ => false

/-- The weights and the places of the leaves are those of the parts. -/
def Shown (xs : List ℝ) : List ℝ → List Key → List Part → Prop
  | [], [], [] => True
  | c :: cs, k :: ks, p :: ps => k.weight c xs = p.w ∧ k.place xs = p.place ∧ Shown xs cs ks ps
  | _, _, _ => False

private theorem shown_total {f : (Fin n → ℝ) → Option ℝ} {G : (Fin n → ℝ) → (Fin n → Fin n → ℝ) → ℝ} (hG : Means f G) (b : ℝ) (xs : List ℝ) :
    ∀ (ls : List Leaf) (ks : List Key) (ps : List Part), (∀ l ∈ ls, l.Sound) → all n ks ls = true → Shown xs (ls.map Leaf.k) ks ps →
      total f (some b) xs ls = some (value (fun c V => G (rowOf n c) (matrixOf n V)) b ps)
  | [], [], [], _, _, _ => rfl
  | l :: ls, k :: ks, p :: ps, sound, h, s => by
    simp only [all, Bool.and_eq_true] at h
    obtain ⟨w, c⟩ := Key.fits_spec h.1 xs
    unfold total Leaf.law
    rw [shown_total hG b xs ls ks ps (fun k hk => sound k (List.mem_cons_of_mem _ hk)) h.2 s.2.2, w, s.1]
    show _ = some (p.w * (match p.place with | some c => _ | none => b) + _)
    rw [← s.2.1]
    rcases c with ⟨hl, hk⟩ | ⟨c, hl, hk⟩
    · rw [hk, Leaf.test, hl]; rfl
    · rw [hk, Leaf.test, hl]
      show Value.add (Value.mul _ (spread f (draws n xs l.bs) (place n xs c))) _ = _
      rw [hG _ _ (draws_proper (sound l List.mem_cons_self) xs)]
      show some (_ * G _ _ + _) = some (_ * G (rowOf n (c.map (eval xs))) (matrixOf n _) + _)
      rw [row_value, matrix_value]
  | [], [], _ :: _, _, _, h => h.elim
  | [], _ :: _, _, _, h, _ => by cases h
  | _ :: _, [], _, _, h, _ => by cases h
  | _ :: _, _ :: _, [], _, _, h => h.elim

/-- The number in a row with one entry. -/
def number (x : Fin 1 → ℝ) : ℝ := x 0

namespace Program

/-- The leaves of a program are those that are written. A program that returns
rows is `r`, and one that can fail `m`. -/
def fits (p : Program) (n : ℕ) (r m : Bool) (ks : List Key) : Bool := match p.collapse r m [Leaf.here] with
  | some ls => all n ks ls
  | none => false

private theorem fits_spec {p : Program} {r m : Bool} {ks : List Key} (h : p.fits n r m ks = true) : ∃ ls, p.collapse r m [Leaf.here] = some ls ∧ all n ks ls = true := by
  unfold fits at h
  cases hp : p.collapse r m [Leaf.here] with
  | none => rw [hp] at h; cases h
  | some ls => rw [hp] at h; exact ⟨ls, rfl, h⟩

private theorem means_tame {f : (Fin n → ℝ) → Option ℝ} {G : (Fin n → ℝ) → (Fin n → Fin n → ℝ) → ℝ} (h : Means f G) (b : ℝ) : Tame f (some b) :=
  ⟨fun bs c hb => ⟨_, h bs c hb⟩, b, rfl⟩

/-- A program that returns numbers is the sum of its leaves. -/
theorem mixed (xs : List ℝ) (p : Program) (ks : List Key) {ps : List Part} {d : Option (D ℝ)} (h : d = p.run xs) (fit : p.fits 1 false false ks = true)
    (shown : Shown xs (p.constants [1]) ks ps) : Mixed number none d ps := fun f G b hG _ => by
  obtain ⟨ls, hp, ha⟩ := fits_spec fit
  have sound := (collapse_total (means_tame hG b) p hp (one_sound _)).1
  rw [h, ← shown_total hG b xs ls ks ps sound ha (collapse_constants p hp ▸ shown)]
  exact run_total (means_tame hG b) p hp xs

/-- The same where the results stand in another type. -/
theorem mixed_into (embed : (Fin n → ℝ) → α) (bad : Option α) (xs : List ℝ) (p : Program) (ks : List Key) {ps : List Part} {d : Option (D α)} (h : d = p.into embed bad xs)
    (fit : p.fits n true bad.isSome ks = true) (shown : Shown xs (p.constants [1]) ks ps) : Mixed embed bad d ps := fun f G b hG hb => by
  obtain ⟨ls, hp, ha⟩ := fits_spec fit
  obtain ⟨sound, law⟩ := into_total embed bad f hb (means_tame hG b) p hp
  rw [h, law xs, shown_total hG b xs ls ks ps sound ha (collapse_constants p hp ▸ shown)]

end Program

/-! The draws of a program with one leaf, in one form. -/

/-- A draw that moves the row. A factor that all slopes have, the number in
front or a common expression, stands in the variance. -/
def canon (b : List Poly × ℚ) : Option (List Poly × Poly) := match b.1.find? (fun p => !p.isEmpty) with
  | none => none
  | some p => some (match RealTerm.number p with
    | some a => if a = 0 then (b.1, RealTerm.constant b.2) else (b.1.map (RealTerm.scaled [] a⁻¹), RealTerm.constant (a * a * b.2))
    | none => if b.1.all (fun q => q.isEmpty || decide (q = p)) then
        (b.1.map (fun q => if q.isEmpty then [] else RealTerm.constant 1), RealTerm.scaled [] b.2 (RealTerm.mul p p))
      else (b.1, RealTerm.constant b.2))

private theorem at_or {β : Type} (d : β) : ∀ (l : List β) (i : ℕ), l.getD i d = d ∨ l.getD i d ∈ l
  | [], _ => Or.inl rfl
  | _ :: _, 0 => Or.inr List.mem_cons_self
  | _ :: l, i + 1 => (at_or d l i).imp id (List.mem_cons_of_mem _)

private theorem canon_spec (n : ℕ) (xs : List ℝ) (b : List Poly × ℚ) : (canon b = none ∧ ∀ i : Fin n, place n xs b.1 i = 0) ∨
    ∃ b' a, canon b = some b' ∧ (∀ i : Fin n, place n xs b.1 i = a * place n xs b'.1 i) ∧ eval xs b'.2 = a * a * (b.2 : ℝ) := by
  have keep : (∀ i : Fin n, place n xs b.1 i = 1 * place n xs b.1 i) ∧ eval xs (RealTerm.constant b.2) = 1 * 1 * (b.2 : ℝ) :=
    ⟨fun _ => (one_mul _).symm, by rw [eval, RealTerm.constant_value, one_mul, one_mul]⟩
  unfold canon
  cases h : b.1.find? (fun p => !p.isEmpty) with
  | none =>
    refine Or.inl ⟨rfl, fun i => ?_⟩
    have empty := List.find?_eq_none.1 h
    show eval xs (b.1.getD i []) = 0
    rcases at_or [] b.1 i with h | h
    · rw [h]; rfl
    · have := empty _ h
      rw [Bool.not_eq_true, Bool.not_eq_false', List.isEmpty_iff] at this
      rw [this]; rfl
  | some p =>
    refine Or.inr ?_
    dsimp only
    cases hn : RealTerm.number p with
    | some a =>
      dsimp only
      split_ifs with h0
      · exact ⟨_, 1, rfl, keep⟩
      have a0 : (a : ℝ) ≠ 0 := by exact_mod_cast h0
      refine ⟨_, a, rfl, fun i => ?_, ?_⟩
      · show eval xs (b.1.getD i []) = _ * eval xs ((b.1.map (RealTerm.scaled [] a⁻¹)).getD i (RealTerm.scaled [] a⁻¹ []))
        rw [at_map]
        simp only [eval, RealTerm.scaled_value, monomialValue, mul_one, Rat.cast_inv]
        rw [mul_inv_cancel_left₀ a0]
      · simp only [eval, RealTerm.constant_value, Rat.cast_mul]
    | none =>
      dsimp only
      split_ifs with hall
      · refine ⟨_, eval xs p, rfl, fun i => ?_, ?_⟩
        · show eval xs (b.1.getD i []) = _ * eval xs ((b.1.map (fun q : Poly => if q.isEmpty then [] else RealTerm.constant 1)).getD i
            ((fun q : Poly => if q.isEmpty then [] else RealTerm.constant 1) []))
          rw [at_map]
          rcases at_or [] b.1 i with h | h
          · rw [h]; exact (mul_zero _).symm
          · have := List.all_eq_true.1 hall _ h
            rcases Bool.or_eq_true_iff.1 this with e | e
            · rw [List.isEmpty_iff.1 e]; exact (mul_zero _).symm
            · rw [of_decide_eq_true e]
              split_ifs with e
              · rw [List.isEmpty_iff.1 e]; exact (mul_zero _).symm
              · rw [show eval xs (RealTerm.constant 1) = 1 by simp [eval, RealTerm.constant_value], mul_one]
        · simp only [eval, RealTerm.scaled_value, RealTerm.mul_value, monomialValue, mul_one]; ring
      · exact ⟨_, 1, rfl, keep⟩

private theorem canon_spread (f : (Fin n → ℝ) → Option ℝ) (xs : List ℝ) : ∀ bs : List (List Poly × ℚ), (∀ b ∈ bs, 0 < b.2) →
    Proper ((bs.filterMap canon).map fun b => (place n xs b.1, eval xs b.2)) ∧
      ∀ c, spread f (draws n xs bs) c = spread f ((bs.filterMap canon).map fun b => (place n xs b.1, eval xs b.2)) c
  | [], _ => ⟨fun _ h => (by cases h), fun _ => rfl⟩
  | b :: bs, h => by
    obtain ⟨p, v⟩ := canon_spread f xs bs fun b hb => h b (List.mem_cons_of_mem _ hb)
    have pos : (0 : ℝ) < b.2 := by exact_mod_cast h b List.mem_cons_self
    rcases canon_spec n xs b with ⟨hb, z⟩ | ⟨b', a, hb, z, e⟩
    · rw [List.filterMap_cons_none hb]
      refine ⟨p, fun c => ?_⟩
      show Affine.predict 0 (b.2 : ℝ) (fun u => spread f (draws n xs bs) (moved (place n xs b.1) u c)) = _
      have still (u : ℝ) : moved (place n xs b.1) u c = c := funext fun i => by unfold moved; rw [z, zero_mul, zero_add]
      simp_rw [still, v]
      exact predict_constant pos.le _
    · rw [List.filterMap_cons_some hb]
      refine ⟨fun x hx => ?_, fun c => ?_⟩
      · rcases List.mem_cons.1 hx with rfl | hx
        · show 0 ≤ eval xs b'.2
          rw [e]; exact mul_nonneg (mul_self_nonneg a) pos.le
        · exact p x hx
      show Affine.predict 0 (b.2 : ℝ) (fun u => spread f (draws n xs bs) (moved (place n xs b.1) u c)) =
        Affine.predict 0 (eval xs b'.2) (fun u => spread f _ (moved (place n xs b'.1) u c))
      have moves (u : ℝ) : moved (place n xs b.1) u c = moved (place n xs b'.1) (a * u) c := funext fun i => by unfold moved; rw [z]; ring
      simp_rw [moves, v]
      rw [e, ← sq]
      exact predict_scaled pos.le a fun u => spread f _ (moved (place n xs b'.1) u c)

/-- A leaf as it is written, with its draws. -/
structure Track where
  q : ℚ
  n : ℕ
  r : Term
  c : List Term
  bs : List (List Term × Term)

namespace Track

def draws : List (List Term × Term) → List (List Poly × Poly) → Bool
  | [], [] => true
  | t :: ts, p :: ps => agree t.1 p.1 && decide (t.2.poly = some p.2) && draws ts ps
  | _, _ => false

def fits (k : Track) (l : Leaf) : Bool := decide (l.q = k.q) && decide (l.n = k.n) && decide (k.r.poly = some l.r) &&
  match l.c with
  | some c => agree k.c c && draws k.bs (l.bs.filterMap canon)
  | none => false

def weight (k : Track) (c : ℝ) (xs : List ℝ) : ℝ := c * Real.sqrt (k.q * Real.pi ^ k.n) * Real.exp (k.r.denote xs)

def place (k : Track) (xs : List ℝ) : List ℝ × List (List ℝ × ℝ) := (k.c.map (Term.denote xs), k.bs.map fun b => (b.1.map (Term.denote xs), b.2.denote xs))

private theorem draws_value (n : ℕ) (xs : List ℝ) : ∀ {ts : List (List Term × Term)} {ps : List (List Poly × Poly)}, draws ts ps = true →
    tracks n (ts.map fun b => (b.1.map (Term.denote xs), b.2.denote xs)) = ps.map fun b => (Normal.place n xs b.1, eval xs b.2)
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | t :: ts, p :: ps, h => by
    simp only [draws, Bool.and_eq_true, decide_eq_true_eq] at h
    refine congrArg₂ List.cons (Prod.ext ?_ (RealTerm.poly_value xs _ h.1.2)) (draws_value n xs h.2)
    exact (congrArg (rowOf n) (agree_value xs h.1.1)).trans (row_value xs p.1)

private theorem fits_spec {k : Track} {l : Leaf} (h : k.fits l = true) (sound : l.Sound) (positive : 0 < l.k) (n : ℕ) (xs : List ℝ) :
    0 < k.weight l.k xs ∧ Proper (tracks n (k.place xs).2) ∧ ∀ (f : (Fin n → ℝ) → Option ℝ) b,
      l.law f b xs = Value.mul (some (k.weight l.k xs)) (spread f (tracks n (k.place xs).2) (rowOf n (k.place xs).1)) := by
  obtain ⟨q, m, r, c, bs⟩ := k
  obtain ⟨k', q', m', r', c', bs'⟩ := l
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨rfl, rfl⟩, hr⟩, hc⟩ := h
  cases c' with
  | none => cases hc
  | some c' =>
    rw [Bool.and_eq_true] at hc
    have w : Leaf.weight ⟨k', q', m', r', some c', bs'⟩ xs = weight ⟨q', m', r, c, bs⟩ k' xs := by
      rw [Leaf.weight, weight, eval, ← RealTerm.poly_value xs r hr]
    have e := draws_value n xs hc.2
    refine ⟨?_, ?_, fun f b => ?_⟩
    · have : (0 : ℝ) < q' := by exact_mod_cast sound.1
      exact mul_pos (mul_pos positive (Real.sqrt_pos.2 (by positivity))) (Real.exp_pos _)
    · rw [show tracks n (place ⟨q', m', r, c, bs⟩ xs).2 = _ from e]
      exact (canon_spread (n := n) (fun _ => none) xs bs' sound.2).1
    · rw [Leaf.law, w, show tracks n (place ⟨q', m', r, c, bs⟩ xs).2 = _ from e, ← (canon_spread f xs bs' sound.2).2,
        show rowOf n (place ⟨q', m', r, c, bs⟩ xs).1 = Normal.place n xs c' from (congrArg (rowOf n) (agree_value xs hc.1)).trans (row_value xs c')]
      rfl

end Track

namespace Program

def settles (p : Program) (r : Bool) (k : Track) : Bool := match p.only r with
  | some l => k.fits l
  | none => false

private theorem settles_spec {p : Program} {r : Bool} {k : Track} (h : p.settles r k = true) : ∃ l, p.only r = some l ∧ k.fits l = true := by
  unfold settles at h
  cases hp : p.only r with
  | none => rw [hp] at h; cases h
  | some l => rw [hp] at h; exact ⟨l, rfl, h⟩

variable {c w : ℝ} {cs : List ℝ} {bs : List (List ℝ × ℝ)}

/-- A program with one leaf that returns numbers. -/
theorem drawn (xs : List ℝ) (p : Program) (k : Track) {d : Option (D ℝ)} (h : d = p.run xs) (fit : p.settles false k = true) (pos : p.Positive)
    (hc : p.constants [1] = [c]) (hw : k.weight c xs = w) (hk : k.place xs = (cs, bs)) : Drawn number none d w cs bs := by
  obtain ⟨l, hp, hl⟩ := settles_spec fit
  obtain ⟨sound, positive, -⟩ := only_run (fun _ => 0) none p hp pos
  obtain ⟨w0, proper, law⟩ := Track.fits_spec hl sound positive 1 xs
  have e : l.k = c := (List.cons.inj ((only_constant p hp).symm.trans hc)).1
  rw [e, hw] at w0 law
  rw [hk] at proper law
  refine ⟨w0, proper, fun g f hf _ => ?_⟩
  have run := (only_run (fun z => g (rowOf 1 [z])) none p hp pos).2.2 xs
  have e₁ : f = fun z => some (g (rowOf 1 [z])) := funext fun z => hf (rowOf 1 [z])
  have e₂ : (fun x : Fin 1 → ℝ => some (g (rowOf 1 [x 0]))) = some ∘ g := funext fun x => congrArg (fun y => some (g y)) (funext fun i => by rw [Subsingleton.elim i 0]; rfl)
  rw [h, e₁, run, law, e₂]

/-- The same where the results stand in another type. -/
theorem drawn_into (embed : (Fin n → ℝ) → α) (bad : Option α) (xs : List ℝ) (p : Program) (k : Track) {d : Option (D α)} (h : d = p.into embed bad xs)
    (fit : p.settles true k = true) (pos : p.Positive) (hc : p.constants [1] = [c]) (hw : k.weight c xs = w) (hk : k.place xs = (cs, bs)) : Drawn embed bad d w cs bs := by
  obtain ⟨l, hp, hl⟩ := settles_spec fit
  obtain ⟨sound, positive, -⟩ := only_law embed bad (fun _ => some 0) (fun _ _ => ⟨0, rfl⟩) none p hp pos
  obtain ⟨w0, proper, law⟩ := Track.fits_spec hl sound positive n xs
  have e : l.k = c := (List.cons.inj ((only_constant p hp).symm.trans hc)).1
  rw [e, hw] at w0 law
  rw [hk] at proper law
  refine ⟨w0, proper, fun g f hf hb => ?_⟩
  rw [h, (only_law embed bad f hb none p hp pos).2.2 xs, law, show f ∘ embed = some ∘ g from funext hf]

end Program

/-! What is shown, and what follows for the program. -/

private theorem mul_one_left (x : Option ℝ) : Value.mul (some 1) x = x := by
  cases x with
  | none => rfl
  | some x => exact congrArg some (one_mul x)

/-- A test of the results without the failures. -/
private theorem success_test {β : Type} (d : Option (D (D β))) (f : β → Option ℝ) :
    ((bindValue d (some some)).bind fun a => integrate a f) = d.bind fun a => integrate a fun y => integrate y f := by
  cases d with
  | none => rfl
  | some d => exact integrate_bind d some f

private theorem image_test {β γ : Type} (d : Option (D β)) (g : β → γ) (f : γ → Option ℝ) :
    ((bindValue d (some fun x => some (.dirac (g x)))).bind fun a => integrate a f) = d.bind fun a => integrate a fun x => f (g x) := by
  cases d with
  | none => rfl
  | some d => exact integrate_bind d _ f

private theorem failure_test {β : Type} (d : Option (D β)) (e : ℝ) (f : D β → Option ℝ) :
    ((withFailure d e).bind fun a => integrate a f) =
      Value.add (d.bind fun a => integrate a fun x => f (.dirac x)) (Value.mul (some e) (f .zero)) := by
  rw [withFailure, integrate_addValue, image_test]; rfl

/-- What holds for every entry of a row. -/
def Each : (n : ℕ) → (Fin n → Prop) → Prop
  | 0, _ => True
  | n + 1, P => P 0 ∧ Each n fun i => P i.succ

private theorem Each.get : ∀ {n : ℕ} {P : Fin n → Prop}, Each n P → ∀ i, P i
  | 0, _, _, i => i.elim0
  | _ + 1, _, h, i => Fin.cases h.1 (fun i => h.2.get i) i

private theorem one_row (x : Fin 1 → ℝ) : ImageEq.singleton (number x) = x := funext fun i => by rw [Subsingleton.elim i 0]; rfl

namespace Drawn
variable {β : Type} {d e : Option (D α)} {w : ℝ} {c : List ℝ} {bs : List (List ℝ × ℝ)} {m v : ℝ}

theorem bell (hv : 0 < v) : Drawn number none (Convolution.law (pdf m v)) 1 [m] [([1], v)] := by
  refine ⟨one_pos, fun b hb => ?_, fun g f hf _ => ?_⟩
  · rw [List.mem_singleton.1 hb]; exact hv.le
  have e := Affine.change_axis 0 m hv one_ne_zero f
  simp only [mul_zero, zero_add, one_pow, one_mul] at e
  rw [mul_one_left]
  refine e.symm.trans ?_
  show _ = Affine.predict 0 v (fun u => some (g (moved (rowOf 1 [1]) u (rowOf 1 [m]))))
  rw [Affine.predict, if_neg hv.ne']
  refine congrArg (Affine.expect 0 v) (funext fun u => ?_)
  rw [← hf]
  exact congrArg f (congrArg (· + m) (one_mul u).symm)

theorem atom : Drawn number none (some (.dirac m)) 1 [m] [] := ⟨one_pos, fun _ h => (by cases h), fun _ _ hf _ => (hf (rowOf 1 [m])).trans (mul_one_left _).symm⟩

theorem scaled (hw : 0 < w) (h : Drawn embed bad d 1 c bs) : Drawn embed bad (scaleValue (some w) d) w c bs :=
  ⟨hw, h.2.1, fun g f hf hb => by rw [integrate_scaleValue, h.2.2 g f hf hb, mul_one_left]⟩

theorem marked {embed : (Fin n → ℝ) → β} {d : Option (D β)} (h : Drawn embed none d w c bs) :
    Drawn (Presentation.dirac ∘ embed) (some .zero) (withFailure d 0) w c bs :=
  ⟨h.1, h.2.1, fun g f hf hb => by
    obtain ⟨b, hb⟩ := hb _ rfl
    rw [failure_test, hb, h.2.2 g _ hf fun _ h => by cases h]
    exact (congrArg (Value.add _) (congrArg some (zero_mul b))).trans (add_zero_right _)⟩

theorem row {d : Option (D ℝ)} (h : Drawn number none d w c bs) : Drawn id none (ImageEq.image ImageEq.singleton d) w c bs :=
  ⟨h.1, h.2.1, fun g f hf _ => (image_test d _ _).trans (h.2.2 g _ (fun x => by rw [one_row]; exact hf x) fun _ h => by cases h)⟩

theorem success {embed : (Fin n → ℝ) → β} {d : Option (D (D β))} (h : Drawn (Presentation.dirac ∘ embed) (some .zero) d w c bs) :
    Drawn embed none (bindValue d (some some)) w c bs :=
  ⟨h.1, h.2.1, fun g f hf _ => by rw [success_test, h.2.2 g _ hf fun a ha => by cases ha; exact ⟨0, rfl⟩]⟩

private theorem test (h : Drawn embed bad d w c bs) (f : α → ℝ) :
    (d.bind fun a => integrate a fun x => some (f x)) = Value.mul (some w) (spread (some ∘ fun x => f (embed x)) (tracks n bs) (rowOf n c)) :=
  h.2.2 _ _ (fun _ => rfl) fun a _ => ⟨f a, rfl⟩

theorem mass (h : Drawn embed bad d w c bs) : massValue d = some w := by
  refine (h.test fun _ => 1).trans ?_
  rw [show (some ∘ fun _ : Fin n → ℝ => (1 : ℝ)) = fun _ => some 1 from rfl, spread_one _ _ h.2.1]
  exact congrArg some (mul_one w)

theorem total (h : Drawn embed bad d w c bs) (shown : Drawn embed bad e w c bs) : TotalEq d e := fun f => (h.test f).trans (shown.test f).symm

/-- The law under the condition that the program returns. -/
theorem normalized (h : Drawn embed bad d w c bs) (shown : Drawn embed bad e 1 c bs) : Normalized d e :=
  ⟨w, h.1, h.mass, fun f => by
    rw [integrate_scaleValue, h.test f, shown.test f, mul_one_left]
    cases spread _ (tracks n bs) (rowOf n c) with
    | none => rfl
    | some t => exact congrArg some (inv_mul_cancel_left₀ h.1.ne' t)⟩

/-- The integral of an entry of the results. -/
private theorem moment (h : Drawn embed bad d w c bs) (i : Fin n) {f : α → ℝ} (hf : ∀ x, f (embed x) = x i) :
    (d.bind fun a => integrate a fun x => some (f x)) = some (w * rowOf n c i) := by
  rw [h.test f, show (some ∘ fun x => f (embed x)) = fun x => some (x i) from funext fun x => congrArg some (hf x), spread_entry i _ _ h.2.1]; rfl

theorem mean {d : Option (D ℝ)} (h : Drawn number none d w [m] bs) : ConditionalMean d (fun x => x) m := ⟨w, h.1, h.mass, h.moment 0 fun _ => rfl⟩
theorem means {d : Option (D (Fin n → ℝ))} (h : Drawn id none d w c bs) (i : Fin n) : ConditionalMean d (fun x => x i) (rowOf n c i) := ⟨w, h.1, h.mass, h.moment i fun _ => rfl⟩

theorem raw {d : Option (D ℝ)} (h : Drawn number none d w [m] bs) {u : ℝ} (e : w * m = u) : RawIntegral d (fun x => x) u := (h.moment 0 fun _ => rfl).trans (congrArg some e)
theorem raws {d : Option (D (Fin n → ℝ))} (h : Drawn id none d w c bs) {u : Fin n → ℝ} (e : Each n fun i => w * rowOf n c i = u i) (i : Fin n) : RawIntegral d (fun x => x i) (u i) :=
  (h.moment i fun _ => rfl).trans (congrArg some (e.get i))

/-- One law of a sum. -/
theorem mixed {V : List (List ℝ)} (h : Drawn embed bad d w c bs) (e : matrixOf n V = cov (tracks n bs)) : Mixed embed bad d [⟨w, some (c, V)⟩] := fun f G b hG hb => by
  have total (x : Fin n → ℝ) : f (embed x) = some (G x (cov [])) := hG [] x fun _ h => by cases h
  rw [h.2.2 _ f total fun a ha => ⟨b, hb a ha⟩, ← show f ∘ embed = some ∘ fun x => G x (cov []) from funext total, hG _ _ h.2.1, ← e]
  exact congrArg some (add_zero _).symm

theorem mixed_bell {d : Option (D α)} {embed : (Fin 1 → ℝ) → α} (h : Drawn embed bad d w [m] [([1], v)]) : Mixed embed bad d [⟨w, some ([m], [[v]])⟩] :=
  h.mixed (funext fun i => funext fun j => by
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    show v = v * (1 * 1) + 0
    ring)

theorem mixed_atom {d : Option (D α)} {embed : (Fin 1 → ℝ) → α} (h : Drawn embed bad d w [m] []) : Mixed embed bad d [⟨w, some ([m], [[0]])⟩] :=
  h.mixed (funext fun i => funext fun j => by rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; rfl)

end Drawn

private theorem value_append (G : List ℝ → List (List ℝ) → ℝ) (b : ℝ) (ps qs : List Part) : value G b (ps ++ qs) = value G b ps + value G b qs := by
  induction ps with
  | nil => exact (zero_add _).symm
  | cons p ps ih => show _ + value G b (ps ++ qs) = _ + _ + _; rw [ih, add_assoc]

/-- All weights over a common denominator. -/
def over (z : ℝ) (ps : List Part) : List Part := ps.map fun p => ⟨p.w / z, p.place⟩

private theorem value_over (G : List ℝ → List (List ℝ) → ℝ) (b z : ℝ) (ps : List Part) : value G b (over z ps) = value G b ps / z := by
  induction ps with
  | nil => exact (zero_div z).symm
  | cons p ps ih => show p.w / z * _ + value G b (over z ps) = (_ + _) / z; rw [ih, add_div, div_mul_eq_mul_div]

/-- The parts that are no failures. -/
def live : List Part → List Part
  | [] => []
  | ⟨w, some c⟩ :: ps => ⟨w, some c⟩ :: live ps
  | ⟨_, none⟩ :: ps => live ps

private theorem value_live (G : List ℝ → List (List ℝ) → ℝ) (b : ℝ) : ∀ ps : List Part, value G b (live ps) = value G 0 ps
  | [] => rfl
  | ⟨w, some c⟩ :: ps => congrArg (w * G c.1 c.2 + ·) (value_live G b ps)
  | ⟨w, none⟩ :: ps => by
    show value G b (live ps) = w * 0 + value G 0 ps
    rw [value_live G b ps, mul_zero, zero_add]

end Normal

/-! The relations of laws on rows, for bounded measurable tests: under the
condition that the program returns, and with marks for its results. -/
section
variable {α : Type} [MeasurableSpace α]

def ImageNormalized (d e : Option (D α)) : Prop := ∃ z, 0 < z ∧ massValue d = some z ∧ ImageEq (scaleValue (some z⁻¹) d) e

def MarkedImageEq (d e : Option (D (D α))) : Prop := ∀ f : D α → ℝ, Measurable (fun x => f (.dirac x)) → (∃ C, ∀ x, ‖f (.dirac x)‖ ≤ C) →
  (d.bind fun a => integrate a fun x => some (f x)) = e.bind fun a => integrate a fun x => some (f x)

theorem MarkedImageEq.mass {d e : Option (D (D α))} (h : MarkedImageEq d e) : massValue d = massValue e :=
  h (fun _ => 1) measurable_const ⟨‖(1 : ℝ)‖, fun _ => le_rfl⟩

def MarkedImageNormalized (d e : Option (D (D α))) : Prop := ∃ z, 0 < z ∧ massValue d = some z ∧ MarkedImageEq (scaleValue (some z⁻¹) d) e

end

namespace Normal
variable {n : ℕ} {α : Type} {embed : (Fin n → ℝ) → α} {bad : Option α}

namespace Mixed
variable {β : Type} {d e : Option (D α)} {ps qs : List Part}

theorem add (h : Mixed embed bad d ps) (k : Mixed embed bad e qs) : Mixed embed bad (addValue d e) (ps ++ qs) := fun f G b hG hb => by
  rw [integrate_addValue, h f G b hG hb, k f G b hG hb, value_append]; rfl

/-- One law with a weight. -/
theorem part (w : ℝ) {c : List ℝ × List (List ℝ)} (h : Mixed embed bad d [⟨1, some c⟩]) : Mixed embed bad (scaleValue (some w) d) [⟨w, some c⟩] := fun f G b hG hb => by
  rw [integrate_scaleValue, h f G b hG hb]
  show some (w * (1 * _ + 0)) = some (w * _ + 0)
  rw [one_mul, add_zero, add_zero]

theorem nothing : Mixed embed bad (some .zero) [] := fun _ _ _ _ _ => rfl

theorem marked {embed : (Fin n → ℝ) → β} {d : Option (D β)} (w : ℝ) (h : Mixed embed none d ps) :
    Mixed (Presentation.dirac ∘ embed) (some .zero) (withFailure d w) (ps ++ [⟨w, none⟩]) := fun f G b hG hb => by
  rw [failure_test, hb _ rfl, h _ G b hG (fun _ h => by cases h), value_append]
  show some (_ + w * b) = some (_ + (w * b + 0))
  rw [add_zero]

theorem succeeded {embed : (Fin n → ℝ) → β} {d : Option (D β)} (h : Mixed embed none d ps) : Mixed (Presentation.dirac ∘ embed) (some .zero) (withFailure d 0) ps := fun f G b hG hb => by
  rw [failure_test, hb _ rfl, h _ G b hG fun _ h => by cases h]
  show some (_ + 0 * b) = _
  rw [zero_mul, add_zero]

theorem row {d : Option (D ℝ)} (h : Mixed number none d ps) : Mixed id none (ImageEq.image ImageEq.singleton d) ps := fun f G b hG _ =>
  (image_test d _ _).trans (h _ G b (fun bs c hb => (congrArg (spread · bs c) (funext fun x => congrArg f (one_row x))).trans (hG bs c hb)) fun _ h => by cases h)

theorem success {embed : (Fin n → ℝ) → β} {d : Option (D (D β))} (h : Mixed (Presentation.dirac ∘ embed) (some .zero) d ps) : Mixed embed none (bindValue d (some some)) (live ps) :=
  fun f G b hG _ => by rw [success_test, value_live, h _ G 0 hG fun a ha => by cases ha; rfl]

private theorem bounded (h : Mixed embed bad d ps) (f : α → ℝ) (hf : Measurable fun x => f (embed x)) (hb : ∃ C, ∀ x, ‖f (embed x)‖ ≤ C) (b : ℝ) (fb : ∀ a ∈ bad, f a = b) :
    (d.bind fun a => integrate a fun x => some (f x)) = some (value (fun c V => average (fun x => f (embed x)) (rowOf n c) (matrixOf n V)) b ps) :=
  h _ (average fun x => f (embed x)) b (fun bs c hp => spread_average _ hf hb bs c hp) fun a ha => congrArg some (fb a ha)

private theorem bad_value (bad : Option α) (f : α → ℝ) : ∃ b, ∀ a ∈ bad, f a = b := by
  cases bad with
  | none => exact ⟨0, fun _ h => by cases h⟩
  | some a => exact ⟨f a, fun _ h => by cases h; rfl⟩

/-- The program and the law that is shown agree on bounded measurable tests. -/
theorem same (h : Mixed embed bad d ps) (shown : Mixed embed bad e qs) (agree : ∀ G b, value G b ps = value G b qs) (f : α → ℝ)
    (hf : Measurable fun x => f (embed x)) (hb : ∃ C, ∀ x, ‖f (embed x)‖ ≤ C) :
    (d.bind fun a => integrate a fun x => some (f x)) = e.bind fun a => integrate a fun x => some (f x) := by
  obtain ⟨b, fb⟩ := bad_value bad f
  rw [h.bounded f hf hb b fb, shown.bounded f hf hb b fb, agree]

theorem mass (h : Mixed embed bad d ps) : massValue d = some (value (fun _ _ => 1) 1 ps) :=
  h _ (fun _ _ => 1) 1 (fun bs c hp => spread_one bs c hp) fun _ _ => rfl

/-- The same under the condition that the program returns. -/
theorem conditioned (h : Mixed embed bad d ps) (shown : Mixed embed bad e qs) (positive : 0 < value (fun _ _ => 1) 1 ps)
    (agree : ∀ G b, value G b ps = value (fun _ _ => 1) 1 ps * value G b qs) : ∃ z, 0 < z ∧ massValue d = some z ∧ ∀ f : α → ℝ,
      (Measurable fun x => f (embed x)) → (∃ C, ∀ x, ‖f (embed x)‖ ≤ C) →
      ((scaleValue (some z⁻¹) d).bind fun a => integrate a fun x => some (f x)) = e.bind fun a => integrate a fun x => some (f x) := by
  refine ⟨_, positive, h.mass, fun f hf hb => ?_⟩
  obtain ⟨b, fb⟩ := bad_value bad f
  rw [integrate_scaleValue, h.bounded f hf hb b fb, shown.bounded f hf hb b fb, agree _ b]
  exact congrArg some (inv_mul_cancel_left₀ positive.ne' _)

/-- The same where the weights that are shown have a common denominator. -/
theorem shared (z : ℝ) (h : Mixed embed bad d ps) (shown : Mixed embed bad e (over z qs)) (nonzero : z ≠ 0) (positive : 0 < value (fun _ _ => 1) 1 ps)
    (agree : ∀ G b, value G b ps * z = value (fun _ _ => 1) 1 ps * value G b qs) : ∃ z, 0 < z ∧ massValue d = some z ∧ ∀ f : α → ℝ,
      (Measurable fun x => f (embed x)) → (∃ C, ∀ x, ‖f (embed x)‖ ≤ C) →
      ((scaleValue (some z⁻¹) d).bind fun a => integrate a fun x => some (f x)) = e.bind fun a => integrate a fun x => some (f x) :=
  h.conditioned shown positive fun G b => by rw [value_over, ← mul_div_assoc, ← agree, mul_div_cancel_right₀ _ nonzero]

/-- The integral of an entry of the results. -/
private theorem moment (h : Mixed embed none d ps) (i : Fin n) {f : α → ℝ} (hf : ∀ x, f (embed x) = x i) :
    (d.bind fun a => integrate a fun x => some (f x)) = some (value (fun c _ => rowOf n c i) 0 ps) :=
  h _ (fun c _ => c i) 0 (fun bs c hp => (congrArg (spread · bs c) (funext fun x => congrArg some (hf x))).trans (spread_entry i bs c hp)) fun _ h => by cases h

theorem raw {d : Option (D ℝ)} (h : Mixed number none d ps) {u : ℝ} (e : value (fun c _ => rowOf 1 c 0) 0 ps = u) : RawIntegral d (fun x => x) u :=
  (h.moment 0 fun _ => rfl).trans (congrArg some e)

theorem raws {d : Option (D (Fin n → ℝ))} (h : Mixed id none d ps) {u : Fin n → ℝ} (e : Each n fun i => value (fun c _ => rowOf n c i) 0 ps = u i) (i : Fin n) :
    RawIntegral d (fun x => x i) (u i) :=
  (h.moment i fun _ => rfl).trans (congrArg some (e.get i))

theorem mean {d : Option (D ℝ)} (h : Mixed number none d ps) (positive : 0 < value (fun _ _ => 1) 1 ps) {u : ℝ}
    (e : value (fun c _ => rowOf 1 c 0) 0 ps = value (fun _ _ => 1) 1 ps * u) : ConditionalMean d (fun x => x) u :=
  ⟨_, positive, h.mass, h.raw e⟩

theorem means {d : Option (D (Fin n → ℝ))} (h : Mixed id none d ps) (positive : 0 < value (fun _ _ => 1) 1 ps) {u : Fin n → ℝ}
    (e : Each n fun i => value (fun c _ => rowOf n c i) 0 ps = value (fun _ _ => 1) 1 ps * u i) (i : Fin n) : ConditionalMean d (fun x => x i) (u i) :=
  ⟨_, positive, h.mass, h.raws (u := fun i => value (fun _ _ => 1) 1 ps * u i) e i⟩

/-- The means `num/z` of the entries. -/
theorem ratios {d : Option (D (Fin n → ℝ))} (z : ℝ) (num : List ℝ) (h : Mixed id none d ps) (nonzero : z ≠ 0) (positive : 0 < value (fun _ _ => 1) 1 ps) {u : Fin n → ℝ}
    (e : Each n fun i => value (fun c _ => rowOf n c i) 0 ps * z = value (fun _ _ => 1) 1 ps * rowOf n num i ∧ u i = rowOf n num i / z) (i : Fin n) :
    ConditionalMean d (fun x => x i) (u i) := by
  refine ⟨_, positive, h.mass, (h.moment i fun _ => rfl).trans (congrArg some ?_)⟩
  rw [(e.get i).2, ← mul_div_assoc, ← (e.get i).1, mul_div_cancel_right₀ _ nonzero]

theorem ratio {d : Option (D ℝ)} (z : ℝ) (h : Mixed number none d ps) (nonzero : z ≠ 0) (positive : 0 < value (fun _ _ => 1) 1 ps) {u : ℝ}
    (e : value (fun c _ => rowOf 1 c 0) 0 ps * z = value (fun _ _ => 1) 1 ps * u) : ConditionalMean d (fun x => x) (u / z) :=
  h.mean positive (by rw [← mul_div_assoc, ← e, mul_div_cancel_right₀ _ nonzero])

/-! One part alone, whose weight is the mass. -/
section
variable {w : ℝ} {c : Option (List ℝ × List (List ℝ))}

private theorem weight_alone (hw : 0 < w) : 0 < value (fun _ _ => 1) 1 [⟨w, c⟩] := by
  cases c <;> simpa [value] using hw

theorem single (h : Mixed embed bad d [⟨w, c⟩]) (hw : 0 < w) (shown : Mixed embed bad e [⟨1, c⟩]) : ∃ z, 0 < z ∧ massValue d = some z ∧ ∀ f : α → ℝ,
      (Measurable fun x => f (embed x)) → (∃ C, ∀ x, ‖f (embed x)‖ ≤ C) →
      ((scaleValue (some z⁻¹) d).bind fun a => integrate a fun x => some (f x)) = e.bind fun a => integrate a fun x => some (f x) :=
  h.conditioned shown (weight_alone hw) fun G b => by cases c <;> simp [value]

theorem centre {d : Option (D ℝ)} {m : ℝ} {V : List (List ℝ)} (h : Mixed number none d [⟨w, some ([m], V)⟩]) (hw : 0 < w) : ConditionalMean d (fun x => x) m :=
  h.mean (weight_alone hw) (by simp [value, rowOf])

theorem centres {d : Option (D (Fin n → ℝ))} {m : List ℝ} {V : List (List ℝ)} (h : Mixed id none d [⟨w, some (m, V)⟩]) (hw : 0 < w) (i : Fin n) :
    ConditionalMean d (fun x => x i) (rowOf n m i) :=
  ⟨_, weight_alone hw, h.mass, (h.moment i fun _ => rfl).trans (congrArg some (by simp [value]))⟩

end

/-! The relations of the laws on real numbers, whose results have a mark. -/
section
variable {mark : ℝ → α} {bad : Option α}

private theorem entries {f : α → ℝ} (hf : Measurable fun x => f (mark x)) : Measurable fun x : Fin 1 → ℝ => f ((mark ∘ number) x) := hf.comp (measurable_pi_apply 0)

private theorem limits {f : α → ℝ} (hb : ∃ C, ∀ x, ‖f (mark x)‖ ≤ C) : ∃ C, ∀ x : Fin 1 → ℝ, ‖f ((mark ∘ number) x)‖ ≤ C := ⟨hb.choose, fun _ => hb.choose_spec _⟩

theorem number_same (mark : ℝ → α) (h : Mixed (mark ∘ number) bad d ps) (shown : Mixed (mark ∘ number) bad e qs) (agree : ∀ G b, value G b ps = value G b qs) (f : α → ℝ)
    (hf : Measurable fun x => f (mark x)) (hb : ∃ C, ∀ x, ‖f (mark x)‖ ≤ C) :
    (d.bind fun a => integrate a fun x => some (f x)) = e.bind fun a => integrate a fun x => some (f x) :=
  h.same shown agree f (entries hf) (limits hb)

/-- From the tests of rows to those of numbers. -/
theorem numbers (mark : ℝ → α) (h : ∃ z, 0 < z ∧ massValue d = some z ∧ ∀ f : α → ℝ, (Measurable fun x => f ((mark ∘ number) x)) → (∃ C, ∀ x, ‖f ((mark ∘ number) x)‖ ≤ C) →
      ((scaleValue (some z⁻¹) d).bind fun a => integrate a fun x => some (f x)) = e.bind fun a => integrate a fun x => some (f x)) :
    ∃ z, 0 < z ∧ massValue d = some z ∧ ∀ f : α → ℝ, (Measurable fun x => f (mark x)) → (∃ C, ∀ x, ‖f (mark x)‖ ≤ C) →
      ((scaleValue (some z⁻¹) d).bind fun a => integrate a fun x => some (f x)) = e.bind fun a => integrate a fun x => some (f x) := by
  obtain ⟨z, hz, hm, ht⟩ := h
  exact ⟨z, hz, hm, fun f hf hb => ht f (entries hf) (limits hb)⟩

end
end Mixed

#qsym_check_axioms Program.mixed
#qsym_check_axioms Program.mixed_into
#qsym_check_axioms Program.drawn
#qsym_check_axioms Program.drawn_into
#qsym_check_axioms Drawn.normalized
#qsym_check_axioms Mixed.conditioned
#qsym_check_axioms Mixed.means

end QSym.Distribution.Normal
