import QSym.DistributionRatio
import QSym.GaussianAffine
import QSym.GaussianGraph
import QSym.RadicalTerm
import QSym.ReportedStatistics

/-! Programs that draw real numbers with exponentials of quadratic expressions
as weights, and return affine expressions in the draws. Such a program is
data, and one computation integrates its draws, from the inside out: it
completes the square in every draw, so that an exponential of the outer
variables is left and a normal law around an expression in them. A program
without choices is one such law, and every branch of a choice adds one. -/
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

/-- A program over real variables, the innermost first. In a bind the second
program has one more variable. A failure returns no number, and `void` is a
branch without a weight. -/
inductive Program where
  | point (t : Term)
  | draw (w : Weight)
  | bind (d k : Program)
  | add (d e : Program)
  | scale (w : Weight) (d : Program)
  | fail
  | void

namespace Program

/-- The program itself. -/
def run : Program → List ℝ → Option (D ℝ)
  | point t, xs => some (.dirac (t.denote xs))
  | draw w, xs => Convolution.law fun x => w.at (x :: xs)
  | bind d k, xs => GraphFibre.realBindValue (d.run xs) (some fun x => k.run (x :: xs))
  | add d e, xs => addValue (d.run xs) (e.run xs)
  | scale w d, xs => scaleValue (some (w.at xs)) (d.run xs)
  | fail, _ => none
  | void, _ => some .zero

variable {α : Type}

/-- The program whose results stand in another type, as it is where they are
marked as successes. -/
def into (embed : ℝ → α) (bad : α) : Program → List ℝ → Option (D α)
  | point t, xs => some (.dirac (embed (t.denote xs)))
  | draw w, xs => bindValue (Convolution.law fun x => w.at (x :: xs)) (some fun x => some (.dirac (embed x)))
  | bind d k, xs => bindValue (d.run xs) (some fun x => k.into embed bad (x :: xs))
  | add d e, xs => addValue (d.into embed bad xs) (e.into embed bad xs)
  | scale w d, xs => scaleValue (some (w.at xs)) (d.into embed bad xs)
  | fail, _ => some (.dirac bad)
  | void, _ => some (.scale 0 (.dirac bad))

end Program

/-! What is left of a program for the outer variables. -/

/-- With the weight `k·√(q·πⁿ)·exp r` a normal law with the centre `c` and
the variance `v`, or a failure. -/
structure Leaf where
  k : ℝ
  q : ℚ
  n : ℕ
  r : Poly
  c : Option Poly
  v : Poly

namespace Leaf

/-- The innermost variable itself. -/
def here : Leaf := ⟨1, 1, 0, [], some [([(0, 1)], 1)], []⟩
def failure : Leaf := ⟨1, 1, 0, [], none, []⟩

def weight (l : Leaf) (xs : List ℝ) : ℝ := l.k * Real.sqrt (l.q * Real.pi ^ l.n) * Real.exp (eval xs l.r)

/-- The value of a test: `G c v` is its mean under a normal law. -/
def test (G : ℝ → ℝ → ℝ) (b : ℝ) (l : Leaf) (xs : List ℝ) : ℝ := match l.c with
  | some c => G (eval xs c) (eval xs l.v)
  | none => b

/-- One more variable behind the innermost one. -/
def behind (l : Leaf) : Leaf := ⟨l.k, l.q, l.n, raise l.r, l.c.map raise, raise l.v⟩

/-- The innermost variable is an expression in the outer ones. -/
def put (t : Poly) (l : Leaf) : Option Leaf :=
  (plug t l.r).bind fun r => (plug t l.v).bind fun v => match l.c with
    | some c => (plug t c).map fun c => ⟨l.k, l.q, l.n, r, some c, v⟩
    | none => some ⟨l.k, l.q, l.n, r, none, v⟩

def times (k : ℝ) (e : Poly) (l : Leaf) : Leaf := ⟨k * l.k, l.q, l.n, RealTerm.add e l.r, l.c, l.v⟩

/-- The innermost variable is drawn with the weight `k·exp e`. -/
def drawn (k : ℝ) (e : Poly) (l : Leaf) : Option Leaf :=
  (quadratic (RealTerm.add e l.r)).bind fun E => (RealTerm.number E.1).bind fun a => (lower l.v).bind fun v =>
    if 0 ≤ a then none
    else
      let s := (-2 * a)⁻¹
      let r := RealTerm.add E.2.2 (RealTerm.scaled [] (s / 2) (RealTerm.mul E.2.1 E.2.1))
      match l.c with
      | none => some ⟨k * l.k, l.q * (2 * s), l.n + 1, r, none, v⟩
      | some c => (quadratic c).bind fun C => if C.1.isEmpty then
          some ⟨k * l.k, l.q * (2 * s), l.n + 1, r, some (RealTerm.add (RealTerm.scaled [] s (RealTerm.mul C.2.1 E.2.1)) C.2.2),
            RealTerm.add (RealTerm.scaled [] s (RealTerm.mul C.2.1 C.2.1)) v⟩
        else none

end Leaf

def every {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | x :: xs => (f x).bind fun y => (every f xs).map (y :: ·)

namespace Program

/-- The leaves of a program whose result is the innermost variable of the
leaves `ls`. -/
def collapse : Program → Bool → List Leaf → Option (List Leaf)
  | point t, _, ls => t.poly.bind fun p => every (Leaf.put p) ls
  | draw w, _, ls => (sum w.exps).poly.bind fun e => every (Leaf.drawn w.k e) ls
  | bind d k, m, ls => (k.collapse m (ls.map Leaf.behind)).bind (d.collapse false)
  | add d e, m, ls => (d.collapse m ls).bind fun xs => (e.collapse m ls).map (xs ++ ·)
  | scale w d, m, ls => (sum w.exps).poly.bind fun e => (d.collapse m ls).map (·.map (Leaf.times w.k e))
  | fail, m, _ => if m then some [Leaf.failure] else none
  | void, _, _ => some []

end Program

/-! What a normal law is tested with. -/

/-- A test together with its means under all normal laws: another normal draw
in front of the centre adds its variance. -/
def Averages (G : ℝ → ℝ → ℝ) : Prop := ∀ a c s v, 0 < s → 0 ≤ v →
  Affine.expect 0 s (fun u => some (G (a * u + c) v)) = some (G c (a ^ 2 * s + v))

private theorem expect_constant {s : ℝ} (hs : 0 < s) (b : ℝ) : Affine.expect 0 s (fun _ => some b) = some b := by
  show partialIntegral volume (fun x => some (pdf 0 s x * b)) = some b
  rw [Convolution.partial_of_integrable ((integrable 0 hs).mul_const b), integral_mul_const, integral 0 hs, one_mul]

theorem Averages.one : Averages fun _ _ => 1 := fun _ _ _ _ hs _ => expect_constant hs 1

theorem Averages.mean : Averages fun c _ => c := fun a c s v hs _ => by
  by_cases ha : a = 0
  · subst ha; simp only [zero_mul, zero_add]; exact expect_constant hs c
  show partialIntegral volume (fun u => Value.mul (some (pdf 0 s u)) (some (a * u + c))) = some c
  have h := shift_mean 0 hs (c / a)
  have e : (fun u => Value.mul (some (pdf 0 s u)) (some (a * u + c))) =
      fun u => Value.mul (some a) (some (pdf 0 s u * (u + c / a))) := funext fun u => by
    show some (pdf 0 s u * (a * u + c)) = some (a * (pdf 0 s u * (u + c / a)))
    have : a * (c / a) = c := mul_div_cancel₀ c ha
    exact congrArg some (by linear_combination -(pdf 0 s u) * this)
  rw [e, partialIntegral_scale_nonzero volume a ha, h, zero_add]
  show some (a * (c / a)) = some c
  rw [mul_div_cancel₀ c ha]

/-- The means of a bounded measurable test. -/
def average (f : ℝ → ℝ) (c v : ℝ) : ℝ := (Affine.predict c v (some ∘ f)).getD 0

theorem average_predict (f : ℝ → ℝ) (hf : Measurable f) (hb : ∃ C, ∀ x, ‖f x‖ ≤ C) (c : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    Affine.predict c v (some ∘ f) = some (average f c v) := by
  unfold average Affine.predict
  split_ifs with h
  · rfl
  have hv := lt_of_le_of_ne hv (Ne.symm h)
  obtain ⟨C, hC⟩ := hb
  have hi : Integrable (fun x => pdf c v x * f x) :=
    ((integrable c hv).bdd_mul hf.aestronglyMeasurable ⟨C, hC⟩).congr (Filter.Eventually.of_forall fun x => mul_comm _ _)
  have : Affine.expect c v (some ∘ f) = some (∫ x, pdf c v x * f x) := Convolution.partial_of_integrable hi
  rw [this]; rfl

theorem Averages.bounded (f : ℝ → ℝ) (hf : Measurable f) (hb : ∃ C, ∀ x, ‖f x‖ ≤ C) : Averages (average f) := fun a c s v hs hv => by
  have h := Affine.fold 0 a c hs hv f hf hb
  simp_rw [average_predict f hf hb _ hv] at h
  rw [h, mul_zero, zero_add, average_predict f hf hb _ (by positivity)]

/-! The sum over the leaves. -/

def total (G : ℝ → ℝ → ℝ) (b : ℝ) (xs : List ℝ) : List Leaf → ℝ
  | [] => 0
  | l :: ls => l.weight xs * l.test G b xs + total G b xs ls

theorem total_append (G : ℝ → ℝ → ℝ) (b : ℝ) (xs : List ℝ) (ks ls : List Leaf) :
    total G b xs (ks ++ ls) = total G b xs ks + total G b xs ls := by
  induction ks with
  | nil => exact (zero_add _).symm
  | cons k ks ih => show _ + total G b xs (ks ++ ls) = _ + _ + _; rw [ih, add_assoc]

/-- No variance is negative. -/
def Proper (ls : List Leaf) : Prop := ∀ l ∈ ls, ∀ xs, 0 ≤ eval xs l.v

private theorem every_proper {f : Leaf → Option Leaf} (h : ∀ {l l'}, f l = some l' → (∀ xs, 0 ≤ eval xs l.v) → ∀ xs, 0 ≤ eval xs l'.v) :
    ∀ {ls ls' : List Leaf}, every f ls = some ls' → Proper ls → Proper ls'
  | [], _, e, _ => by cases e; exact fun _ h => by cases h
  | l :: ls, _, e, p => by
    obtain ⟨y, hy, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨ys, hs, rfl⟩ := Option.map_eq_some_iff.1 e
    intro k hk
    rcases List.mem_cons.1 hk with rfl | hk
    · exact h hy (p l List.mem_cons_self)
    · exact every_proper h hs (fun k hk => p k (List.mem_cons_of_mem _ hk)) k hk

private theorem behind_total (G : ℝ → ℝ → ℝ) (b z y : ℝ) (xs : List ℝ) (ls : List Leaf) :
    total G b (z :: y :: xs) (ls.map Leaf.behind) = total G b (z :: xs) ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    show l.behind.weight _ * l.behind.test G b _ + total G b _ (ls.map Leaf.behind) = l.weight _ * l.test G b _ + total G b _ ls
    rw [ih]
    obtain ⟨k, q, n, r, c, v⟩ := l
    have w : (Leaf.behind ⟨k, q, n, r, c, v⟩).weight (z :: y :: xs) = Leaf.weight ⟨k, q, n, r, c, v⟩ (z :: xs) :=
      congrArg (fun e => _ * Real.exp e) (raise_value z y xs r)
    rw [w]
    cases c with
    | none => rfl
    | some c => exact congrArg₂ (fun c v => _ * G c v + _) (raise_value z y xs c) (raise_value z y xs v)

private theorem eval_pad (p : Poly) (xs : List ℝ) : eval (xs ++ [0]) p = eval xs p := by
  have at_pad : ∀ (xs : List ℝ) i, RealTerm.atomAt (xs ++ [0]) i = RealTerm.atomAt xs i := fun xs => by
    induction xs with
    | nil => intro i; cases i <;> rfl
    | cons x xs ih => intro i; cases i with
      | zero => rfl
      | succ i => exact ih i
  exact congrArg (RealTerm.value · p) (funext fun x => by unfold variableAt; rw [at_pad])

private theorem behind_proper {ls : List Leaf} (h : Proper ls) : Proper (ls.map Leaf.behind) := fun l hl xs => by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hl
  have two : ∀ (z y : ℝ) (xs : List ℝ), 0 ≤ eval (z :: y :: xs) (raise k.v) := fun z y xs => by
    rw [raise_value]; exact h k hk _
  show 0 ≤ eval xs (raise k.v)
  match xs with
  | [] => rw [← eval_pad, ← eval_pad]; exact two 0 0 []
  | [z] => rw [← eval_pad]; exact two z 0 []
  | z :: y :: xs => exact two z y xs

private theorem put_value (G : ℝ → ℝ → ℝ) (b : ℝ) {t : Poly} (xs : List ℝ) {l l' : Leaf} (h : l.put t = some l') :
    l.weight (eval xs t :: xs) * l.test G b (eval xs t :: xs) = l'.weight xs * l'.test G b xs := by
  obtain ⟨k, q, n, r, c, v⟩ := l
  obtain ⟨r', hr, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨v', hv, h⟩ := Option.bind_eq_some_iff.1 h
  cases c with
  | none =>
    cases h
    unfold Leaf.weight Leaf.test
    simp only [plug_value t xs hr]
  | some c =>
    obtain ⟨c', hc, rfl⟩ := Option.map_eq_some_iff.1 h
    unfold Leaf.weight Leaf.test
    simp only [plug_value t xs hr, plug_value t xs hv, plug_value t xs hc]

private theorem put_proper {t : Poly} {l l' : Leaf} (h : l.put t = some l') (p : ∀ xs, 0 ≤ eval xs l.v) (xs : List ℝ) : 0 ≤ eval xs l'.v := by
  obtain ⟨k, q, n, r, c, v⟩ := l
  obtain ⟨r', hr, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨v', hv, h⟩ := Option.bind_eq_some_iff.1 h
  have := p (eval xs t :: xs)
  rw [plug_value t xs hv] at this
  cases c with
  | none => cases h; exact this
  | some c => obtain ⟨c', hc, rfl⟩ := Option.map_eq_some_iff.1 h; exact this

private theorem put_total (G : ℝ → ℝ → ℝ) (b : ℝ) {t : Poly} (xs : List ℝ) : ∀ {ls ls' : List Leaf}, every (Leaf.put t) ls = some ls' →
    total G b (eval xs t :: xs) ls = total G b xs ls'
  | [], _, h => by cases h; rfl
  | l :: ls, _, h => by
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ys, hs, rfl⟩ := Option.map_eq_some_iff.1 h
    show _ + total G b _ ls = _ + total G b xs ys
    rw [put_value G b xs hy, put_total G b xs hs]

private theorem times_total (G : ℝ → ℝ → ℝ) (b k : ℝ) (e : Poly) (xs : List ℝ) (ls : List Leaf) :
    total G b xs (ls.map (Leaf.times k e)) = k * Real.exp (eval xs e) * total G b xs ls := by
  induction ls with
  | nil => exact (mul_zero _).symm
  | cons l ls ih =>
    show (l.times k e).weight xs * _ + total G b xs (ls.map (Leaf.times k e)) = _ * (_ + total G b xs ls)
    rw [ih, mul_add]
    congr 1
    unfold Leaf.times Leaf.weight Leaf.test
    simp only [eval, RealTerm.add_value, Real.exp_add]
    ring

/-- A draw around `m`, with a factor. -/
private theorem centred {s m w V : ℝ} {g : ℝ → ℝ} (h : Affine.expect 0 s (fun u => some (g u)) = some V) :
    partialIntegral volume (fun z => some (w * (pdf 0 s (z - m) * g (z - m)))) = some (w * V) := by
  have t := StepSource.partialIntegral_translate (-m) fun u => Value.mul (some w) (Value.mul (some (pdf 0 s u)) (some (g u)))
  have c := partialIntegral_scale_defined volume w (fun u => Value.mul (some (pdf 0 s u)) (some (g u))) ⟨V, h⟩
  exact t.trans (c.trans (congrArg (Value.mul (some w)) h))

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

private theorem drawn_value {G : ℝ → ℝ → ℝ} (hG : Averages G) (b k : ℝ) {e : Poly} (xs : List ℝ) {l l' : Leaf} (h : l.drawn k e = some l')
    (hv : ∀ xs, 0 ≤ eval xs l.v) :
    partialIntegral volume (fun z => some (k * Real.exp (eval (z :: xs) e) * (l.weight (z :: xs) * l.test G b (z :: xs)))) =
      some (l'.weight xs * l'.test G b xs) := by
  obtain ⟨k', q, n, r, c, v⟩ := l
  obtain ⟨E, hE, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨v', hv', h⟩ := Option.bind_eq_some_iff.1 h
  by_cases neg : 0 ≤ a
  · rw [if_pos neg] at h; cases h
  rw [if_neg neg] at h
  obtain ⟨ps, square⟩ := drawn_square xs ha neg hE k k' q n
  cases c with
  | none =>
    cases h
    refine Eq.trans ?_ (centred (m := ((-2 * a)⁻¹ : ℚ) * eval xs E.2.1) (expect_constant ps b))
    refine congrArg (partialIntegral volume) (funext fun z => congrArg some ?_)
    show _ * (Leaf.weight _ _ * b) = _
    rw [← mul_assoc]
    exact (congrArg (· * b) (square z)).trans (mul_assoc _ _ _)
  | some c =>
    obtain ⟨C, hC, h⟩ := Option.bind_eq_some_iff.1 h
    split_ifs at h with hc
    cases h
    have hc : C.1 = [] := List.isEmpty_iff.1 hc
    have p : 0 ≤ eval xs v' := by rw [← lower_value 0 xs hv']; exact hv _
    refine Eq.trans ?_ ((centred (m := ((-2 * a)⁻¹ : ℚ) * eval xs E.2.1)
      (w := k * k' * Real.sqrt ((q * (2 * (-2 * a)⁻¹) : ℚ) * Real.pi ^ (n + 1)) *
        Real.exp (eval xs (RealTerm.add E.2.2 (RealTerm.scaled [] ((-2 * a)⁻¹ / 2) (RealTerm.mul E.2.1 E.2.1))))) (hG (eval xs C.2.1) (((-2 * a)⁻¹ : ℚ) * (eval xs C.2.1 * eval xs E.2.1) + eval xs C.2.2)
      ((-2 * a)⁻¹ : ℚ) (eval xs v') ps p)).trans ?_)
    · refine congrArg (partialIntegral volume) (funext fun z => congrArg some ?_)
      have place : eval (z :: xs) c = eval xs C.2.1 * (z - ((-2 * a)⁻¹ : ℚ) * eval xs E.2.1) +
          (((-2 * a)⁻¹ : ℚ) * (eval xs C.2.1 * eval xs E.2.1) + eval xs C.2.2) := by
        rw [quadratic_value z xs hC, hc]; simp only [eval, RealTerm.value]; ring
      show _ * (Leaf.weight _ _ * G (eval (z :: xs) c) (eval (z :: xs) v)) = _
      rw [← mul_assoc, place, lower_value z xs hv']
      exact (congrArg (· * _) (square z)).trans (mul_assoc _ _ _)
    · refine congrArg some (congrArg (_ * ·) (congrArg₂ G ?_ ?_))
      · simp only [eval, RealTerm.add_value, RealTerm.scaled_value, RealTerm.mul_value, monomialValue, mul_one]
      · simp only [eval, RealTerm.add_value, RealTerm.scaled_value, RealTerm.mul_value, monomialValue, mul_one]; ring

private theorem drawn_proper {k : ℝ} {e : Poly} {l l' : Leaf} (h : l.drawn k e = some l') (p : ∀ xs, 0 ≤ eval xs l.v) (xs : List ℝ) : 0 ≤ eval xs l'.v := by
  obtain ⟨k', q, n, r, c, v⟩ := l
  obtain ⟨E, hE, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨v', hv', h⟩ := Option.bind_eq_some_iff.1 h
  by_cases neg : 0 ≤ a
  · rw [if_pos neg] at h; cases h
  rw [if_neg neg] at h
  have ps := (drawn_square xs ha neg hE 1 1 1 0).1
  have pv : 0 ≤ eval xs v' := by rw [← lower_value 0 xs hv']; exact p _
  cases c with
  | none => cases h; exact pv
  | some c =>
    obtain ⟨C, hC, h⟩ := Option.bind_eq_some_iff.1 h
    split_ifs at h with hc
    cases h
    simp only [eval, RealTerm.add_value, RealTerm.scaled_value, RealTerm.mul_value, monomialValue, mul_one]
    exact add_nonneg (mul_nonneg ps.le (mul_self_nonneg _)) pv

/-- Every leaf has an integral of its own. -/
private theorem drawn_total {G : ℝ → ℝ → ℝ} (hG : Averages G) (b k : ℝ) {e : Poly} (xs : List ℝ) : ∀ {ls ls' : List Leaf},
    every (Leaf.drawn k e) ls = some ls' → Proper ls →
    partialIntegral volume (fun z => some (k * Real.exp (eval (z :: xs) e) * total G b (z :: xs) ls)) = some (total G b xs ls')
  | [], _, h, _ => by
    cases h
    show partialIntegral volume (fun z => some (_ * 0)) = some 0
    simp_rw [mul_zero]
    exact partialIntegral_zero volume
  | l :: ls, _, h, p => by
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ys, hs, rfl⟩ := Option.map_eq_some_iff.1 h
    have one := drawn_value hG b k xs hy (p l List.mem_cons_self)
    have rest := drawn_total hG b k xs hs fun k hk => p k (List.mem_cons_of_mem _ hk)
    have sum := partialIntegral_add_defined volume _ _ ⟨_, one⟩ ⟨_, rest⟩
    rw [one, rest] at sum
    refine Eq.trans (congrArg (partialIntegral volume) (funext fun z => ?_)) sum
    show some (_ * (_ + _)) = some (_ + _)
    rw [mul_add]

namespace Program

theorem pairing {α : Type} (d : Option (D ℝ)) (k : ℝ → Option (D α)) (f : α → Option ℝ) :
    ((bindValue d (some k)).bind fun a => integrate a f) = d.bind fun a => integrate a fun x => (k x).bind fun a => integrate a f := by
  cases d with
  | none => rfl
  | some d => exact integrate_bind d k f

/-- The integral of a test that the leaves of a program are given. -/
theorem collapse_value {G : ℝ → ℝ → ℝ} (hG : Averages G) (b : ℝ) : ∀ (p : Program) {ls ls' : List Leaf}, p.collapse false ls = some ls' → Proper ls →
    Proper ls' ∧ ∀ xs, ((p.run xs).bind fun a => integrate a fun z => some (total G b (z :: xs) ls)) = some (total G b xs ls') := by
  intro p
  induction p with
  | point t =>
    intro ls ls' h hp
    obtain ⟨t', ht, h⟩ := Option.bind_eq_some_iff.1 h
    refine ⟨every_proper put_proper h hp, fun xs => ?_⟩
    show some (total G b (t.denote xs :: xs) ls) = _
    rw [RealTerm.poly_value xs t ht, put_total G b xs h]
  | draw w =>
    intro ls ls' h hp
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.1 h
    refine ⟨every_proper drawn_proper h hp, fun xs => ?_⟩
    rw [← drawn_total hG b w.k xs h hp]
    exact congrArg (partialIntegral volume) (funext fun z => by rw [← w.at_sum _ he]; rfl)
  | bind d k ihd ihk =>
    intro ls ls' h hp
    obtain ⟨ms, hm, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨pm, vm⟩ := ihk hm (behind_proper hp)
    obtain ⟨pl, vl⟩ := ihd h pm
    refine ⟨pl, fun xs => ?_⟩
    rw [← vl xs, run, GraphFibre.realBind_total, pairing]
    simp_rw [← vm, behind_total]
  | add d e ihd ihe =>
    intro ls ls' h hp
    obtain ⟨xs, hx, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨px, vx⟩ := ihd hx hp
    obtain ⟨py, vy⟩ := ihe hy hp
    refine ⟨fun l hl => (List.mem_append.1 hl).elim (px l) (py l), fun vs => ?_⟩
    rw [run, integrate_addValue, vx, vy, total_append]; rfl
  | scale w d ih =>
    intro ls ls' h hp
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨px, vx⟩ := ih hx hp
    refine ⟨fun l hl => ?_, fun vs => ?_⟩
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl; exact px m hm
    · rw [run, integrate_scaleValue, vx, times_total, w.at_sum _ he]; rfl
  | fail => intro _ _ h; cases h
  | void => intro _ _ h _; cases h; exact ⟨fun _ h => (by cases h), fun _ => rfl⟩

private theorem unit_weight (xs : List ℝ) (k : ℝ) (c : Option Poly) (v : Poly) : Leaf.weight ⟨k, 1, 0, [], c, v⟩ xs = k := by
  simp [Leaf.weight, eval, RealTerm.value]

private theorem here_total (G : ℝ → ℝ → ℝ) (b z : ℝ) (xs : List ℝ) : total G b (z :: xs) [Leaf.here] = G z 0 := by
  have e : eval (z :: xs) [([(0, 1)], 1)] = z := by
    simp [eval, RealTerm.value, monomialValue, variableAt, RealTerm.atomAt]
  show Leaf.weight ⟨1, 1, 0, [], _, _⟩ _ * G (eval (z :: xs) [([(0, 1)], 1)]) (eval _ []) + 0 = _
  rw [unit_weight, one_mul, add_zero, e]; rfl

private theorem here_proper : Proper [Leaf.here] := fun l hl _ => by rw [List.mem_singleton.1 hl]; exact le_rfl

/-- The integral of a test on the results. -/
theorem run_value {G : ℝ → ℝ → ℝ} (hG : Averages G) (b : ℝ) (p : Program) {ls : List Leaf} (h : p.collapse false [Leaf.here] = some ls)
    (xs : List ℝ) : ((p.run xs).bind fun a => integrate a fun z => some (G z 0)) = some (total G b xs ls) := by
  have := (collapse_value hG b p h here_proper).2 xs
  simp_rw [here_total] at this
  exact this

/-- The same for a program whose results stand in another type. -/
theorem into_value {α : Type} (embed : ℝ → α) (bad : α) {G : ℝ → ℝ → ℝ} (hG : Averages G) {b : ℝ} (f : α → Option ℝ)
    (hf : ∀ x, f (embed x) = some (G x 0)) (hb : f bad = some b) : ∀ (p : Program) {ls : List Leaf}, p.collapse true [Leaf.here] = some ls →
    Proper ls ∧ ∀ xs, ((p.into embed bad xs).bind fun a => integrate a f) = some (total G b xs ls) := by
  intro p
  induction p with
  | point t =>
    intro ls h
    obtain ⟨pl, v⟩ := collapse_value hG b (.point t) (ls' := ls) h here_proper
    refine ⟨pl, fun xs => ?_⟩
    rw [← v xs]
    show f (embed _) = some (total G _ (_ :: xs) _)
    rw [here_total, hf]
  | draw w =>
    intro ls h
    obtain ⟨pl, v⟩ := collapse_value hG b (.draw w) (ls' := ls) h here_proper
    refine ⟨pl, fun xs => ?_⟩
    rw [← v xs, into, pairing]
    simp_rw [here_total]
    exact congrArg (fun g => (Convolution.law _).bind fun a => integrate a g) (funext hf)
  | bind d k ihd ihk =>
    intro ls h
    obtain ⟨ms, hm, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨pm, vm⟩ := ihk (ls := ms) hm
    obtain ⟨pl, vl⟩ := collapse_value hG b d h pm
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
    rw [into, integrate_addValue, vx, vy, total_append]; rfl
  | scale w d ih =>
    intro ls h
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨px, vx⟩ := ih hx
    refine ⟨fun l hl => ?_, fun vs => ?_⟩
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl; exact px m hm
    · rw [into, integrate_scaleValue, vx, times_total, w.at_sum _ he]; rfl
  | fail =>
    intro ls h
    cases h
    refine ⟨fun l hl _ => by rw [List.mem_singleton.1 hl]; exact le_rfl, fun xs => ?_⟩
    show f bad = some (Leaf.weight ⟨1, 1, 0, [], none, []⟩ xs * b + 0)
    rw [unit_weight, one_mul, add_zero, hb]
  | void => intro ls h; cases h; exact ⟨fun _ h => (by cases h), fun _ => by
      show Value.mul (some 0) (f bad) = some 0
      rw [hb]; exact congrArg some (zero_mul b)⟩

/-! A program with one leaf, where at most one draw moves the result. All of
its tests agree with those of a normal law. -/

end Program

/-- A draw moves the result only where no inner one does. -/
def Leaf.steady (l : Leaf) : Bool := l.v.isEmpty || match l.c.bind quadratic with
  | some C => C.2.1.isEmpty
  | none => false

namespace Program

/-- A source of draws, for the leaf behind it. -/
def source : Program → Leaf → Option Leaf
  | point t, l => t.poly.bind fun p => l.put p
  | draw w, l => if l.steady then (sum w.exps).poly.bind fun e => l.drawn w.k e else none
  | scale w d, l => (sum w.exps).poly.bind fun e => (d.source l).map (Leaf.times w.k e)
  | _, _ => none

def gone : Program → Bool
  | void => true
  | _ => false

def only : Program → Option Leaf
  | point t => (point t).source Leaf.here
  | draw w => (draw w).source Leaf.here
  | bind d k => k.only.bind d.source
  | add d e => if d.gone then e.only else if e.gone then d.only else none
  | scale w d => (sum w.exps).poly.bind fun e => d.only.map (Leaf.times w.k e)
  | _ => none

/-- The constants of all weights are positive. -/
def Positive : Program → Prop
  | draw w => 0 < w.k
  | bind d k => d.Positive ∧ k.Positive
  | add d e => d.Positive ∧ e.Positive
  | scale w d => 0 < w.k ∧ d.Positive
  | _ => True

end Program

namespace Leaf

/-- The value of any test, where it has one. -/
def law (l : Leaf) (xs : List ℝ) (f : ℝ → ℝ) : Option ℝ := match l.c with
  | some c => Value.mul (some (l.weight xs)) (Affine.predict (eval xs c) (eval xs l.v) (some ∘ f))
  | none => none

private def Good (l : Leaf) : Prop := 0 < l.k ∧ 0 < l.q ∧ l.c.isSome ∧ ∀ xs, 0 ≤ eval xs l.v

private theorem weight_pos {l : Leaf} (h : l.Good) (xs : List ℝ) : 0 < l.weight xs := by
  have : (0 : ℝ) < l.q := by exact_mod_cast h.2.1
  exact mul_pos (mul_pos h.1 (Real.sqrt_pos.2 (by positivity))) (Real.exp_pos _)

private theorem expect_steady {a c s v : ℝ} (hs : 0 < s) (h : v = 0 ∨ a = 0) (t : ℝ → Option ℝ) :
    Affine.expect 0 s (fun u => Affine.predict (a * u + c) v t) = Affine.predict c (a ^ 2 * s + v) t := by
  by_cases ha : a = 0
  · subst ha
    simp only [zero_mul, zero_add, zero_pow (two_ne_zero)]
    exact Affine.constant 0 hs _
  obtain rfl := h.resolve_right ha
  have e : (fun u => Affine.predict (a * u + c) 0 t) = fun u => t (a * u + c) := funext fun u => if_pos rfl
  have p : a ^ 2 * s + 0 ≠ 0 := by positivity
  rw [e, Affine.change_axis 0 c hs ha t, Affine.predict, if_neg p, mul_zero, zero_add, add_zero]

private theorem drawn_law {k : ℝ} (hk : 0 < k) {e : Poly} {l l' : Leaf} (hl : l.Good) (steady : l.steady = true) (h : l.drawn k e = some l') :
    l'.Good ∧ ∀ xs f, partialIntegral volume (fun z => Value.mul (some (k * Real.exp (eval (z :: xs) e))) (l.law (z :: xs) f)) = l'.law xs f := by
  have pv := drawn_proper h hl.2.2.2
  obtain ⟨k', q, n, r, c, v⟩ := l
  obtain ⟨hk', hq, hc, hv⟩ := hl
  cases c with
  | none => cases hc
  | some c =>
    obtain ⟨E, hE, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨v', hv', h⟩ := Option.bind_eq_some_iff.1 h
    by_cases neg : 0 ≤ a
    · rw [if_pos neg] at h; cases h
    rw [if_neg neg] at h
    obtain ⟨C, hC, h⟩ := Option.bind_eq_some_iff.1 h
    split_ifs at h with hc
    cases h
    have sp : 0 < (-2 * a)⁻¹ := inv_pos.2 (by linarith [not_le.1 neg])
    have good : Good _ := ⟨mul_pos hk hk', mul_pos hq (mul_pos two_pos sp), rfl, pv⟩
    refine ⟨good, fun xs f => ?_⟩
    obtain ⟨ps, square⟩ := drawn_square xs ha neg hE k k' q n
    have hc : C.1 = [] := List.isEmpty_iff.1 hc
    have still : eval xs v' = 0 ∨ eval xs C.2.1 = 0 := by
      rcases Bool.or_eq_true_iff.1 steady with h | h
      · have : v = [] := List.isEmpty_iff.1 h
        subst this; cases hv'; exact Or.inl rfl
      · have h : C.2.1.isEmpty = true := by
          have e : (some c).bind quadratic = some C := hC
          rwa [e] at h
        exact Or.inr (by rw [List.isEmpty_iff.1 h]; rfl)
    have place (z : ℝ) : eval (z :: xs) c = eval xs C.2.1 * (z - ((-2 * a)⁻¹ : ℚ) * eval xs E.2.1) +
        (((-2 * a)⁻¹ : ℚ) * (eval xs C.2.1 * eval xs E.2.1) + eval xs C.2.2) := by
      rw [quadratic_value z xs hC, hc]; simp only [eval, RealTerm.value]; ring
    obtain ⟨w, hw⟩ : ∃ w, w = k * k' * Real.sqrt ((q * (2 * (-2 * a)⁻¹) : ℚ) * Real.pi ^ (n + 1)) *
        Real.exp (eval xs (RealTerm.add E.2.2 (RealTerm.scaled [] ((-2 * a)⁻¹ / 2) (RealTerm.mul E.2.1 E.2.1)))) := ⟨_, rfl⟩
    have pos : 0 < w := hw ▸ weight_pos good xs
    simp only [← hw] at square
    have row (z : ℝ) : Value.mul (some (k * Real.exp (eval (z :: xs) e))) (law ⟨k', q, n, r, some c, v⟩ (z :: xs) f) =
        Value.mul (some w) (Value.mul (some (pdf 0 ((-2 * a)⁻¹ : ℚ) (z - ((-2 * a)⁻¹ : ℚ) * eval xs E.2.1)))
          (Affine.predict (eval xs C.2.1 * (z - ((-2 * a)⁻¹ : ℚ) * eval xs E.2.1) +
            (((-2 * a)⁻¹ : ℚ) * (eval xs C.2.1 * eval xs E.2.1) + eval xs C.2.2)) (eval xs v') (some ∘ f))) := by
      show Value.mul _ (Value.mul (some (weight _ _)) (Affine.predict (eval (z :: xs) c) (eval (z :: xs) v) (some ∘ f))) = _
      rw [place, lower_value z xs hv']
      generalize Affine.predict _ _ (some ∘ f) = t
      cases t with
      | none => rfl
      | some t => exact congrArg some (by rw [← mul_assoc, ← mul_assoc]; exact congrArg (· * t) (square z))
    simp_rw [row]
    have t := StepSource.partialIntegral_translate (-(((-2 * a)⁻¹ : ℚ) * eval xs E.2.1)) fun u => Value.mul (some w)
      (Value.mul (some (pdf 0 ((-2 * a)⁻¹ : ℚ) u)) (Affine.predict (eval xs C.2.1 * u +
        (((-2 * a)⁻¹ : ℚ) * (eval xs C.2.1 * eval xs E.2.1) + eval xs C.2.2)) (eval xs v') (some ∘ f)))
    refine Eq.trans t ?_
    rw [partialIntegral_scale_nonzero volume _ pos.ne']
    refine congrArg₂ Value.mul (congrArg some hw) ((expect_steady ps still _).trans ?_)
    have e₁ : eval xs (RealTerm.add (RealTerm.scaled [] (-2 * a)⁻¹ (RealTerm.mul C.2.1 E.2.1)) C.2.2) =
        ((-2 * a)⁻¹ : ℚ) * (eval xs C.2.1 * eval xs E.2.1) + eval xs C.2.2 := by
      simp only [eval, RealTerm.add_value, RealTerm.scaled_value, RealTerm.mul_value, monomialValue, mul_one]
    have e₂ : eval xs (RealTerm.add (RealTerm.scaled [] (-2 * a)⁻¹ (RealTerm.mul C.2.1 C.2.1)) v') =
        eval xs C.2.1 ^ 2 * ((-2 * a)⁻¹ : ℚ) + eval xs v' := by
      simp only [eval, RealTerm.add_value, RealTerm.scaled_value, RealTerm.mul_value, monomialValue, mul_one]; ring
    show _ = Affine.predict (eval xs _) (eval xs _) _
    rw [e₁, e₂]

private theorem put_law {t : Poly} {l l' : Leaf} (hl : l.Good) (h : l.put t = some l') :
    l'.Good ∧ ∀ xs f, l.law (eval xs t :: xs) f = l'.law xs f := by
  have pv := put_proper h hl.2.2.2
  obtain ⟨k, q, n, r, c, v⟩ := l
  obtain ⟨hk, hq, hc, _⟩ := hl
  cases c with
  | none => cases hc
  | some c =>
    obtain ⟨r', hr, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨v', hv, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨c', hc, rfl⟩ := Option.map_eq_some_iff.1 h
    refine ⟨⟨hk, hq, rfl, pv⟩, fun xs f => ?_⟩
    unfold law weight
    simp only [plug_value t xs hr, plug_value t xs hv, plug_value t xs hc]

private theorem times_law {k : ℝ} (hk : 0 < k) (e : Poly) {l : Leaf} (hl : l.Good) :
    (l.times k e).Good ∧ ∀ xs f, Value.mul (some (k * Real.exp (eval xs e))) (l.law xs f) = (l.times k e).law xs f := by
  refine ⟨⟨mul_pos hk hl.1, hl.2⟩, fun xs f => ?_⟩
  obtain ⟨k', q, n, r, c, v⟩ := l
  cases c with
  | none => rfl
  | some c =>
    have w : (times k e ⟨k', q, n, r, some c, v⟩).weight xs = k * Real.exp (eval xs e) * weight ⟨k', q, n, r, some c, v⟩ xs := by
      unfold times weight
      simp only [eval, RealTerm.add_value, Real.exp_add]; ring
    show Value.mul _ (Value.mul _ (Affine.predict (eval xs c) (eval xs v) (some ∘ f))) =
      Value.mul (some (weight _ xs)) (Affine.predict (eval xs c) (eval xs v) (some ∘ f))
    rw [w]
    generalize Affine.predict _ _ (some ∘ f) = t
    cases t with
    | none => rfl
    | some t => exact congrArg some (mul_assoc _ _ _).symm

private theorem here_law (z : ℝ) (xs : List ℝ) (f : ℝ → ℝ) : here.law (z :: xs) f = some (f z) := by
  have e : eval (z :: xs) [([(0, 1)], 1)] = z := by
    simp [eval, RealTerm.value, monomialValue, variableAt, RealTerm.atomAt]
  have w : here.weight (z :: xs) = 1 := by simp [here, weight, eval, RealTerm.value]
  show Value.mul (some (here.weight _)) (Affine.predict (eval (z :: xs) [([(0, 1)], 1)]) 0 (some ∘ f)) = _
  rw [w, e, Affine.predict, if_pos rfl]
  exact congrArg some (one_mul _)

private theorem here_good : here.Good := ⟨one_pos, one_pos, rfl, fun _ => le_rfl⟩

end Leaf

namespace Program

private theorem source_law : ∀ (d : Program) {l l' : Leaf}, d.source l = some l' → l.Good → d.Positive →
    l'.Good ∧ ∀ xs f, ((d.run xs).bind fun a => integrate a fun z => l.law (z :: xs) f) = l'.law xs f := by
  intro d
  induction d with
  | point t =>
    intro l l' h hl _
    obtain ⟨t', ht, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨g, v⟩ := Leaf.put_law hl h
    refine ⟨g, fun xs f => ?_⟩
    show l.law (t.denote xs :: xs) f = _
    rw [RealTerm.poly_value xs t ht]; exact v xs f
  | draw w =>
    intro l l' h hl hw
    unfold source at h
    split_ifs at h with hs
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨g, v⟩ := Leaf.drawn_law hw hl hs h
    refine ⟨g, fun xs f => ?_⟩
    rw [← v xs f]
    exact congrArg (partialIntegral volume) (funext fun z => by rw [← w.at_sum _ he]; rfl)
  | scale w d ih =>
    intro l l' h hl hp
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨g, v⟩ := ih hm hl hp.2
    obtain ⟨g', v'⟩ := Leaf.times_law hp.1 e g
    refine ⟨g', fun xs f => ?_⟩
    rw [run, integrate_scaleValue, v, w.at_sum _ he, v']
  | bind d k _ _ => intro _ _ h; cases h
  | add d e _ _ => intro _ _ h; cases h
  | fail => intro _ _ h; cases h
  | void => intro _ _ h; cases h

private theorem gone_iff {p : Program} (h : p.gone = true) : p = .void := by
  cases p <;> first | rfl | cases h

private theorem only_law : ∀ (p : Program) {l : Leaf}, p.only = some l → p.Positive →
    l.Good ∧ ∀ xs f, ((p.run xs).bind fun a => integrate a fun z => some (f z)) = l.law xs f := by
  have start : ∀ (p : Program) {l : Leaf}, p.source Leaf.here = some l → p.Positive →
      l.Good ∧ ∀ xs f, ((p.run xs).bind fun a => integrate a fun z => some (f z)) = l.law xs f := fun p l h hp => by
    obtain ⟨g, v⟩ := source_law p h Leaf.here_good hp
    refine ⟨g, fun xs f => ?_⟩
    rw [← v xs f]
    simp_rw [Leaf.here_law]
  intro p
  induction p with
  | point t => intro l h hp; exact start _ h hp
  | draw w => intro l h hp; exact start _ h hp
  | bind d k _ ihk =>
    intro l h hp
    obtain ⟨m, hm, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨gm, vm⟩ := ihk hm hp.2
    obtain ⟨g, v⟩ := source_law d h gm hp.1
    refine ⟨g, fun xs f => ?_⟩
    rw [← v xs f, run, GraphFibre.realBind_total, pairing]
    simp_rw [vm]
  | add d e ihd ihe =>
    intro l h hp
    unfold only at h
    split_ifs at h with hd he
    · obtain ⟨g, v⟩ := ihe h hp.2
      refine ⟨g, fun xs f => ?_⟩
      rw [gone_iff hd, run, integrate_addValue, v]
      show Value.add (some 0) _ = _
      cases l.law xs f <;> simp [Value.add]
    · obtain ⟨g, v⟩ := ihd h hp.1
      refine ⟨g, fun xs f => ?_⟩
      rw [gone_iff he, run, integrate_addValue, v]
      show Value.add _ (some 0) = _
      cases l.law xs f <;> simp [Value.add]
  | scale w d ih =>
    intro l h hp
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨g, v⟩ := ih hm hp.2
    obtain ⟨g', v'⟩ := Leaf.times_law hp.1 e g
    refine ⟨g', fun xs f => ?_⟩
    rw [run, integrate_scaleValue, v, w.at_sum _ he, v']
  | fail => intro _ h; cases h
  | void => intro _ h; cases h

/-- Marked results do not change a test. -/
private theorem only_into {α : Type} (embed : ℝ → α) (bad : α) {f : α → Option ℝ} {g : ℝ → ℝ} (hf : ∀ x, f (embed x) = some (g x))
    (hb : ∃ b, f bad = some b) : ∀ (p : Program), p.only.isSome → ∀ xs,
    ((p.into embed bad xs).bind fun a => integrate a f) = (p.run xs).bind fun a => integrate a fun x => some (g x) := by
  have hb' : Value.mul (some 0) (f bad) = some 0 := by obtain ⟨b, hb⟩ := hb; rw [hb]; exact congrArg some (zero_mul b)
  intro p
  induction p with
  | point t => intro _ xs; exact hf _
  | draw w =>
    intro _ xs
    rw [into, pairing]
    exact congrArg (fun g => (Convolution.law _).bind fun a => integrate a g) (funext hf)
  | bind d k _ ihk =>
    intro h xs
    obtain ⟨l, h⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨m, hm, _⟩ := Option.bind_eq_some_iff.1 h
    rw [into, run, GraphFibre.realBind_total, pairing, pairing]
    simp_rw [ihk (Option.isSome_iff_exists.2 ⟨m, hm⟩)]
  | add d e ihd ihe =>
    intro h xs
    unfold only at h
    split_ifs at h with hd he
    · rw [gone_iff hd, into, run, integrate_addValue, integrate_addValue, ihe h xs]
      exact congrArg (Value.add · _) hb'
    · rw [gone_iff he, into, run, integrate_addValue, integrate_addValue, ihd h xs]
      exact congrArg (Value.add _ ·) hb'
    · cases h
  | scale w d ih =>
    intro h xs
    obtain ⟨l, h⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨m, hm, _⟩ := Option.map_eq_some_iff.1 h
    rw [into, run, integrate_scaleValue, integrate_scaleValue, ih (Option.isSome_iff_exists.2 ⟨m, hm⟩) xs]
  | fail => intro h; cases h
  | void => intro h; cases h

/-! The constants of the leaves, in their order. -/

def constants : Program → List ℝ → List ℝ
  | point _, ks => ks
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

private theorem put_constant {t : Poly} {l l' : Leaf} (h : l.put t = some l') : l'.k = l.k := by
  obtain ⟨k, q, n, r, c, v⟩ := l
  obtain ⟨r', _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨v', _, h⟩ := Option.bind_eq_some_iff.1 h
  cases c with
  | none => cases h; rfl
  | some c => obtain ⟨c', _, rfl⟩ := Option.map_eq_some_iff.1 h; rfl

private theorem drawn_constant {k : ℝ} {e : Poly} {l l' : Leaf} (h : l.drawn k e = some l') : l'.k = k * l.k := by
  obtain ⟨k', q, n, r, c, v⟩ := l
  obtain ⟨E, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨a, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨v', _, h⟩ := Option.bind_eq_some_iff.1 h
  by_cases neg : 0 ≤ a
  · rw [if_pos neg] at h; cases h
  rw [if_neg neg] at h
  cases c with
  | none => cases h; rfl
  | some c =>
    obtain ⟨C, _, h⟩ := Option.bind_eq_some_iff.1 h
    split_ifs at h with hc
    cases h; rfl

theorem collapse_constants : ∀ (p : Program) {m : Bool} {ls ls' : List Leaf}, p.collapse m ls = some ls' → ls'.map Leaf.k = p.constants (ls.map Leaf.k) := by
  intro p
  induction p with
  | point t =>
    intro m ls ls' h
    obtain ⟨t', _, h⟩ := Option.bind_eq_some_iff.1 h
    exact (every_constants (g := id) put_constant h).trans (List.map_id _)
  | draw w =>
    intro m ls ls' h
    obtain ⟨e, _, h⟩ := Option.bind_eq_some_iff.1 h
    exact every_constants drawn_constant h
  | bind d k ihd ihk =>
    intro m ls ls' h
    obtain ⟨ms, hm, h⟩ := Option.bind_eq_some_iff.1 h
    rw [ihd h, ihk hm, List.map_map]; rfl
  | add d e ihd ihe =>
    intro m ls ls' h
    obtain ⟨xs, hx, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [List.map_append, ihd hx, ihe hy]; rfl
  | scale w d ih =>
    intro m ls ls' h
    obtain ⟨e, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [constants, ← ih hx, List.map_map, List.map_map]; rfl
  | fail => intro m _ _ h; cases m <;> cases h; rfl
  | void => intro _ _ _ h; cases h; rfl

private theorem source_constant : ∀ (d : Program) {l l' : Leaf}, d.source l = some l' → d.constants [l.k] = [l'.k] := by
  intro d
  induction d with
  | point t =>
    intro l l' h
    obtain ⟨t', _, h⟩ := Option.bind_eq_some_iff.1 h
    exact congrArg (fun k => [k]) (put_constant h).symm
  | draw w =>
    intro l l' h
    unfold source at h
    split_ifs at h
    obtain ⟨e, _, h⟩ := Option.bind_eq_some_iff.1 h
    exact congrArg (fun k => [k]) (drawn_constant h).symm
  | scale w d ih =>
    intro l l' h
    obtain ⟨e, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [constants, ih hm]; rfl
  | bind d k _ _ => intro _ _ h; cases h
  | add d e _ _ => intro _ _ h; cases h
  | fail => intro _ _ h; cases h
  | void => intro _ _ h; cases h

private theorem only_constant : ∀ (p : Program) {l : Leaf}, p.only = some l → p.constants [1] = [l.k] := by
  intro p
  induction p with
  | point t => intro l h; exact source_constant (.point t) (l := Leaf.here) h
  | draw w => intro l h; exact source_constant (.draw w) (l := Leaf.here) h
  | bind d k _ ihk =>
    intro l h
    obtain ⟨m, hm, h⟩ := Option.bind_eq_some_iff.1 h
    rw [constants, ihk hm, source_constant d h]
  | add d e ihd ihe =>
    intro l h
    unfold only at h
    split_ifs at h with hd he
    · rw [gone_iff hd, constants, ihe h]; rfl
    · rw [gone_iff he, constants, ihd h]; rfl
  | scale w d ih =>
    intro l h
    obtain ⟨e, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [constants, ih hm]; rfl
  | fail => intro _ h; cases h
  | void => intro _ h; cases h

end Program

/-! What is said of a program. -/

variable {α : Type} {embed : ℝ → α} {bad : Option α}

/-- The law is `w` times a normal law with the mean `m` and the variance `v`,
for every total test. -/
def Drawn (embed : ℝ → α) (bad : Option α) (d : Option (D α)) (w m v : ℝ) : Prop := 0 < w ∧ 0 ≤ v ∧ ∀ (g : ℝ → ℝ) (f : α → Option ℝ),
  (∀ x, f (embed x) = some (g x)) → (∀ a ∈ bad, ∃ b, f a = some b) →
    (d.bind fun a => integrate a f) = Value.mul (some w) (Affine.predict m v (some ∘ g))

/-- A weight, and the mean and the variance of a normal law or a failure. -/
structure Part where
  w : ℝ
  place : Option (ℝ × ℝ)

def value (G : ℝ → ℝ → ℝ) (b : ℝ) : List Part → ℝ
  | [] => 0
  | p :: ps => p.w * (match p.place with | some c => G c.1 c.2 | none => b) + value G b ps

/-- The law is a sum of normal laws with weights, for every bounded and
measurable test and for the mean. -/
def Mixed (embed : ℝ → α) (bad : Option α) (d : Option (D α)) (ps : List Part) : Prop := ∀ (G : ℝ → ℝ → ℝ) (b : ℝ), Averages G → ∀ f : α → Option ℝ,
  (∀ x, f (embed x) = some (G x 0)) → (∀ a ∈ bad, f a = some b) → (d.bind fun a => integrate a f) = some (value G b ps)

/-- A leaf as it is written: its weight is `k·√(q·πⁿ)·exp r`. -/
structure Key where
  q : ℚ
  n : ℕ
  r : Term
  c : Option Term
  v : Term

namespace Key

def fits (k : Key) (l : Leaf) : Bool := decide (l.q = k.q) && decide (l.n = k.n) && decide (k.r.poly = some l.r) && decide (k.v.poly = some l.v) &&
  match k.c, l.c with
  | some c, some p => decide (c.poly = some p)
  | none, none => true
  | _, _ => false

def weight (k : Key) (c : ℝ) (xs : List ℝ) : ℝ := c * Real.sqrt (k.q * Real.pi ^ k.n) * Real.exp (k.r.denote xs)

def place (k : Key) (xs : List ℝ) : Option (ℝ × ℝ) := k.c.map fun c => (c.denote xs, k.v.denote xs)

private theorem fits_spec {k : Key} {l : Leaf} (h : k.fits l = true) (xs : List ℝ) :
    l.weight xs = k.weight l.k xs ∧ k.v.denote xs = eval xs l.v ∧ (l.c = none ∧ k.place xs = none ∨ ∃ c, l.c = some c ∧ k.place xs = some (eval xs c, eval xs l.v)) := by
  obtain ⟨q, n, r, c, v⟩ := k
  obtain ⟨k', q', n', r', c', v'⟩ := l
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨rfl, rfl⟩, hr⟩, hv⟩, hc⟩ := h
  refine ⟨by rw [Leaf.weight, Key.weight, eval, ← RealTerm.poly_value xs r hr], RealTerm.poly_value xs v hv, ?_⟩
  cases c <;> cases c'
  · exact Or.inl ⟨rfl, rfl⟩
  · cases hc
  · cases hc
  · rename_i c p
    have hc := of_decide_eq_true hc
    exact Or.inr ⟨p, rfl, congrArg some (Prod.ext (RealTerm.poly_value xs c hc) (RealTerm.poly_value xs v hv))⟩

end Key

def all : List Key → List Leaf → Bool
  | [], [] => true
  | k :: ks, l :: ls => k.fits l && all ks ls
  | _, _ => false

/-- The weights and the places of the leaves are those of the parts. -/
def Shown (xs : List ℝ) : List ℝ → List Key → List Part → Prop
  | [], [], [] => True
  | c :: cs, k :: ks, p :: ps => k.weight c xs = p.w ∧ k.place xs = p.place ∧ Shown xs cs ks ps
  | _, _, _ => False

private theorem shown_total (G : ℝ → ℝ → ℝ) (b : ℝ) (xs : List ℝ) : ∀ (ls : List Leaf) (ks : List Key) (ps : List Part), all ks ls = true →
    Shown xs (ls.map Leaf.k) ks ps → total G b xs ls = value G b ps
  | [], [], [], _, _ => rfl
  | l :: ls, k :: ks, p :: ps, h, s => by
    simp only [all, Bool.and_eq_true] at h
    obtain ⟨w, _, c⟩ := Key.fits_spec h.1 xs
    show l.weight xs * l.test G b xs + total G b xs ls = p.w * _ + value G b ps
    rw [shown_total G b xs ls ks ps h.2 s.2.2, w, s.1, ← s.2.1]
    rcases c with ⟨hl, hk⟩ | ⟨c, hl, hk⟩ <;> rw [hk, Leaf.test, hl]
  | [], [], _ :: _, _, h => h.elim
  | [], _ :: _, _, h, _ => by cases h
  | _ :: _, [], _, h, _ => by cases h
  | _ :: _, _ :: _, [], _, h => h.elim

namespace Program

def fits (p : Program) (m : Bool) (ks : List Key) : Bool := match p.collapse m [Leaf.here] with
  | some ls => all ks ls
  | none => false

private theorem fits_spec {p : Program} {m : Bool} {ks : List Key} (h : p.fits m ks = true) : ∃ ls, p.collapse m [Leaf.here] = some ls ∧ all ks ls = true := by
  unfold fits at h
  cases hp : p.collapse m [Leaf.here] with
  | none => rw [hp] at h; cases h
  | some ls => rw [hp] at h; exact ⟨ls, rfl, h⟩

/-- A program is the sum of its leaves. -/
theorem mixed (xs : List ℝ) (p : Program) (ks : List Key) {ps : List Part} {d : Option (D ℝ)} (h : d = p.run xs) (fit : p.fits false ks = true)
    (shown : Shown xs (p.constants [1]) ks ps) : Mixed id none d ps := fun G b hG f hf _ => by
  obtain ⟨ls, hp, ha⟩ := fits_spec fit
  have e : f = fun x => some (G x 0) := funext hf
  rw [h, e, run_value hG b p hp xs, shown_total G b xs ls ks ps ha (collapse_constants p hp ▸ shown)]

/-- The same where the results stand in another type. -/
theorem mixed_into (embed : ℝ → α) (bad : α) (xs : List ℝ) (p : Program) (ks : List Key) {ps : List Part} {d : Option (D α)} (h : d = p.into embed bad xs)
    (fit : p.fits true ks = true) (shown : Shown xs (p.constants [1]) ks ps) : Mixed embed (some bad) d ps := fun G b hG f hf hb => by
  obtain ⟨ls, hp, ha⟩ := fits_spec fit
  rw [h, (into_value embed bad hG f hf (hb bad rfl) p hp).2 xs, shown_total G b xs ls ks ps ha (collapse_constants p hp ▸ shown)]

def settles (p : Program) (k : Key) : Bool := match p.only with
  | some l => k.fits l
  | none => false

private theorem only_drawn {xs : List ℝ} {p : Program} {k : Key} {c w m v : ℝ} (fit : p.settles k = true) (pos : p.Positive)
    (hc : p.constants [1] = [c]) (hw : k.weight c xs = w) (hk : k.place xs = some (m, v)) :
    p.only.isSome ∧ 0 < w ∧ 0 ≤ v ∧ ∀ g : ℝ → ℝ, ((p.run xs).bind fun a => integrate a fun x => some (g x)) = Value.mul (some w) (Affine.predict m v (some ∘ g)) := by
  unfold settles at fit
  cases hp : p.only with
  | none => rw [hp] at fit; cases fit
  | some l =>
    rw [hp] at fit
    obtain ⟨good, law⟩ := only_law p hp pos
    have hl : l.k = c := (List.cons.inj ((only_constant p hp).symm.trans hc)).1
    obtain ⟨hw', _, hc'⟩ := Key.fits_spec fit xs
    rw [hl, hw] at hw'
    rcases hc' with ⟨_, hk'⟩ | ⟨c', hc', hk'⟩
    · rw [hk] at hk'; cases hk'
    · rw [hk] at hk'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hk')
      refine ⟨rfl, hw' ▸ Leaf.weight_pos good xs, good.2.2.2 xs, fun g => ?_⟩
      rw [law xs g, Leaf.law, hc', hw']

/-- A program with one leaf, where at most one draw moves the result. -/
theorem drawn (xs : List ℝ) (p : Program) (k : Key) {c w m v : ℝ} {d : Option (D ℝ)} (h : d = p.run xs) (fit : p.settles k = true) (pos : p.Positive)
    (hc : p.constants [1] = [c]) (hw : k.weight c xs = w) (hk : k.place xs = some (m, v)) : Drawn id none d w m v := by
  obtain ⟨_, w0, v0, law⟩ := only_drawn fit pos hc hw hk
  refine ⟨w0, v0, fun g f hf _ => ?_⟩
  rw [h, show f = fun x => some (g x) from funext hf, law]

theorem drawn_into (embed : ℝ → α) (bad : α) (xs : List ℝ) (p : Program) (k : Key) {c w m v : ℝ} {d : Option (D α)} (h : d = p.into embed bad xs)
    (fit : p.settles k = true) (pos : p.Positive) (hc : p.constants [1] = [c]) (hw : k.weight c xs = w) (hk : k.place xs = some (m, v)) :
    Drawn embed (some bad) d w m v := by
  obtain ⟨some_, w0, v0, law⟩ := only_drawn fit pos hc hw hk
  exact ⟨w0, v0, fun g f hf hb => by rw [h, only_into embed bad hf (hb bad rfl) p some_ xs, law]⟩

end Program

/-! What is shown, and what follows for the program. -/

private theorem mul_one_left (x : Option ℝ) : Value.mul (some 1) x = x := by
  cases x with
  | none => rfl
  | some x => exact congrArg some (one_mul x)

private theorem add_zero_right (x : Option ℝ) : Value.add x (some 0) = x := by
  cases x with
  | none => rfl
  | some x => exact congrArg some (add_zero x)

/-- A test of the results without the failures. -/
private theorem success_test (d : Option (D (D ℝ))) (f : ℝ → Option ℝ) :
    ((bindValue d (some some)).bind fun a => integrate a f) = d.bind fun a => integrate a fun y => integrate y f := by
  cases d with
  | none => rfl
  | some d => exact integrate_bind d some f

private theorem failure_test (d : Option (D ℝ)) (e : ℝ) (f : D ℝ → Option ℝ) :
    ((withFailure d e).bind fun a => integrate a f) =
      Value.add (d.bind fun a => integrate a fun x => f (.dirac x)) (Value.mul (some e) (f .zero)) := by
  rw [withFailure, integrate_addValue, Program.pairing]; rfl

private theorem row_test (d : Option (D ℝ)) (f : (Fin 1 → ℝ) → Option ℝ) :
    ((ImageEq.image ImageEq.singleton d).bind fun a => integrate a f) = d.bind fun a => integrate a fun x => f (ImageEq.singleton x) :=
  Program.pairing d _ f

namespace Drawn
variable {d e : Option (D α)} {w m v : ℝ}

theorem bell (hv : 0 < v) : Drawn id none (Convolution.law (pdf m v)) 1 m v := ⟨one_pos, hv.le, fun g f hf _ => by
  rw [show f = some ∘ g from funext hf, Affine.predict, if_neg hv.ne', mul_one_left]; rfl⟩

theorem atom : Drawn id none (some (.dirac m)) 1 m 0 := ⟨one_pos, le_rfl, fun g f hf _ => by
  rw [show f = some ∘ g from funext hf, Affine.predict, if_pos rfl, mul_one_left]; rfl⟩

theorem scaled (hw : 0 < w) (h : Drawn embed bad d 1 m v) : Drawn embed bad (scaleValue (some w) d) w m v :=
  ⟨hw, h.2.1, fun g f hf hb => by rw [integrate_scaleValue, h.2.2 g f hf hb, mul_one_left]⟩

theorem marked {d : Option (D ℝ)} (h : Drawn id none d w m v) : Drawn Presentation.dirac (some .zero) (withFailure d 0) w m v :=
  ⟨h.1, h.2.1, fun g f hf hb => by
    obtain ⟨b, hb⟩ := hb _ rfl
    rw [failure_test, hb, h.2.2 g _ hf (fun _ h => by cases h)]
    exact (congrArg (Value.add _) (congrArg some (zero_mul b))).trans (add_zero_right _)⟩

theorem row {d : Option (D ℝ)} (h : Drawn id none d w m v) {bad : Option (Fin 1 → ℝ)} : Drawn ImageEq.singleton bad (ImageEq.image ImageEq.singleton d) w m v :=
  ⟨h.1, h.2.1, fun g f hf _ => by rw [row_test, h.2.2 g _ hf fun _ h => by cases h]⟩

theorem success {d : Option (D (D ℝ))} (h : Drawn Presentation.dirac (some .zero) d w m v) : Drawn id none (bindValue d (some some)) w m v :=
  ⟨h.1, h.2.1, fun g f hf _ => by rw [success_test, h.2.2 g _ hf fun a ha => by cases ha; exact ⟨0, rfl⟩]⟩

private theorem test (h : Drawn embed bad d w m v) (f : α → ℝ) :
    (d.bind fun a => integrate a fun x => some (f x)) = Value.mul (some w) (Affine.predict m v (some ∘ fun x => f (embed x))) :=
  h.2.2 _ _ (fun _ => rfl) fun a _ => ⟨f a, rfl⟩

private theorem predict_average {G : ℝ → ℝ → ℝ} (hG : Averages G) (hv : 0 ≤ v) : Affine.predict m v (some ∘ fun x => G x 0) = some (G m v) := by
  unfold Affine.predict
  split_ifs with h
  · rw [h]; rfl
  have e := Affine.change_axis 0 m (lt_of_le_of_ne hv (Ne.symm h)) one_ne_zero (some ∘ fun x => G x 0)
  simp only [mul_zero, zero_add, one_pow, one_mul] at e
  rw [← e]
  have := hG 1 m v 0 (lt_of_le_of_ne hv (Ne.symm h)) le_rfl
  simpa only [one_mul, one_pow, add_zero] using this

theorem mass (h : Drawn embed bad d w m v) : massValue d = some w := by
  refine (h.test fun _ => 1).trans ?_
  rw [predict_average Averages.one h.2.1]
  exact congrArg some (mul_one w)

theorem total (h : Drawn embed bad d w m v) (shown : Drawn embed bad e w m v) : TotalEq d e := fun f => (h.test f).trans (shown.test f).symm

/-- The law under the condition that the program returns. -/
theorem normalized (h : Drawn embed bad d w m v) (shown : Drawn embed bad e 1 m v) : Normalized d e :=
  ⟨w, h.1, h.mass, fun f => by
    rw [integrate_scaleValue, h.test f, shown.test f, mul_one_left]
    cases Affine.predict m v _ with
    | none => rfl
    | some t => exact congrArg some (inv_mul_cancel_left₀ h.1.ne' t)⟩

private theorem moment {d : Option (D ℝ)} (h : Drawn id none d w m v) : (d.bind fun a => integrate a fun x => some x) = some (w * m) := by
  refine (h.test fun x => x).trans ?_
  rw [show (some ∘ fun x : ℝ => id x) = some ∘ fun x => (fun c _ => c : ℝ → ℝ → ℝ) x 0 from rfl, predict_average Averages.mean h.2.1]; rfl

theorem mean {d : Option (D ℝ)} (h : Drawn id none d w m v) : ConditionalMean d (fun x => x) m := ⟨w, h.1, h.mass, h.moment⟩

theorem raw {d : Option (D ℝ)} (h : Drawn id none d w m v) {u : ℝ} (e : w * m = u) : RawIntegral d (fun x => x) u := h.moment.trans (congrArg some e)

theorem mixed (h : Drawn embed bad d w m v) : Mixed embed bad d [⟨w, some (m, v)⟩] := fun G b hG f hf hb => by
  rw [h.2.2 (fun x => G x 0) f hf fun a ha => ⟨b, hb a ha⟩, predict_average hG h.2.1]
  exact congrArg some (add_zero _).symm

end Drawn

private theorem value_append (G : ℝ → ℝ → ℝ) (b : ℝ) (ps qs : List Part) : value G b (ps ++ qs) = value G b ps + value G b qs := by
  induction ps with
  | nil => exact (zero_add _).symm
  | cons p ps ih => show _ + value G b (ps ++ qs) = _ + _ + _; rw [ih, add_assoc]

/-- All weights over a common denominator. -/
def over (z : ℝ) (ps : List Part) : List Part := ps.map fun p => ⟨p.w / z, p.place⟩

private theorem value_over (G : ℝ → ℝ → ℝ) (b z : ℝ) (ps : List Part) : value G b (over z ps) = value G b ps / z := by
  induction ps with
  | nil => exact (zero_div z).symm
  | cons p ps ih => show p.w / z * _ + value G b (over z ps) = (_ + _) / z; rw [ih, add_div, div_mul_eq_mul_div]

/-- The parts that are no failures. -/
def live : List Part → List Part
  | [] => []
  | ⟨w, some c⟩ :: ps => ⟨w, some c⟩ :: live ps
  | ⟨_, none⟩ :: ps => live ps

private theorem value_live (G : ℝ → ℝ → ℝ) (b : ℝ) : ∀ ps : List Part, value G b (live ps) = value G 0 ps
  | [] => rfl
  | ⟨w, some c⟩ :: ps => congrArg (w * G c.1 c.2 + ·) (value_live G b ps)
  | ⟨w, none⟩ :: ps => by
    show value G b (live ps) = w * 0 + value G 0 ps
    rw [value_live G b ps, mul_zero, zero_add]

namespace Mixed
variable {d e : Option (D α)} {ps qs : List Part}

theorem add (h : Mixed embed bad d ps) (k : Mixed embed bad e qs) : Mixed embed bad (addValue d e) (ps ++ qs) := fun G b hG f hf hb => by
  rw [integrate_addValue, h G b hG f hf hb, k G b hG f hf hb, value_append]; rfl

/-- One law with a weight. -/
theorem part (w : ℝ) {m v : ℝ} (h : Drawn embed bad d 1 m v) : Mixed embed bad (scaleValue (some w) d) [⟨w, some (m, v)⟩] := fun G b hG f hf hb => by
  rw [integrate_scaleValue, h.mixed G b hG f hf hb]
  show some (w * (1 * G m v + 0)) = some (w * G m v + 0)
  rw [one_mul, add_zero, add_zero]

theorem nothing : Mixed id none (some .zero) [] := fun _ _ _ _ _ _ => rfl

theorem marked {d : Option (D ℝ)} (w : ℝ) (h : Mixed id none d ps) : Mixed Presentation.dirac (some .zero) (withFailure d w) (ps ++ [⟨w, none⟩]) := fun G b hG f hf hb => by
  rw [failure_test, hb _ rfl, h G b hG _ hf (fun _ h => by cases h), value_append]
  show some (_ + w * b) = some (_ + (w * b + 0))
  rw [add_zero]

theorem succeeded {d : Option (D ℝ)} (h : Mixed id none d ps) : Mixed Presentation.dirac (some .zero) (withFailure d 0) ps := fun G b hG f hf hb => by
  rw [failure_test, hb _ rfl, h G b hG _ hf (fun _ h => by cases h)]
  show some (_ + 0 * b) = _
  rw [zero_mul, add_zero]

theorem row {d : Option (D ℝ)} (h : Mixed id none d ps) {bad : Option (Fin 1 → ℝ)} : Mixed ImageEq.singleton bad (ImageEq.image ImageEq.singleton d) ps := fun G b hG f hf _ => by
  rw [row_test, h G b hG _ hf fun _ h => by cases h]

theorem success {d : Option (D (D ℝ))} (h : Mixed Presentation.dirac (some .zero) d ps) : Mixed id none (bindValue d (some some)) (live ps) := fun G b hG f hf _ => by
  rw [success_test, value_live, h G 0 hG _ hf fun a ha => by cases ha; rfl]

private theorem test (h : Mixed embed bad d ps) (f : α → ℝ) (hf : Measurable fun x => f (embed x)) (hb : ∃ C, ∀ x, ‖f (embed x)‖ ≤ C) (b : ℝ) (fb : ∀ a ∈ bad, f a = b) :
    (d.bind fun a => integrate a fun x => some (f x)) = some (value (average fun x => f (embed x)) b ps) :=
  h _ b (Averages.bounded _ hf hb) _ (fun x => by
    have := average_predict _ hf hb x le_rfl
    rw [Affine.predict, if_pos rfl] at this; exact this) fun a ha => congrArg some (fb a ha)

private theorem bad_value (bad : Option α) (f : α → ℝ) : ∃ b, ∀ a ∈ bad, f a = b := by
  cases bad with
  | none => exact ⟨0, fun _ h => by cases h⟩
  | some a => exact ⟨f a, fun _ h => by cases h; rfl⟩

/-- The program and the law that is shown agree on bounded measurable tests. -/
theorem same (h : Mixed embed bad d ps) (shown : Mixed embed bad e qs) (agree : ∀ G b, value G b ps = value G b qs) (f : α → ℝ)
    (hf : Measurable fun x => f (embed x)) (hb : ∃ C, ∀ x, ‖f (embed x)‖ ≤ C) :
    (d.bind fun a => integrate a fun x => some (f x)) = e.bind fun a => integrate a fun x => some (f x) := by
  obtain ⟨b, fb⟩ := bad_value bad f
  rw [h.test f hf hb b fb, shown.test f hf hb b fb, agree]

theorem mass (h : Mixed embed bad d ps) : massValue d = some (value (fun _ _ => 1) 1 ps) :=
  h (fun _ _ => 1) 1 Averages.one _ (fun _ => rfl) fun _ _ => rfl

/-- The same under the condition that the program returns. -/
theorem conditioned (h : Mixed embed bad d ps) (shown : Mixed embed bad e qs) (positive : 0 < value (fun _ _ => 1) 1 ps)
    (agree : ∀ G b, value G b ps = value (fun _ _ => 1) 1 ps * value G b qs) : ∃ z, 0 < z ∧ massValue d = some z ∧ ∀ f : α → ℝ,
      (Measurable fun x => f (embed x)) → (∃ C, ∀ x, ‖f (embed x)‖ ≤ C) →
      ((scaleValue (some z⁻¹) d).bind fun a => integrate a fun x => some (f x)) = e.bind fun a => integrate a fun x => some (f x) := by
  refine ⟨_, positive, h.mass, fun f hf hb => ?_⟩
  obtain ⟨b, fb⟩ := bad_value bad f
  rw [integrate_scaleValue, h.test f hf hb b fb, shown.test f hf hb b fb, agree (average _) b]
  exact congrArg some (inv_mul_cancel_left₀ positive.ne' _)

/-- The same where the weights that are shown have a common denominator. -/
theorem shared (z : ℝ) (h : Mixed embed bad d ps) (shown : Mixed embed bad e (over z qs)) (nonzero : z ≠ 0) (positive : 0 < value (fun _ _ => 1) 1 ps)
    (agree : ∀ G b, value G b ps * z = value (fun _ _ => 1) 1 ps * value G b qs) : ∃ z, 0 < z ∧ massValue d = some z ∧ ∀ f : α → ℝ,
      (Measurable fun x => f (embed x)) → (∃ C, ∀ x, ‖f (embed x)‖ ≤ C) →
      ((scaleValue (some z⁻¹) d).bind fun a => integrate a fun x => some (f x)) = e.bind fun a => integrate a fun x => some (f x) :=
  h.conditioned shown positive fun G b => by rw [value_over, ← mul_div_assoc, ← agree, mul_div_cancel_right₀ _ nonzero]

theorem raw {d : Option (D ℝ)} (h : Mixed id none d ps) {u : ℝ} (e : value (fun c _ => c) 0 ps = u) : RawIntegral d (fun x => x) u :=
  (h (fun c _ => c) 0 Averages.mean _ (fun _ => rfl) fun _ h => by cases h).trans (congrArg some e)

theorem mean {d : Option (D ℝ)} (h : Mixed id none d ps) (positive : 0 < value (fun _ _ => 1) 1 ps) {u : ℝ}
    (e : value (fun c _ => c) 0 ps = value (fun _ _ => 1) 1 ps * u) : ConditionalMean d (fun x => x) u :=
  ⟨_, positive, h.mass, h.raw e⟩

theorem ratio {d : Option (D ℝ)} (z : ℝ) (h : Mixed id none d ps) (nonzero : z ≠ 0) (positive : 0 < value (fun _ _ => 1) 1 ps) {u : ℝ}
    (e : value (fun c _ => c) 0 ps * z = value (fun _ _ => 1) 1 ps * u) : ConditionalMean d (fun x => x) (u / z) :=
  h.mean positive (by rw [← mul_div_assoc, ← e, mul_div_cancel_right₀ _ nonzero])

/-! One part alone, whose weight is the mass. -/
section
variable {w : ℝ} {c : Option (ℝ × ℝ)}

private theorem weight_alone (hw : 0 < w) : 0 < value (fun _ _ => 1) 1 [⟨w, c⟩] := by
  cases c <;> simpa [value] using hw

theorem single (h : Mixed embed bad d [⟨w, c⟩]) (hw : 0 < w) (shown : Mixed embed bad e [⟨1, c⟩]) : ∃ z, 0 < z ∧ massValue d = some z ∧ ∀ f : α → ℝ,
      (Measurable fun x => f (embed x)) → (∃ C, ∀ x, ‖f (embed x)‖ ≤ C) →
      ((scaleValue (some z⁻¹) d).bind fun a => integrate a fun x => some (f x)) = e.bind fun a => integrate a fun x => some (f x) :=
  h.conditioned shown (weight_alone hw) fun G b => by cases c <;> simp [value]

theorem centre {d : Option (D ℝ)} {m v : ℝ} (h : Mixed id none d [⟨w, some (m, v)⟩]) (hw : 0 < w) : ConditionalMean d (fun x => x) m :=
  h.mean (weight_alone hw) (by simp [value])

end
end Mixed

#qsym_check_axioms Program.mixed
#qsym_check_axioms Program.mixed_into
#qsym_check_axioms Program.drawn
#qsym_check_axioms Program.drawn_into
#qsym_check_axioms Drawn.normalized
#qsym_check_axioms Mixed.conditioned
#qsym_check_axioms Mixed.mean

end QSym.Distribution.Normal
