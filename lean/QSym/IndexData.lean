import QSym.CutData
import QSym.SeriesData
import QSym.SummationTails

/-! Programs that draw natural indices with geometric weights and test them, as
data. The tests compare expressions that are affine in the indices. One index,
or the second one of two, is divided at finitely many numbers. Where there are
two, the first one has finitely many values with numbers of their own, and
behind them the numbers are affine in it, so that they never cross. On each part
a program that has finitely many results has one, and the weights are a
geometric series there. -/
noncomputable section
namespace QSym.Distribution.Index
open RealTerm (Term Cond Poly Decides atomAt variableAt value poly_value)
open Uniform.Spline (rational rational_value)
open Uniform.Cuts (outputs readingAt)
open Atomic (probe probe_nat_sum)

/-- The indices as real numbers. -/
abbrev reals (ns : List ℕ) : List ℝ := ns.map Nat.cast

theorem atom_reals : ∀ (ns : List ℕ) (k : ℕ), atomAt (reals ns) k = ((ns.getD k 0 : ℕ) : ℝ)
  | [], _ => by simp [reals, atomAt]
  | _ :: _, 0 => rfl
  | _ :: ns, k+1 => atom_reals ns k

/-! Parts of the plane. -/

/-- The first index is `start + step * t` for a natural number `t`. The second one
is at least `low.1 * t + low.2`, and less than `high.1 * t + high.2`. -/
structure Region where
  start : ℕ
  step : ℕ
  low : ℕ × ℕ
  high : Option (ℕ × ℕ)

def Region.has (r : Region) (t j : ℕ) : Prop := r.low.1 * t + r.low.2 ≤ j ∧ ∀ h, r.high = some h → j < h.1 * t + h.2

/-- The least value of `u * t + v` from `t` on. -/
private def bottom (u v : ℚ) (t : ℕ) : Option ℚ := if 0 ≤ u then some (u * t + v) else none

private theorem bottom_le {u v m : ℚ} {k t : ℕ} (h : bottom u v k = some m) (ht : k ≤ t) : (m : ℝ) ≤ u * t + v := by
  unfold bottom at h
  split_ifs at h with hu
  cases h
  have hu : (0 : ℝ) ≤ u := by exact_mod_cast hu
  have ht : (k : ℝ) ≤ t := by exact_mod_cast ht
  push_cast
  nlinarith

/-- A lower bound for `a * i + b * j + c`. It is the least value, which is on one of
the lines that bound the region. -/
def Region.least (r : Region) (a b c : ℚ) : Option ℚ :=
  match r.high with
  | none => if 0 ≤ b then bottom (a * r.step + b * r.low.1) (a * r.start + b * r.low.2 + c) 0 else none
  | some h =>
    let t := if r.low.2 < h.2 then 0 else 1
    match bottom (a * r.step + b * r.low.1) (a * r.start + b * r.low.2 + c) t,
        bottom (a * r.step + b * h.1) (a * r.start + b * (h.2 - 1) + c) t with
    | some x, some y => some (min x y)
    | _, _ => none

theorem Region.least_le {r : Region} {a b c m : ℚ} (h : r.least a b c = some m) {t j : ℕ} (hr : r.has t j) :
    (m : ℝ) ≤ a * ((r.start : ℝ) + r.step * t) + b * j + c := by
  obtain ⟨h1, h2⟩ := hr
  have low : (r.low.1 : ℝ) * t + r.low.2 ≤ j := by exact_mod_cast h1
  unfold Region.least at h
  split at h
  · split_ifs at h with hb
    have hb : (0 : ℝ) ≤ b := by exact_mod_cast hb
    have e := bottom_le h (Nat.zero_le t)
    push_cast at e
    nlinarith
  · rename_i h' he
    have h2 := h2 _ he
    have high : (j : ℝ) ≤ h'.1 * t + h'.2 - 1 := by
      have : (j : ℝ) + 1 ≤ h'.1 * t + h'.2 := by exact_mod_cast h2
      linarith
    have ht : (if r.low.2 < h'.2 then 0 else 1) ≤ t := by
      split_ifs with hl
      · exact Nat.zero_le t
      · rcases Nat.eq_zero_or_pos t with rfl | ht
        · rw [Nat.mul_zero, Nat.zero_add] at h1 h2; omega
        · exact ht
    simp only at h
    split at h
    · rename_i x y hx hy
      cases h
      have e1 := bottom_le hx ht
      have e2 := bottom_le hy ht
      push_cast at e1 e2 ⊢
      rcases le_total (0 : ℝ) b with hb | hb
      · exact (min_le_left _ _).trans (e1.trans (by nlinarith))
      · exact (min_le_right _ _).trans (e2.trans (by nlinarith))
    · cases h

/-- The coefficients of a polynomial that is affine in the two indices. -/
def affine : Poly → Option (ℚ × ℚ × ℚ)
  | [] => some (0, 0, 0)
  | (m, c) :: p => (affine p).bind fun (x, y, z) =>
    if m = [] then some (x, y, z + c) else if m = [(0, 1)] then some (x + c, y, z) else if m = [(2, 1)] then some (x, y + c, z) else none

theorem affine_value (xs : List ℝ) : ∀ {p : Poly} {a b c : ℚ}, affine p = some (a, b, c) →
    value (variableAt xs) p = a * atomAt xs 0 + b * atomAt xs 1 + c
  | [], a, b, c, h => by cases h; simp [value]
  | (m, d) :: p, a, b, c, h => by
    obtain ⟨⟨x, y, z⟩, hp, h⟩ := Option.bind_eq_some_iff.1 h
    have ih := affine_value xs hp
    simp only at h
    split_ifs at h with h1 h2 h3
    · cases h; subst h1; rw [value, ih]; simp only [RealTerm.monomialValue]; push_cast; ring
    · cases h; subst h2
      have e : variableAt xs 0 = atomAt xs 0 := by simp [variableAt]
      rw [value, ih]; simp only [RealTerm.monomialValue, e]; push_cast; ring
    · cases h; subst h3
      have e : variableAt xs 2 = atomAt xs 1 := by simp [variableAt]
      rw [value, ih]; simp only [RealTerm.monomialValue, e]; push_cast; ring

/-- The indices `ns` are those at `t` and `j`. The second one can be missing. -/
structure Region.At (r : Region) (t j : ℕ) (ns : List ℕ) : Prop where
  has : r.has t j
  first : ns.getD 0 0 = r.start + r.step * t
  second : ns.getD 1 0 = j

theorem Region.At.bound {r : Region} {t j : ℕ} {ns : List ℕ} (h : r.At t j ns) {p : Poly} {a b c m : ℚ} (hp : affine p = some (a, b, c))
    (hm : r.least a b c = some m) : (m : ℝ) ≤ value (variableAt (reals ns)) p := by
  rw [affine_value _ hp, atom_reals, atom_reals, h.first, h.second]
  push_cast
  exact Region.least_le hm h.has

theorem Region.At.bound_neg {r : Region} {t j : ℕ} {ns : List ℕ} (h : r.At t j ns) {p : Poly} {a b c m : ℚ} (hp : affine p = some (a, b, c))
    (hm : r.least (-a) (-b) (-c) = some m) : (m : ℝ) ≤ -value (variableAt (reals ns)) p := by
  rw [affine_value _ hp, atom_reals, atom_reals, h.first, h.second]
  have := Region.least_le hm h.has
  push_cast at this ⊢
  linarith

/-- The sign of a polynomial on a region. -/
def Region.sign (r : Region) (strict : Bool) (p : Poly) : Option Bool := (affine p).bind fun (a, b, c) =>
  match strict with
  | false => if (r.least a b c).any (0 ≤ ·) then some true else if (r.least (-a) (-b) (-c)).any (0 < ·) then some false else none
  | true => if (r.least a b c).any (0 < ·) then some true else if (r.least (-a) (-b) (-c)).any (0 ≤ ·) then some false else none

private theorem any_some {x : Option ℚ} {p : ℚ → Bool} (h : x.any p = true) : ∃ m, x = some m ∧ p m = true := by
  cases x with
  | none => cases h
  | some m => exact ⟨m, rfl, h⟩

theorem Region.At.signs {r : Region} {t j : ℕ} {ns : List ℕ} (h : r.At t j ns) : Decides (reals ns) r.sign where
  least {p b} e := by
    obtain ⟨⟨x, y, z⟩, hp, e⟩ := Option.bind_eq_some_iff.1 e
    simp only at e
    split_ifs at e with h1 h2
    · cases e
      obtain ⟨m, hm, h1⟩ := any_some h1
      have : (0 : ℝ) ≤ m := by exact_mod_cast of_decide_eq_true h1
      exact iff_of_true rfl (this.trans (h.bound hp hm))
    · cases e
      obtain ⟨m, hm, h2⟩ := any_some h2
      have : (0 : ℝ) < m := by exact_mod_cast of_decide_eq_true h2
      exact iff_of_false Bool.false_ne_true (by linarith [h.bound_neg hp hm])
  strict {p b} e := by
    obtain ⟨⟨x, y, z⟩, hp, e⟩ := Option.bind_eq_some_iff.1 e
    simp only at e
    split_ifs at e with h1 h2
    · cases e
      obtain ⟨m, hm, h1⟩ := any_some h1
      have : (0 : ℝ) < m := by exact_mod_cast of_decide_eq_true h1
      exact iff_of_true rfl (this.trans_le (h.bound hp hm))
    · cases e
      obtain ⟨m, hm, h2⟩ := any_some h2
      have : (0 : ℝ) ≤ m := by exact_mod_cast of_decide_eq_true h2
      exact iff_of_false Bool.false_ne_true (by linarith [h.bound_neg hp hm])

/-! Points whose coordinates are truth values and integers. -/

/-- An integer expression in the indices. -/
inductive Whole where
  | number (n : ℤ)
  | index (k : ℕ)
  | add (a b : Whole)
  | mul (a b : Whole)

def Whole.value (ns : List ℕ) : Whole → ℤ
  | number n => n
  | index k => (ns.getD k 0 : ℕ)
  | add a b => a.value ns + b.value ns
  | mul a b => a.value ns * b.value ns
def Whole.term : Whole → Term
  | number n => .int n
  | index k => .atom k
  | add a b => .add a.term b.term
  | mul a b => .mul a.term b.term

theorem Whole.cast (ns : List ℕ) : ∀ z : Whole, ((z.value ns : ℤ) : ℝ) = z.term.denote (reals ns)
  | number _ => rfl
  | index k => (Int.cast_natCast _).trans (atom_reals ns k).symm
  | add a b => (Int.cast_add _ _).trans (congrArg₂ (· + ·) (cast ns a) (cast ns b))
  | mul a b => (Int.cast_mul _ _).trans (congrArg₂ (· * ·) (cast ns a) (cast ns b))

inductive Digit where
  | bit (c : Cond)
  | whole (z : Whole)

/-- A truth value, or an integer. -/
def Digit.read (ns : List ℕ) : Digit → Bool × ℤ
  | bit c => (c.holds (reals ns), 0)
  | whole z => (false, z.value ns)
/-- Its value on a region where it is constant. An integer is so if its least value is the greatest. -/
def Digit.on (r : Region) : Digit → Option (Bool × ℤ)
  | bit c => (c.settled r.sign).map (·, 0)
  | whole z => (z.term.poly.bind affine).bind fun (a, b, c) => match r.least a b c, r.least (-a) (-b) (-c) with
    | some m, some n => if m = -n ∧ (m.num : ℚ) = m then some (false, m.num) else none
    | _, _ => none

theorem Digit.on_read {r : Region} {t j : ℕ} {ns : List ℕ} (h : r.At t j ns) {d : Digit} {v : Bool × ℤ} (e : d.on r = some v) : d.read ns = v := by
  cases d with
  | bit c => obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 e; exact congrArg (·, 0) (Cond.settled_value _ h.signs hb)
  | whole z =>
    obtain ⟨⟨a, b, c⟩, hz, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨p, hp, ha⟩ := Option.bind_eq_some_iff.1 hz
    simp only at e
    split at e
    · rename_i m n hm hn
      split_ifs at e with he
      cases e
      obtain ⟨rfl, whole⟩ := he
      have h1 := h.bound ha hm
      have h2 := h.bound_neg ha hn
      rw [← poly_value _ _ hp, ← z.cast] at h1 h2
      refine congrArg (false, ·) ?_
      have e : ((z.value ns : ℤ) : ℝ) = ((-n : ℚ) : ℝ) := le_antisymm (by push_cast; linarith) h1
      rw [← whole] at e
      exact_mod_cast e
    · cases e

def readings (ds : List Digit) (ns : List ℕ) : List (Bool × ℤ) := ds.map (·.read ns)
def digits (r : Region) : List Digit → Option (List (Bool × ℤ))
  | [] => some []
  | d :: ds => (d.on r).bind fun v => (digits r ds).map (v :: ·)

theorem digits_value {r : Region} {t j : ℕ} {ns : List ℕ} (h : r.At t j ns) : ∀ {ds : List Digit} {vs}, digits r ds = some vs → readings ds ns = vs
  | [], _, e => by cases e; rfl
  | d :: ds, _, e => by
    obtain ⟨v, hv, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨vs, hs, rfl⟩ := Option.map_eq_some_iff.1 e
    exact congrArg₂ List.cons (Digit.on_read h hv) (digits_value h hs)

/-! Programs. -/

/-- A program over the indices that have been drawn. A weight is a number times
powers whose exponents are indices. For the sum over the second index the
program says where it is to be divided, for each part of the first one. -/
inductive Prog (π : Type) where
  | reject
  | point (p : π)
  | scale (c : Term) (ps : List (Term × ℕ)) (e : Prog π)
  | choose (c : Cond) (a b : Prog π)
  | add (a b : Prog π)
  | sum (cuts : List (List (ℕ × ℕ))) (e : Prog π)

def powers (ns : List ℕ) (w : ℝ) : List (Term × ℕ) → ℝ
  | [] => w
  | (b, k) :: ps => powers ns (w * b.denote [] ^ ns.getD k 0) ps

section
variable {π σ α : Type} (value : π → List ℕ → α)

def Prog.run : Prog π → List ℕ → Option (D α)
  | reject, _ => zeroValue
  | point p, ns => some (.dirac (value p ns))
  | scale c ps e, ns => scaleValue (some (powers ns (c.denote []) ps)) (e.run ns)
  | choose c a b, ns => if c.holds (reals ns) = true then a.run ns else b.run ns
  | add a b, ns => addValue (a.run ns) (b.run ns)
  | sum _ e, ns => sumNatValue (some fun n => e.run (ns ++ [n]))

/-- A point with the weight `c * a ^ t * b ^ j` on a region. -/
structure Entry (σ : Type) where
  c : ℚ
  a : ℚ
  b : ℚ
  point : σ

def total (g : σ → ℝ) (t j : ℕ) : List (Entry σ) → ℝ
  | [] => 0
  | e :: es => (e.c : ℝ) * (e.a : ℝ) ^ t * (e.b : ℝ) ^ j * g e.point + total g t j es

theorem total_append (g : σ → ℝ) (t j : ℕ) : ∀ xs ys : List (Entry σ), total g t j (xs ++ ys) = total g t j xs + total g t j ys
  | [], _ => (zero_add _).symm
  | x :: xs, ys => by rw [List.cons_append, total, total, total_append g t j xs ys, add_assoc]

/-- A weight as numbers. -/
def Region.rate (r : Region) : ℚ × ℚ × ℚ → List (Term × ℕ) → Option (ℚ × ℚ × ℚ)
  | w, [] => some w
  | (x, y, z), (b, k) :: ps => (rational b).bind fun b => match k with
    | 0 => r.rate (x * b ^ r.start, y * b ^ r.step, z) ps
    | 1 => r.rate (x, y, z * b) ps
    | _ => none

theorem Region.At.rate {r : Region} {t j : ℕ} {ns : List ℕ} (h : r.At t j ns) : ∀ {ps : List (Term × ℕ)} {w : ℚ × ℚ × ℚ} {x y z : ℚ},
    r.rate w ps = some (x, y, z) → powers ns ((w.1 : ℝ) * (w.2.1 : ℝ) ^ t * (w.2.2 : ℝ) ^ j) ps = (x : ℝ) * (y : ℝ) ^ t * (z : ℝ) ^ j
  | [], _, _, _, _, e => by cases e; rfl
  | (b, k) :: ps, (u, v, w), x, y, z, e => by
    obtain ⟨q, hq, e⟩ := Option.bind_eq_some_iff.1 e
    match k with
    | 0 =>
      rw [← Region.At.rate h (ps := ps) e, powers, rational_value hq, h.first]
      congr 1
      push_cast
      rw [pow_add, pow_mul, mul_pow]; ring
    | 1 =>
      rw [← Region.At.rate h (ps := ps) e, powers, rational_value hq, h.second]
      congr 1
      push_cast
      rw [mul_pow]; ring
    | _+2 => cases e

section
variable (settle : Region → π → Option σ) (nested : List (List (ℕ × ℕ)) → Prog π → Option (List (Entry σ)))

/-- What a program returns on a region. -/
def Prog.on (r : Region) : Prog π → Option (List (Entry σ))
  | reject => some []
  | point p => (settle r p).map fun s => [⟨1, 1, 1, s⟩]
  | scale c ps e => ((rational c).bind fun c => r.rate (c, 1, 1) ps).bind fun (x, y, z) => (e.on r).map (List.map fun e => ⟨x * e.c, y * e.a, z * e.b, e.point⟩)
  | choose c a b => match c.settled r.sign with
    | some true => a.on r
    | some false => b.on r
    | none => none
  | add a b => (a.on r).bind fun xs => (b.on r).map (xs ++ ·)
  | sum cuts e => nested cuts e

variable {settle nested value} {f : α → Option ℝ} {g : σ → ℝ}

private theorem total_scaled (x y z : ℚ) (t j : ℕ) : ∀ es : List (Entry σ),
    total g t j (es.map fun e => ⟨x * e.c, y * e.a, z * e.b, e.point⟩) = (x : ℝ) * (y : ℝ) ^ t * (z : ℝ) ^ j * total g t j es
  | [] => (mul_zero _).symm
  | e :: es => by
    rw [List.map_cons, total, total, total_scaled x y z t j es]
    push_cast
    rw [mul_pow, mul_pow]; ring

theorem Prog.on_run {r : Region} {t j : ℕ} {ns : List ℕ} (h : r.At t j ns) (hs : ∀ p s, settle r p = some s → f (value p ns) = some (g s))
    (hn : ∀ cuts e es, nested cuts e = some es → probe ((Prog.sum cuts e).run value ns) f = some (total g t j es)) :
    ∀ {e : Prog π} {es}, e.on settle nested r = some es → probe (e.run value ns) f = some (total g t j es)
  | reject, _, e => by cases e; rfl
  | point p, _, e => by
    obtain ⟨s, hs', rfl⟩ := Option.map_eq_some_iff.1 e
    show f (value p ns) = _
    rw [hs p s hs']; simp [total]
  | scale c ps e, _, h' => by
    obtain ⟨⟨x, y, z⟩, hr, h'⟩ := Option.bind_eq_some_iff.1 h'
    obtain ⟨es, he, rfl⟩ := Option.map_eq_some_iff.1 h'
    obtain ⟨c, hc, hr⟩ := Option.bind_eq_some_iff.1 hr
    have w := h.rate hr
    simp only [Rat.cast_one, one_pow, mul_one] at w
    rw [run, Atomic.probe_scale, on_run h hs hn he, rational_value hc, w, total_scaled]; rfl
  | choose c a b, _, e => by
    unfold on at e
    show probe (if c.holds (reals ns) = true then a.run value ns else b.run value ns) _ = _
    split at e
    · rename_i hc; rw [Cond.settled_value _ h.signs hc, if_pos rfl]; exact on_run h hs hn e
    · rename_i hc; rw [Cond.settled_value _ h.signs hc, if_neg Bool.false_ne_true]; exact on_run h hs hn e
    · cases e
  | add a b, _, e => by
    obtain ⟨xs, hx, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.1 e
    rw [run, Atomic.probe_add, on_run h hs hn hx, on_run h hs hn hy, total_append]; rfl
  | sum cuts e, _, h' => hn cuts e _ h'
end
end

/-! The sum over the second index. -/

private theorem equal_sum {u v : ℕ → ℝ} {a b : ℝ} (h : HasSum u a) (hu : ∀ i, v i = u i) (hb : a = b) : HasSum v b := hb ▸ h.congr_fun hu

private theorem geometric_behind {b : ℝ} (h0 : 0 ≤ b) (h1 : b < 1) (x : ℝ) (k : ℕ) :
    HasSum (fun j : ℕ => if k ≤ j then x * b ^ j else 0) (x * b ^ k / (1 - b)) := by
  rw [← hasSum_nat_add_iff' k, Finset.sum_eq_zero (fun j hj => if_neg (not_le.2 (Finset.mem_range.1 hj))), sub_zero, div_eq_mul_inv]
  refine ((hasSum_geometric_of_lt_one h0 h1).mul_left (x * b ^ k)).congr_fun fun j => ?_
  rw [if_pos (Nat.le_add_left _ _), pow_add]; ring

section
variable {π σ α : Type}

/-- The sum of a weight over the second index, from a line on. -/
def Entry.behind (l : ℕ × ℕ) (e : Entry σ) : Entry σ := ⟨e.c * e.b ^ l.2 / (1 - e.b), e.a * e.b ^ l.1, 1, e.point⟩
def Entry.negated (e : Entry σ) : Entry σ := ⟨-e.c, e.a, e.b, e.point⟩
def convergent (es : List (Entry σ)) : Bool := es.all fun e => decide (0 ≤ e.b ∧ e.b < 1)

private theorem total_negated (g : σ → ℝ) (t j : ℕ) : ∀ es : List (Entry σ), total g t j (es.map .negated) = -total g t j es
  | [] => neg_zero.symm
  | e :: es => by
    rw [List.map_cons, total, total, total_negated g t j es]
    simp only [Entry.negated]; push_cast; ring

private theorem total_behind (g : σ → ℝ) (l : ℕ × ℕ) (t : ℕ) : ∀ es : List (Entry σ), convergent es = true →
    HasSum (fun j : ℕ => if l.1 * t + l.2 ≤ j then total g t j es else 0) (total g t 0 (es.map (.behind l)))
  | [], _ => by simp only [total, ite_self]; exact hasSum_zero
  | e :: es, h => by
    rw [convergent, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h0, h1⟩, h⟩ := h
    have first := geometric_behind (b := e.b) (by exact_mod_cast h0) (by exact_mod_cast h1) ((e.c : ℝ) * (e.a : ℝ) ^ t * g e.point) (l.1 * t + l.2)
    have sum := first.add (total_behind g l t es h)
    rw [List.map_cons, total]
    refine equal_sum sum (fun j => ?_) ?_
    · by_cases hj : l.1 * t + l.2 ≤ j
      · simp only [if_pos hj, total]; ring
      · simp only [if_neg hj, add_zero]
    · refine congrArg (· + _) ?_
      simp only [Entry.behind]
      push_cast
      rw [pow_add, pow_mul, mul_pow]; ring

variable (settle : Region → π → Option σ)

/-- The program on the lines `l`, `hs` that ascend, and on what is between them. -/
def walk (s m : ℕ) (e : Prog π) (l : ℕ × ℕ) : List (ℕ × ℕ) → Option (List (Entry σ))
  | [] => (e.on settle (fun _ _ => none) ⟨s, m, l, none⟩).bind fun es => if convergent es then some (es.map (.behind l)) else none
  | h :: hs => if l.1 ≤ h.1 ∧ l.2 ≤ h.2 then (e.on settle (fun _ _ => none) ⟨s, m, l, some h⟩).bind fun es =>
      if convergent es then (walk s m e h hs).map fun rest => es.map (.behind l) ++ ((es.map (.behind h)).map .negated ++ rest) else none
    else none

variable {settle} {value : π → List ℕ → α} {f : α → Option ℝ} {g : σ → ℝ}
  (sound : ∀ r p o, settle r p = some o → ∀ t j ns, Region.At r t j ns → f (value p ns) = some (g o))
include sound

theorem walk_run {s m : ℕ} {e : Prog π} (t : ℕ) : ∀ (hs : List (ℕ × ℕ)) (l : ℕ × ℕ) (es : List (Entry σ)), walk settle s m e l hs = some es →
    ∃ v : ℕ → ℝ, (∀ j, l.1 * t + l.2 ≤ j → probe (e.run value ([s + m * t] ++ [j])) f = some (v j)) ∧
      HasSum (fun j => if l.1 * t + l.2 ≤ j then v j else 0) (total g t 0 es)
  | [], l, _, h => by
    obtain ⟨es, he, h⟩ := Option.bind_eq_some_iff.1 h
    split_ifs at h with hc
    cases h
    have here : ∀ j, l.1 * t + l.2 ≤ j → (⟨s, m, l, none⟩ : Region).At t j ([s + m * t] ++ [j]) := fun j hj => ⟨⟨hj, fun _ e => nomatch e⟩, rfl, rfl⟩
    exact ⟨fun j => total g t j es, fun j hj => Prog.on_run (here j hj) (fun _ _ h => sound _ _ _ h _ _ _ (here j hj)) (fun _ _ _ h => by cases h) he, total_behind g l t es hc⟩
  | h :: hs, l, _, e' => by
    unfold walk at e'
    split_ifs at e' with order
    obtain ⟨es, he, e'⟩ := Option.bind_eq_some_iff.1 e'
    split_ifs at e' with hc
    obtain ⟨rest, hr, rfl⟩ := Option.map_eq_some_iff.1 e'
    obtain ⟨v, hv, sum⟩ := walk_run t hs h rest hr
    have le : l.1 * t + l.2 ≤ h.1 * t + h.2 := Nat.add_le_add (Nat.mul_le_mul_right t order.1) order.2
    refine ⟨fun j => if h.1 * t + h.2 ≤ j then v j else total g t j es, fun j hj => ?_, ?_⟩
    · by_cases hh : h.1 * t + h.2 ≤ j
      · simp only [if_pos hh]; exact hv j hh
      · simp only [if_neg hh]
        have here : (⟨s, m, l, some h⟩ : Region).At t j ([s + m * t] ++ [j]) := ⟨⟨hj, fun _ e => by cases e; exact not_le.1 hh⟩, rfl, rfl⟩
        exact Prog.on_run here (fun _ _ h => sound _ _ _ h _ _ _ here) (fun _ _ _ h => by cases h) he
    · rw [total_append, total_append, total_negated]
      refine ((total_behind g l t es hc).add ((total_behind g h t es hc).neg.add sum)).congr_fun fun j => ?_
      by_cases hj : l.1 * t + l.2 ≤ j
      · by_cases hh : h.1 * t + h.2 ≤ j
        · simp only [if_pos hj, if_pos hh]; ring
        · simp only [if_pos hj, if_neg hh]; ring
      · simp only [if_neg hj, if_neg (fun hh => hj (le.trans hh))]; ring

theorem walk_sum {s m : ℕ} {e : Prog π} (t : ℕ) {hs : List (ℕ × ℕ)} {es : List (Entry σ)} (h : walk settle s m e (0, 0) hs = some es) :
    probe (sumNatValue (some fun j => e.run value ([s + m * t] ++ [j]))) f = some (total g t 0 es) := by
  obtain ⟨v, hv, sum⟩ := walk_run sound t hs (0, 0) es h
  simp only [Nat.zero_mul, Nat.zero_add, Nat.zero_le, if_true, forall_true_left] at hv sum
  rw [probe_nat_sum]
  exact Summation.of_hasSum _ _ _ _ hv sum.summable.norm sum

omit sound in
variable (settle) in
/-- The program at the values `s + m * t` of the first index. For the second one it is divided at the lines of the place `k`. -/
def Prog.strip (s m k : ℕ) (e : Prog π) : Option (List (Entry σ)) :=
  e.on settle (fun cuts e => walk settle s m e (0, 0) (cuts.getD k [])) ⟨s, m, (0, 0), some (0, 1)⟩

theorem strip_run {s m k : ℕ} {e : Prog π} {es : List (Entry σ)} (h : e.strip settle s m k = some es) (t : ℕ) :
    probe (e.run value [s + m * t]) f = some (total g t 0 es) := by
  have here : (⟨s, m, (0, 0), some (0, 1)⟩ : Region).At t 0 [s + m * t] := ⟨⟨by simp, fun _ e => by cases e; simp⟩, rfl, rfl⟩
  exact Prog.on_run here (fun _ _ h => sound _ _ _ h _ _ _ here) (fun _ _ _ h => walk_sum sound t h) h
end

/-! The sum over the first index. -/

/-- A series from its parts at the values that leave the same remainder. -/
theorem strided {u : ℕ → ℝ} {m : ℕ} (hm : 0 < m) {a : ℕ → ℝ} (h : ∀ r < m, HasSum (fun t => u (r + m * t)) (a r)) :
    HasSum u (∑ r ∈ Finset.range m, a r) := by
  have parts : ∀ r ∈ Finset.range m, HasSum (fun i => if i % m = r then u i else 0) (a r) := fun r hr => by
    have hr := Finset.mem_range.1 hr
    have inj : Function.Injective fun t => r + m * t := fun x y e => Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel e)
    refine (inj.hasSum_iff fun i hi => if_neg fun e => hi ⟨i / m, ?_⟩).1 ((h r hr).congr_fun fun t => ?_)
    · show r + m * (i / m) = i
      rw [← e]; exact Nat.mod_add_div i m
    · show (if (r + m * t) % m = r then _ else _) = _
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr, if_pos rfl]
  refine (hasSum_sum parts).congr_fun fun i => ?_
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 (Nat.mod_lt i hm))]

section
variable {π σ α : Type}

def mass (g : σ → ℝ) : List (ℚ × σ) → ℝ
  | [] => 0
  | (c, s) :: es => c * g s + mass g es
theorem mass_append (g : σ → ℝ) : ∀ xs ys : List (ℚ × σ), mass g (xs ++ ys) = mass g xs + mass g ys
  | [], _ => (zero_add _).symm
  | (_, _) :: xs, ys => by rw [List.cons_append, mass, mass, mass_append g xs ys, add_assoc]

/-- The weights at one value of the index, and their sums over all of them. -/
def single (es : List (Entry σ)) : List (ℚ × σ) := es.map fun e => (e.c, e.point)
def series (es : List (Entry σ)) : Option (List (ℚ × σ)) :=
  if es.all fun e => decide (0 ≤ e.a ∧ e.a < 1) then some (es.map fun e => (e.c / (1 - e.a), e.point)) else none

theorem single_total (g : σ → ℝ) : ∀ es : List (Entry σ), total g 0 0 es = mass g (single es)
  | [] => rfl
  | e :: es => by
    show _ + total g 0 0 es = (e.c : ℝ) * g e.point + mass g (single es)
    rw [single_total g es]; simp

theorem series_total (g : σ → ℝ) : ∀ {es : List (Entry σ)} {ys}, series es = some ys → HasSum (fun t => total g t 0 es) (mass g ys)
  | [], _, h => by cases h; exact hasSum_zero
  | e :: es, _, h => by
    unfold series at h
    split_ifs at h with hc
    cases h
    rw [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨h0, h1⟩, hc⟩ := hc
    have rest := series_total g (es := es) (if_pos hc)
    have first := (hasSum_geometric_of_lt_one (r := (e.a : ℝ)) (by exact_mod_cast h0) (by exact_mod_cast h1)).mul_left ((e.c : ℝ) * g e.point)
    rw [List.map_cons, mass]
    refine equal_sum (first.add rest) (fun t => ?_) ?_
    · rw [total]; simp only [pow_zero]; ring
    · push_cast; ring

/-- Collect what the numbers below `n` contribute. -/
def gather (h : ℕ → Option (List (ℚ × σ))) : ℕ → Option (List (ℚ × σ))
  | 0 => some []
  | n+1 => (gather h n).bind fun xs => (h n).map (xs ++ ·)

theorem gather_mass (g : σ → ℝ) {h : ℕ → Option (List (ℚ × σ))} : ∀ {n : ℕ} {es}, gather h n = some es →
    ∃ w : ℕ → List (ℚ × σ), (∀ k < n, h k = some (w k)) ∧ mass g es = ∑ k ∈ Finset.range n, mass g (w k)
  | 0, _, e => by cases e; exact ⟨fun _ => [], nofun, rfl⟩
  | n+1, _, e => by
    obtain ⟨xs, hx, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨w, hw, sum⟩ := gather_mass g hx
    refine ⟨fun k => if k < n then w k else ys, fun k hk => ?_, ?_⟩
    · by_cases h' : k < n
      · simp only [if_pos h']; exact hw k h'
      · obtain rfl : k = n := by omega
        simp only [if_neg h']; exact hy
    · rw [mass_append, sum, Finset.sum_range_succ]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k hk => ?_) ?_
      · simp only [if_pos (Finset.mem_range.1 hk)]
      · simp only [lt_irrefl, if_false]

variable (settle : Region → π → Option σ)

/-- The points that a program returns with their weights, where the first index
has rows of its own below `rows`, and behind them parts by its remainder modulo `classes`. -/
def Prog.shares (rows classes : ℕ) (e : Prog π) : Option (List (ℚ × σ)) :=
  if 0 < classes then (gather (fun k => (e.strip settle k 0 k).map single) rows).bind fun xs =>
    (gather (fun k => (e.strip settle (rows + k) classes (rows + k)).bind series) classes).map (xs ++ ·)
  else none

variable {settle} {value : π → List ℕ → α} {f : α → Option ℝ} {g : σ → ℝ}
  (sound : ∀ r p o, settle r p = some o → ∀ t j ns, Region.At r t j ns → f (value p ns) = some (g o))
include sound

theorem shares_run {rows classes : ℕ} {e : Prog π} {es : List (ℚ × σ)} (h : e.shares settle rows classes = some es) :
    probe (sumNatValue (some fun i => e.run value [i])) f = some (mass g es) := by
  unfold Prog.shares at h
  split_ifs at h with positive
  obtain ⟨xs, hx, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨w, hw, first⟩ := gather_mass g hx
  obtain ⟨w', hw', rest⟩ := gather_mass g hy
  set u : ℕ → ℝ := fun i => (probe (e.run value [i]) f).getD 0 with hu
  have rows_ : ∀ k < rows, probe (e.run value [k]) f = some (mass g (w k)) := fun k hk => by
    obtain ⟨es, he, e'⟩ := Option.map_eq_some_iff.1 (hw k hk)
    have := strip_run sound he 0
    rwa [Nat.zero_mul, Nat.add_zero, single_total, e'] at this
  have classes_ : ∀ k < classes, ∃ es, series es = some (w' k) ∧ ∀ t, probe (e.run value [rows + k + classes * t]) f = some (total g t 0 es) :=
    fun k hk => by
      obtain ⟨es, he, e'⟩ := Option.bind_eq_some_iff.1 (hw' k hk)
      exact ⟨es, e', strip_run sound he⟩
  have all : ∀ i, probe (e.run value [i]) f = some (u i) := fun i => by
    have : ∃ y, probe (e.run value [i]) f = some y := by
      by_cases hi : i < rows
      · exact ⟨_, rows_ i hi⟩
      · obtain ⟨es, _, he⟩ := classes_ ((i - rows) % classes) (Nat.mod_lt _ positive)
        have := he ((i - rows) / classes)
        rw [Nat.add_assoc, Nat.mod_add_div, Nat.add_sub_of_le (not_lt.1 hi)] at this
        exact ⟨_, this⟩
    obtain ⟨y, hy⟩ := this
    simp only [hu, hy, Option.getD_some]
  have sum : HasSum u (mass g (xs ++ ys)) := by
    rw [mass_append, first, rest, ← hasSum_nat_add_iff' rows]
    have e1 : ∑ k ∈ Finset.range rows, u k = ∑ k ∈ Finset.range rows, mass g (w k) :=
      Finset.sum_congr rfl fun k hk => by rw [hu]; simp only [rows_ k (Finset.mem_range.1 hk), Option.getD_some]
    rw [e1, add_sub_cancel_left]
    refine strided positive fun k hk => ?_
    obtain ⟨es, he, run⟩ := classes_ k hk
    refine (series_total g he).congr_fun fun t => ?_
    rw [hu]; simp only [show k + classes * t + rows = rows + k + classes * t by ring, run t, Option.getD_some]
  rw [probe_nat_sum]
  exact Summation.of_hasSum _ _ _ _ all sum.summable.norm sum
end

/-! Programs with a finite law. -/

section
variable {π σ α : Type} [DecidableEq σ]

/-- The weight of a point that several parts return. -/
def weigh (o : σ) : List (ℚ × σ) → ℚ
  | [] => 0
  | (c, s) :: es => if s = o then c + weigh o es else weigh o es

/-- The weights of equal points add up to those that are shown. -/
def gives : List (ℚ × σ) → List (Option (Term × σ)) → Bool
  | es, [] => es.isEmpty
  | es, none :: ss => gives es ss
  | es, some (p, o) :: ss => decide (rational p = some (weigh o es)) && gives (es.filter fun e => decide (e.2 ≠ o)) ss

private theorem mass_split (g : σ → ℝ) (o : σ) : ∀ es : List (ℚ × σ), mass g es = weigh o es * g o + mass g (es.filter fun e => decide (e.2 ≠ o))
  | [] => by simp [mass, weigh]
  | (c, s) :: es => by
    rw [mass, weigh, mass_split g o es]
    by_cases h : s = o
    · subst h; rw [if_pos rfl, List.filter_cons_of_neg (by simp)]; push_cast; ring
    · rw [if_neg h, List.filter_cons_of_pos (by simpa using h), mass]; ring

theorem gives_outputs {shown : σ → α} {f : α → Option ℝ} {g : σ → ℝ} (hf : ∀ o, f (shown o) = some (g o)) : ∀ {ss : List (Option (Term × σ))} {es : List (ℚ × σ)},
    gives es ss = true → probe (outputs shown ss) f = some (mass g es)
  | [], es, h => by
    cases es with
    | nil => rfl
    | cons _ _ => cases h
  | none :: ss, _, h => gives_outputs hf (ss := ss) h
  | some (p, o) :: ss, es, h => by
    rw [gives, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [outputs, Atomic.probe_add, gives_outputs hf h.2, mass_split _ o es, ← rational_value h.1 []]
    show Value.add (Value.mul _ (f (shown o))) _ = _
    rw [hf]; rfl

/-- How a program is divided: one index at certain numbers, or the first one of
two into rows and the remainders behind them. -/
inductive Division where
  | one (cuts : List (ℕ × ℕ))
  | two (rows classes : ℕ)

/-- The program with the sum over its first index. A single index is the second one of two. -/
def Division.run (value : π → List ℕ → α) (e : Prog π) : Division → Option (D α)
  | one _ => sumNatValue (some fun j => e.run value ([0] ++ [j]))
  | two _ _ => sumNatValue (some fun i => e.run value [i])
def Division.weights (settle : Region → π → Option σ) (e : Prog π) : Division → Option (List (ℚ × σ))
  | one cuts => (walk settle 0 0 e (0, 0) cuts).map single
  | two rows classes => e.shares settle rows classes
def Division.finite (settle : Region → π → Option σ) (e : Prog π) (v : Division) (ss : List (Option (Term × σ))) : Bool :=
  match v.weights settle e with
  | some es => gives es ss
  | none => false

theorem Division.tests {settle : Region → π → Option σ} {value : π → List ℕ → α} {shown : σ → α} {e : Prog π} {v : Division}
    {ss : List (Option (Term × σ))} (sound : ∀ r p o, settle r p = some o → ∀ t j ns, Region.At r t j ns → value p ns = shown o)
    (h : v.finite settle e ss = true) {f : α → Option ℝ} (hf : ∀ o, Value.Defined (f (shown o))) : probe (v.run value e) f = probe (outputs shown ss) f := by
  choose g hg using hf
  unfold Division.finite at h
  split at h
  · rename_i es he
    have sound' : ∀ r p o, settle r p = some o → ∀ t j ns, Region.At r t j ns → f (value p ns) = some (g o) :=
      fun r p o h t j ns a => (congrArg f (sound r p o h t j ns a)).trans (hg o)
    refine Eq.trans ?_ (gives_outputs hg h).symm
    cases v with
    | one cuts =>
      obtain ⟨es, hw, rfl⟩ := Option.map_eq_some_iff.1 he
      exact (walk_sum sound' 0 hw).trans (congrArg some (single_total _ es))
    | two rows classes => exact shares_run sound' he
  · cases h
end

section
open NullRows (Pruning scores markers)
open Uniform.Cuts (sampled markSampled)
variable {α : Type} (pack : (ℕ → Bool × ℤ) → α)

/-- The point with certain coordinates, and the same with a mark, where a failure has no point. -/
def sample (ds : List Digit) (ns : List ℕ) : α := pack (readingAt (readings ds ns))
def mark : Option (List Digit) → List ℕ → D α
  | none, _ => .zero
  | some ds, ns => .dirac (sample pack ds ns)
def markDigits (r : Region) : Option (List Digit) → Option (Option (List (Bool × ℤ)))
  | none => some none
  | some ds => (digits r ds).map some

/-- The program as a finite law, for tests of its points. The law is `out`, as a
program that adds its points one after the other. -/
def prune (e : Prog (List Digit)) (v : Division) (ss : List (Option (Term × List (Bool × ℤ)))) (h : v.finite digits e ss = true)
    {d : Option (D α)} (hd : d = v.run (sample pack) e) {out : Option (D α)} (ho : out = outputs (sampled pack) ss) : Pruning (scores (α := α)) where
  input := d
  output := out
  tests := by
    rintro _ ⟨f, rfl⟩
    rw [hd, ho]
    exact Division.tests (settle := digits) (fun _ _ _ h _ _ _ a => congrArg (fun vs => pack (readingAt vs)) (digits_value a h)) h fun _ => ⟨_, rfl⟩

/-- The same with marks, for tests of the values behind them as well. -/
def pruneMarks (e : Prog (Option (List Digit))) (v : Division) (ss : List (Option (Term × Option (List (Bool × ℤ))))) (h : v.finite markDigits e ss = true)
    {d : Option (D (D α))} (hd : d = v.run (mark pack) e) {out : Option (D (D α))} (ho : out = outputs (markSampled pack) ss) :
    Pruning (markers (α := α)) where
  input := d
  output := out
  tests t ht := by
    have sound : ∀ r p o, markDigits r p = some o → ∀ t j ns, Region.At r t j ns → mark pack p ns = markSampled pack o := fun r p o h t j ns a => by
      cases p with
      | none => cases h; rfl
      | some ds =>
        obtain ⟨vs, hv, rfl⟩ := Option.map_eq_some_iff.1 h
        exact congrArg (fun vs => Presentation.dirac (pack (readingAt vs))) (digits_value a hv)
    rw [hd, ho]
    refine Division.tests sound h fun o => ?_
    rcases ht with ⟨f, rfl⟩ | ⟨f, rfl⟩
    · exact ⟨_, rfl⟩
    · cases o <;> exact ⟨_, rfl⟩
end

/-! One index that returns a point on an interval, and nothing elsewhere. The
interval starts the series: what is left are all weights of a geometric law, or
the first ones of it. The size of the bounds does not matter here. -/

section
open Series (rows)
variable {α : Type}

def Prog.returns (e : Prog Unit) (r : Region) : Option (List (Entry Unit)) := e.on (fun _ _ => some ()) (fun _ _ => none) r
def Prog.silent (e : Prog Unit) (r : Region) : Bool := match e.returns r with | some [] => true | _ => false
def Prog.speaks (e : Prog Unit) (r : Region) : Bool := match e.returns r with | some [x] => decide (x.c = 1 ∧ x.b = 1) | _ => false

/-- The point is returned from `lo` on, by `n` numbers or by all of them. -/
def Prog.window (e : Prog Unit) (lo : ℕ) : Option ℕ → Bool
  | none => (decide (lo = 0) || e.silent ⟨0, 0, (0, 0), some (0, lo)⟩) && e.speaks ⟨0, 0, (0, lo), none⟩
  | some n => (decide (lo = 0) || e.silent ⟨0, 0, (0, 0), some (0, lo)⟩) && e.speaks ⟨0, 0, (0, lo), some (0, lo + n)⟩ && e.silent ⟨0, 0, (0, lo + n), none⟩

/-- The weights of the interval. -/
def spanned : Option ℕ → Series.Weight
  | none => .geometric
  | some n => .cut n

/-- The program as a function of its index, where it returns the point `x j` at `j`. -/
abbrev Prog.returned (e : Prog Unit) (x : ℕ → α) (j : ℕ) : Option (D α) := e.run (fun _ ns => x (ns.getD 1 0)) ([0] ++ [j])

variable {e : Prog Unit} {x : ℕ → α} {f : α → Option ℝ} {g : ℕ → ℝ} {j : ℕ} (hf : ∀ j, f (x j) = some (g j))
include hf

private theorem silent_run {r : Region} (h : e.silent r = true) (hr : r.At 0 j ([0] ++ [j])) : probe (e.returned x j) f = some 0 := by
  unfold Prog.silent at h
  split at h
  · rename_i he
    exact Prog.on_run (g := fun _ => g j) hr (fun _ _ _ => hf j) (fun _ _ _ h => by cases h) he
  · cases h

private theorem speaks_run {r : Region} (h : e.speaks r = true) (hr : r.At 0 j ([0] ++ [j])) : probe (e.returned x j) f = some (g j) := by
  unfold Prog.speaks at h
  split at h
  · rename_i y he
    obtain ⟨hc, hb⟩ := of_decide_eq_true h
    refine (Prog.on_run (g := fun _ => g j) hr (fun _ _ _ => hf j) (fun _ _ _ h => by cases h) he).trans ?_
    simp [total, hc, hb]
  · cases h

private theorem first_part {lo : ℕ} (h : (decide (lo = 0) || e.silent ⟨0, 0, (0, 0), some (0, lo)⟩) = true) (hj : j < lo) :
    probe (e.returned x j) f = some 0 := by
  rcases Bool.or_eq_true_iff.1 h with h | h
  · obtain rfl := of_decide_eq_true h; exact absurd hj (Nat.not_lt_zero j)
  · exact silent_run hf h ⟨⟨by simp, fun _ e => by cases e; simpa using hj⟩, rfl, rfl⟩

private theorem window_run {lo : ℕ} {n : Option ℕ} (h : e.window lo n = true) : (j < lo → probe (e.returned x j) f = some 0) ∧
    ∀ i, probe (e.returned x (lo + i)) f = some ((spanned n).term 1 i * g (lo + i)) := by
  cases n with
  | none =>
    rw [Prog.window, Bool.and_eq_true] at h
    refine ⟨first_part hf h.1, fun i => ?_⟩
    rw [speaks_run hf h.2 ⟨⟨by simp, fun _ e => by cases e⟩, rfl, rfl⟩]
    simp [spanned, Series.Weight.term]
  | some n =>
    rw [Prog.window, Bool.and_eq_true, Bool.and_eq_true] at h
    refine ⟨first_part hf h.1.1, fun i => ?_⟩
    by_cases hi : i < n
    · rw [speaks_run hf h.1.2 ⟨⟨by simp, fun _ e => by cases e; simpa using hi⟩, rfl, rfl⟩]
      simp [spanned, Series.Weight.term, hi]
    · rw [silent_run hf h.2 ⟨⟨by simpa using not_lt.1 hi, fun _ e => by cases e⟩, rfl, rfl⟩]
      simp [spanned, Series.Weight.term, hi]

private theorem window_test {lo : ℕ} {n : Option ℕ} (h : e.window lo n = true) {p q p' : ℝ} {X : ℕ → Option ℝ} {z : ℕ → ℝ} {k : ℕ → Option (D α)}
    (hX : ∀ i, X i = some (p * z i)) (hz : ∀ i, q ^ i = z i) (hk : ∀ i, k i = e.returned x i) (hp : p * q ^ lo = p') {y : ℕ → α}
    (hy : ∀ i, x (lo + i) = y i) : probe (sumNatValue (some fun i => scaleValue (X i) (k i))) f = probe (rows (spanned n) p' q y) f := by
  rw [rows, seriesD, probe_nat_sum, probe_nat_sum]
  let shift : ℕ ↪ ℕ := ⟨fun i => lo + i, fun _ _ h => Nat.add_left_cancel h⟩
  rw [SummationTails.reindex norm norm_zero shift _ fun i hi => by
    rw [hX, hk, Atomic.probe_scale, (window_run hf h).1 (not_le.1 fun h => hi ⟨i - lo, Nat.add_sub_of_le h⟩)]
    simp [Value.mul]]
  congr 2
  funext i
  show probe (scaleValue (X (lo + i)) (k (lo + i))) _ = Value.mul (some (p' * (spanned n).term (q ^ i) i)) (f (y i))
  rw [hX, hk, Atomic.probe_scale, (window_run (j := 0) hf h).2 i, ← hy, hf, ← hz, ← hp, pow_add]
  refine congrArg some ?_
  cases n with
  | none => simp only [spanned, Series.Weight.term]; ring
  | some n => simp only [spanned, Series.Weight.term]; split_ifs <;> ring
omit hf

/-- The program is a series from the first number of the interval on. -/
theorem window {lo : ℕ} {n : Option ℕ} (h : e.window lo n = true) {p q p' : ℝ} {X : ℕ → Option ℝ} {z : ℕ → ℝ} {k : ℕ → Option (D α)}
    (hX : ∀ i, X i = some (p * z i)) (hz : ∀ i, q ^ i = z i) (hk : ∀ i, k i = e.returned x i) (hp : p * q ^ lo = p') {y : ℕ → α}
    (hy : ∀ i, x (lo + i) = y i) : TotalEq (sumNatValue (some fun i => scaleValue (X i) (k i))) (rows (spanned n) p' q y) :=
  fun f => window_test (x := x) (f := fun y => some (f y)) (g := fun j => f (x j)) (fun _ => rfl) h hX hz hk hp hy

/-- The same with marks. -/
theorem markedWindow {lo : ℕ} {n : Option ℕ} (h : e.window lo n = true) {p q p' : ℝ} {X : ℕ → Option ℝ} {z : ℕ → ℝ} {k : ℕ → Option (D (D α))}
    (hX : ∀ i, X i = some (p * z i)) (hz : ∀ i, q ^ i = z i) (hk : ∀ i, k i = e.returned (fun i => δᵐ (x i)) i) (hp : p * q ^ lo = p') {y : ℕ → α}
    (hy : ∀ i, x (lo + i) = y i) :
    NullRows.Agree NullRows.markers (sumNatValue (some fun i => scaleValue (X i) (k i))) (rows (spanned n) p' q fun i => δᵐ (y i)) := by
  have moved : ∀ i, (fun i => δᵐ (x i)) (lo + i) = δᵐ (y i) := fun i => congrArg _ (hy i)
  rintro _ (⟨f, rfl⟩ | ⟨f, rfl⟩)
  · exact window_test (x := fun i => δᵐ (x i)) (f := fun y => some (f y)) (g := fun j => f (δᵐ (x j))) (fun _ => rfl) h hX hz hk hp moved
  · exact window_test (x := fun i => δᵐ (x i)) (f := fun d => integrate d fun y => some (f y)) (g := fun j => f (x j)) (fun _ => rfl) h hX hz hk hp moved

/-- One term has one point, also behind marks. -/
theorem alone {d : Option (D α)} {p q : ℝ} {y : ℕ → α} {v : α} (h : TotalEq d (rows (.cut 1) p q y)) (hv : y 0 = v) :
    TotalEq d (rows (.cut 1) p q fun _ => v) := hv ▸ transfer_raw h (Series.alone y)

theorem markedAlone {d : Option (D (D α))} {p q : ℝ} {y : ℕ → α} {v : α} (h : NullRows.Agree NullRows.markers d (rows (.cut 1) p q fun i => δᵐ (y i)))
    (hv : y 0 = v) : NullRows.Agree NullRows.markers d (rows (.cut 1) p q fun _ => δᵐ v) := by
  subst hv
  rintro _ (⟨f, rfl⟩ | ⟨f, rfl⟩)
  · exact (h _ (.inl ⟨f, rfl⟩)).trans (Series.alone (fun i => δᵐ (y i)) f)
  · have behind : ∀ z : ℕ → α, probe (rows (.cut 1) p q fun i => δᵐ (z i)) (fun d => integrate d fun y => some (f y)) =
        probe (rows (.cut 1) p q z) (fun y => some (f y)) := fun z => by
      rw [rows, rows, seriesD, seriesD, probe_nat_sum, probe_nat_sum]; rfl
    exact (h _ (.inr ⟨f, rfl⟩)).trans ((behind y).trans ((Series.alone y f).trans (behind fun _ => y 0).symm))

/-- Points on a line, from a number on. -/
theorem moved {x y : ℕ → α} {embed : α → ℝ} (injective : Function.Injective embed) {a s b : ℝ} (lo : ℕ) (hx : ∀ i, embed (x i) = a + s * i)
    (hy : ∀ i, embed (y i) = b + s * i) (h : a + s * lo = b) (i : ℕ) : x (lo + i) = y i :=
  injective (by rw [hx, hy, ← h]; push_cast; ring)

/-- The first of them. -/
theorem starts {y : ℕ → α} {v : α} {embed : α → ℝ} (injective : Function.Injective embed) {s b : ℝ} (hy : ∀ i, embed (y i) = b + s * i)
    (hv : embed v = b) : y 0 = v := injective (by rw [hy, hv, Nat.cast_zero, mul_zero, add_zero])
end

/-- An interval in a program with a constant factor. -/
theorem _root_.QSym.Distribution.Series.Around.agree {T : NullRows.Tests α} {c p q p' : ℝ} {w : Series.Weight} {d e : Option (D α)} {x : ℕ → α}
    (h : Series.Around c d e) (hc : c ≠ 0) (g : NullRows.Agree T e (Series.rows w p q x)) (hp : c * p = p') :
    NullRows.Agree T d (Series.rows w p' q x) :=
  fun f hf => (h _).trans ((congrArg (Value.mul (some c)) (g f hf)).trans (Series.probe_rows hc hp x _).symm)

#qsym_check_axioms window
#qsym_check_axioms markedWindow
#qsym_check_axioms markedAlone
#qsym_check_axioms prune
#qsym_check_axioms pruneMarks
end QSym.Distribution.Index
