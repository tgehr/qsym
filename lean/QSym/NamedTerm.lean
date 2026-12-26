import QSym.PointTerm

/-!
Expressions with functions. A comparison names the functions that occur. Some
of them are variables for it, and every other one is given by these, with a
rule: the exponential of a sum is a product, the logarithm of a product is a
sum, the root of a product is a product, and an odd function changes its sign
with the argument. The arguments are compared in the same way.
-/
set_option linter.unusedSectionVars false
noncomputable section
namespace QSym.RealTerm
variable [Values] [Knowledge] [Sound]

/-- A function in terms of others. The numbers in the list have roots that are
squared in the comparison of the arguments: to the difference that is zero,
the square minus the number is added with the factor behind it. A function
`exp (log x / n)` in the list is raised to the power `n` in the same way. -/
structure Rule where
  g : Term
  r : Term
  roots : List (Term × Term)

/-- The functions in a comparison. -/
structure Names where
  /-- The ones that are variables. -/
  base : List Term
  /-- How many of the first ones are a group of which every product has one at most. -/
  linear : ℕ
  /-- The others, in terms of these. -/
  rules : List Rule
  /-- For the roots that are squared. -/
  roots : List (Term × Term)

/-! Functions in the place of variables. -/

def seek (g : Term) : List Term → ℕ → Option ℕ
  | [], _ => none
  | h :: hs, i => bif h.is g then some i else seek g hs (Nat.succ i)
def replaced (g : Term) : List Rule → Option Term
  | [] => none
  | r :: rs => bif r.g.is g then some r.r else replaced g rs

/-- An expression and its reciprocal. -/
structure Both where
  here : Shape
  under : Shape

def signed : ℤ → Shape
  | .ofNat n => .whole n
  | .negSucc n => .neg (.whole (Nat.succ n))

/-- An expression in variables that stand before the others. -/
def Term.named (look : Term → Both) (k : ℕ) (t : Term) : Both := Term.rec (motive := fun _ => Both)
  (zero := ⟨.whole 0, .whole 0⟩) (one := ⟨.whole 1, .whole 1⟩) (nat := fun n => ⟨.whole n, .part n⟩) (int := fun z => ⟨signed z, .inv (signed z)⟩)
  (rat := fun q => ⟨.mul (signed q.num) (.part q.den), .inv (.mul (signed q.num) (.part q.den))⟩) (atom := fun i => ⟨.atom (Nat.add i k), .atom (Nat.add 64 (Nat.add i k))⟩)
  (neg := fun _ x => ⟨.neg x.here, .neg x.under⟩) (inv := fun _ x => ⟨x.under, x.here⟩)
  (add := fun _ _ x y => ⟨.add x.here y.here, .inv (.add x.here y.here)⟩) (sub := fun _ _ x y => ⟨.sub x.here y.here, .inv (.sub x.here y.here)⟩)
  (mul := fun _ _ x y => ⟨.mul x.here y.here, .mul x.under y.under⟩) (div := fun _ _ x y => ⟨.mul x.here y.under, .mul x.under y.here⟩)
  (pow := fun _ n x => ⟨.pow x.here n, bif Nat.beq n 0 then .whole 1 else .pow x.under n⟩) (fn := fun f a _ => look (.fn f a)) t

/-- No denominator is zero, and all functions are known. -/
def Term.regular (hs : List Fact) (known : Term → Bool) (k : ℕ) (t : Term) : Bool := Term.rec (motive := fun _ => Bool)
  (zero := true) (one := true) (nat := fun _ => true) (int := fun _ => true) (rat := fun _ => true) (atom := fun i => Nat.blt (Nat.add i k) 64)
  (neg := fun _ x => x) (inv := fun a x => x && a.evident hs .apart) (add := fun _ _ x y => x && y) (sub := fun _ _ x y => x && y) (mul := fun _ _ x y => x && y)
  (div := fun _ b x y => x && y && b.evident hs .apart) (pow := fun _ _ x => x) (fn := fun f a _ => known (.fn f a)) t

/-- These are the number and its reciprocal, unless this is not needed. -/
structure Both.Stands (v : ℕ → ℝ) (x : Both) (r : ℝ) : Prop where
  here : x.here.Proper v ∧ x.here.value v = r
  under : r ≠ 0 → x.under.Proper v ∧ x.under.value v = r⁻¹

theorem signed_value (v : ℕ → ℝ) : ∀ z : ℤ, (signed z).Proper v ∧ (signed z).value v = z
  | .ofNat n => ⟨trivial, (Int.cast_natCast n).symm⟩
  | .negSucc n => ⟨trivial, by show -((n + 1 : ℕ) : ℝ) = _; rw [Int.cast_negSucc]⟩

/-- Both by the first one. -/
theorem Both.Stands.of {v : ℕ → ℝ} {a : Shape} {r : ℝ} (h : a.Proper v ∧ a.value v = r) : Both.Stands v ⟨a, .inv a⟩ r :=
  ⟨h, fun n => ⟨⟨h.1, h.2.symm ▸ n⟩, congrArg (·⁻¹) h.2⟩⟩

theorem Term.named_value {hs : List Fact} {known : Term → Bool} {look : Term → Both} {k : ℕ} {xs : List ℝ} {v : ℕ → ℝ} (h : ∀ f ∈ hs, Fact.holds xs f) (hv : ∀ i < 64, v (64 + i) = (v i)⁻¹)
    (place : ∀ i, i + k < 64 → v (i + k) = atomAt xs i) (l : ∀ g, known g = true → (look g).Stands v (g.denote xs)) (t : Term) : t.regular hs known k = true → (t.named look k).Stands v (t.denote xs) := by
  induction t with
  | zero => exact fun _ => ⟨⟨trivial, Nat.cast_zero⟩, fun n => absurd rfl n⟩
  | one => exact fun _ => ⟨⟨trivial, Nat.cast_one⟩, fun _ => ⟨trivial, Nat.cast_one.trans inv_one.symm⟩⟩
  | nat n => exact fun _ => ⟨⟨trivial, rfl⟩, fun e => ⟨fun z => e (by show (n : ℝ) = 0; rw [z, Nat.cast_zero]), rfl⟩⟩
  | int z => exact fun _ => .of (signed_value v z)
  | rat q => exact fun _ => .of ⟨⟨(signed_value v _).1, q.den_nz⟩, by
      show (signed q.num).value v * ((q.den : ℝ))⁻¹ = (q : ℝ)
      rw [(signed_value v _).2, ← div_eq_mul_inv]; exact (Rat.cast_def q).symm⟩
  | atom i =>
    intro e
    have e : i + k < 64 := Nat.le_of_ble_eq_true e
    refine ⟨⟨⟨show i + k < 128 by omega, fun n => absurd (show 64 ≤ i + k from n) (by omega)⟩, place i e⟩, fun n => ⟨⟨show 64 + (i + k) < 128 by omega, fun _ => ?_⟩, ?_⟩⟩
    · show v (64 + (i + k) - 64) ≠ 0
      rw [Nat.add_sub_cancel_left, place i e]; exact n
    · show v (64 + (i + k)) = _
      rw [hv _ e, place i e]; rfl
  | neg a ih =>
    intro e
    have k := ih e
    refine ⟨⟨k.here.1, congrArg (- ·) k.here.2⟩, fun n => ?_⟩
    have := k.under fun z => n (by show -a.denote xs = 0; rw [z, neg_zero])
    exact ⟨this.1, (congrArg (- ·) this.2).trans (inv_neg).symm⟩
  | pow a n ih =>
    intro e
    have k := ih e
    refine ⟨⟨k.here.1, congrArg (· ^ n) k.here.2⟩, fun d => ?_⟩
    cases n with
    | zero => exact ⟨trivial, by show ((1 : ℕ) : ℝ) = (a.denote xs ^ 0)⁻¹; rw [Nat.cast_one, pow_zero, inv_one]⟩
    | succ n =>
      have := k.under fun z => d (by show a.denote xs ^ (n + 1) = 0; rw [z, zero_pow n.succ_ne_zero])
      exact ⟨this.1, (congrArg (· ^ (n + 1)) this.2).trans (inv_pow _ _)⟩
  | inv a ih =>
    intro e
    obtain ⟨e, d⟩ := Bool.and_eq_true_iff.1 e
    have k := ih e
    exact ⟨k.under (Term.evident_spec h d), fun _ => ⟨k.here.1, k.here.2.trans (inv_inv _).symm⟩⟩
  | add a b iha ihb =>
    intro e
    have k := iha (Bool.and_eq_true_iff.1 e).1
    have k' := ihb (Bool.and_eq_true_iff.1 e).2
    exact .of ⟨⟨k.here.1, k'.here.1⟩, congrArg₂ (· + ·) k.here.2 k'.here.2⟩
  | sub a b iha ihb =>
    intro e
    have k := iha (Bool.and_eq_true_iff.1 e).1
    have k' := ihb (Bool.and_eq_true_iff.1 e).2
    exact .of ⟨⟨k.here.1, k'.here.1⟩, congrArg₂ (· - ·) k.here.2 k'.here.2⟩
  | mul a b iha ihb =>
    intro e
    have k := iha (Bool.and_eq_true_iff.1 e).1
    have k' := ihb (Bool.and_eq_true_iff.1 e).2
    refine ⟨⟨⟨k.here.1, k'.here.1⟩, congrArg₂ (· * ·) k.here.2 k'.here.2⟩, fun n => ?_⟩
    have u := k.under (left_ne_zero_of_mul n)
    have u' := k'.under (right_ne_zero_of_mul n)
    exact ⟨⟨u.1, u'.1⟩, (congrArg₂ (· * ·) u.2 u'.2).trans (mul_inv _ _).symm⟩
  | div a b iha ihb =>
    intro e
    obtain ⟨e, d⟩ := Bool.and_eq_true_iff.1 e
    have d : b.denote xs ≠ 0 := Term.evident_spec h d
    have k := iha (Bool.and_eq_true_iff.1 e).1
    have k' := ihb (Bool.and_eq_true_iff.1 e).2
    have u' := k'.under d
    refine ⟨⟨⟨k.here.1, u'.1⟩, (congrArg₂ (· * ·) k.here.2 u'.2).trans (div_eq_mul_inv _ _).symm⟩, fun n => ?_⟩
    have u := k.under fun z => n (by show a.denote xs / b.denote xs = 0; rw [z, zero_div])
    exact ⟨⟨u.1, k'.here.1⟩, (congrArg₂ (· * ·) u.2 k'.here.2).trans (by show _ = (a.denote xs / b.denote xs)⁻¹; rw [inv_div, div_eq_mul_inv, mul_comm])⟩
  | fn f a _ => exact fun e => l _ e

/-! Rules. -/

/-- What a product is the exponential of. -/
def exponent (hs : List Fact) : Term → Option Term
  | .one => some .zero
  | .fn .exp a => some a
  | .inv a => (exponent hs a).map .neg
  | .mul a b => (exponent hs a).bind fun s => (exponent hs b).map (.add s)
  | .div a b => (exponent hs a).bind fun s => (exponent hs b).map (.sub s)
  | .pow a n => (exponent hs a).map (.mul (.nat n))
  | t => if t.evident hs .above then some (.fn .log t) else none

/-- What a sum is the logarithm of. -/
def argument (hs : List Fact) : Term → Option Term
  | .zero => some .one
  | .fn .log a => if a.evident hs .above then some a else none
  | .neg a => (argument hs a).map .inv
  | .add a b => (argument hs a).bind fun s => (argument hs b).map (.mul s)
  | .sub a b => (argument hs a).bind fun s => (argument hs b).map (.div s)
  | .mul (.nat n) a => (argument hs a).map (.pow · n)
  | .div a (.nat n) => bif Nat.beq n 2 then (argument hs a).map (.fn .sqrt) else some (.fn .exp (.div a (.nat n)))
  | t => some (.fn .exp t)

/-- The square of a product. -/
def squared (hs : List Fact) : Term → Option Term
  | .fn .sqrt a => if a.evident hs .least then some a else none
  | .inv a => (squared hs a).map .inv
  | .mul a b => (squared hs a).bind fun s => (squared hs b).map (.mul s)
  | .div a b => (squared hs a).bind fun s => (squared hs b).map (.div s)
  | .pow a n => (squared hs a).map (.pow · n)
  | t => some (.pow t 2)

section
variable {hs : List Fact} {xs : List ℝ} (h : ∀ f ∈ hs, Fact.holds xs f)
include h

theorem exponent_value : ∀ {r e : Term}, exponent hs r = some e → r.denote xs = Real.exp (e.denote xs) := by
  have other : ∀ {t e : Term}, (if t.evident hs .above then some (.fn .log t) else none) = some e → t.denote xs = Real.exp (e.denote xs) := fun {t e} k => by
    split_ifs at k with p
    cases k; exact (Real.exp_log (Term.evident_spec (g := .above) h p)).symm
  intro r
  induction r with
  | one => intro e k; cases k; exact Real.exp_zero.symm
  | inv a ih =>
    intro e k
    obtain ⟨s, hs', rfl⟩ := Option.map_eq_some_iff.1 k
    show (a.denote xs)⁻¹ = Real.exp (-s.denote xs)
    rw [ih hs', Real.exp_neg]
  | mul a b iha ihb =>
    intro e k
    obtain ⟨s, h1, k⟩ := Option.bind_eq_some_iff.1 k
    obtain ⟨u, h2, rfl⟩ := Option.map_eq_some_iff.1 k
    show a.denote xs * b.denote xs = Real.exp (s.denote xs + u.denote xs)
    rw [iha h1, ihb h2, Real.exp_add]
  | div a b iha ihb =>
    intro e k
    obtain ⟨s, h1, k⟩ := Option.bind_eq_some_iff.1 k
    obtain ⟨u, h2, rfl⟩ := Option.map_eq_some_iff.1 k
    show a.denote xs / b.denote xs = Real.exp (s.denote xs - u.denote xs)
    rw [iha h1, ihb h2, Real.exp_sub]
  | pow a n ih =>
    intro e k
    obtain ⟨s, hs', rfl⟩ := Option.map_eq_some_iff.1 k
    show a.denote xs ^ n = Real.exp (n * s.denote xs)
    rw [ih hs', Real.exp_nat_mul]
  | fn f a _ =>
    intro e k
    by_cases hf : f = .exp
    · subst hf; cases k; rfl
    · exact other (by rw [← k]; cases f <;> first | rfl | exact absurd rfl hf)
  | _ => exact fun k => other k

theorem argument_value : ∀ {r e : Term}, argument hs r = some e → 0 < e.denote xs ∧ r.denote xs = Real.log (e.denote xs) := by
  have other : ∀ {t e : Term}, some (.fn .exp t) = some e → 0 < e.denote xs ∧ t.denote xs = Real.log (e.denote xs) := fun {t e} k => by
    cases k; exact ⟨Real.exp_pos _, (Real.log_exp _).symm⟩
  intro r
  induction r with
  | zero => intro e k; cases k; exact ⟨zero_lt_one, Real.log_one.symm⟩
  | neg a ih =>
    intro e k
    obtain ⟨s, hs', rfl⟩ := Option.map_eq_some_iff.1 k
    exact ⟨inv_pos.2 (ih hs').1, by show -a.denote xs = Real.log (s.denote xs)⁻¹; rw [(ih hs').2, Real.log_inv]⟩
  | add a b iha ihb =>
    intro e k
    obtain ⟨s, h1, k⟩ := Option.bind_eq_some_iff.1 k
    obtain ⟨u, h2, rfl⟩ := Option.map_eq_some_iff.1 k
    exact ⟨mul_pos (iha h1).1 (ihb h2).1, by show a.denote xs + b.denote xs = Real.log (s.denote xs * u.denote xs); rw [(iha h1).2, (ihb h2).2, Real.log_mul (iha h1).1.ne' (ihb h2).1.ne']⟩
  | sub a b iha ihb =>
    intro e k
    obtain ⟨s, h1, k⟩ := Option.bind_eq_some_iff.1 k
    obtain ⟨u, h2, rfl⟩ := Option.map_eq_some_iff.1 k
    exact ⟨div_pos (iha h1).1 (ihb h2).1, by show a.denote xs - b.denote xs = Real.log (s.denote xs / u.denote xs); rw [(iha h1).2, (ihb h2).2, Real.log_div (iha h1).1.ne' (ihb h2).1.ne']⟩
  | mul a b _ ihb =>
    intro e k
    cases a with
    | nat n =>
      obtain ⟨s, h1, rfl⟩ := Option.map_eq_some_iff.1 k
      exact ⟨pow_pos (ihb h1).1 n, by show (n : ℝ) * b.denote xs = Real.log (s.denote xs ^ n); rw [(ihb h1).2, Real.log_pow]⟩
    | _ => exact other k
  | div a b iha _ =>
    intro e k
    cases b with
    | nat n =>
      unfold argument at k
      cases c : Nat.beq n 2 with
      | false => rw [c] at k; exact other k
      | true =>
        rw [c] at k
        obtain ⟨s, h1, rfl⟩ := Option.map_eq_some_iff.1 k
        exact ⟨Real.sqrt_pos.2 (iha h1).1, by show a.denote xs / (n : ℝ) = Real.log (Real.sqrt (s.denote xs)); rw [(iha h1).2, Real.log_sqrt (iha h1).1.le, Nat.eq_of_beq_eq_true c, Nat.cast_two]⟩
    | _ => exact other k
  | fn f a _ =>
    intro e k
    by_cases hf : f = .log
    · subst hf
      unfold argument at k
      split_ifs at k with p
      cases k; exact ⟨Term.evident_spec (g := .above) h p, rfl⟩
    · exact other (by rw [← k]; cases f <;> first | rfl | exact absurd rfl hf)
  | _ => exact fun k => other k

theorem squared_value : ∀ {r e : Term}, squared hs r = some e → r.denote xs ^ 2 = e.denote xs := by
  have other : ∀ {t e : Term}, some (.pow t 2) = some e → t.denote xs ^ 2 = e.denote xs := fun {t e} k => by cases k; rfl
  intro r
  induction r with
  | inv a ih =>
    intro e k
    obtain ⟨s, hs', rfl⟩ := Option.map_eq_some_iff.1 k
    show (a.denote xs)⁻¹ ^ 2 = (s.denote xs)⁻¹
    rw [inv_pow, ih hs']
  | mul a b iha ihb =>
    intro e k
    obtain ⟨s, h1, k⟩ := Option.bind_eq_some_iff.1 k
    obtain ⟨u, h2, rfl⟩ := Option.map_eq_some_iff.1 k
    show (a.denote xs * b.denote xs) ^ 2 = s.denote xs * u.denote xs
    rw [mul_pow, iha h1, ihb h2]
  | div a b iha ihb =>
    intro e k
    obtain ⟨s, h1, k⟩ := Option.bind_eq_some_iff.1 k
    obtain ⟨u, h2, rfl⟩ := Option.map_eq_some_iff.1 k
    show (a.denote xs / b.denote xs) ^ 2 = s.denote xs / u.denote xs
    rw [div_pow, iha h1, ihb h2]
  | pow a n ih =>
    intro e k
    obtain ⟨s, hs', rfl⟩ := Option.map_eq_some_iff.1 k
    show (a.denote xs ^ n) ^ 2 = s.denote xs ^ n
    rw [← ih hs', ← pow_mul, ← pow_mul, Nat.mul_comm]
  | fn f a _ =>
    intro e k
    by_cases hf : f = .sqrt
    · subst hf
      unfold squared at k
      split_ifs at k with p
      cases k; exact Real.sq_sqrt (Term.evident_spec (g := .least) h p)
    · exact other (by rw [← k]; cases f <;> first | rfl | exact absurd rfl hf)
  | _ => exact fun k => other k
end

/-- Functions that change their sign with the argument. -/
def Fun.odd : Fun → Bool
  | .sin | .sinh | .tanh | .atan | .erf | .erfi => true
  | _ => false

theorem Fun.odd_value {f : Fun} (h : f.odd = true) (x : ℝ) : f.at (-x) = -f.at x := by
  have error : ∀ (k : ℝ → ℝ), (∀ t, k (-t) = k t) → ∫ t in (0 : ℝ)..(-x), k t = -∫ t in (0 : ℝ)..x, k t := fun k e => by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := x) k
    simp only [e, neg_zero] at this
    rw [this, intervalIntegral.integral_symm]
  cases f with
  | sin => exact Real.sin_neg x
  | sinh => exact Real.sinh_neg x
  | tanh => exact Real.tanh_neg x
  | atan => exact Real.arctan_neg x
  | erf => exact (congrArg (2 / Real.sqrt Real.pi * ·) (error (fun t => Real.exp (-t ^ 2)) fun t => by simp only [neg_sq])).trans (mul_neg _ _)
  | erfi => exact (congrArg (2 / Real.sqrt Real.pi * ·) (error (fun t => Real.exp (t ^ 2)) fun t => by simp only [neg_sq])).trans (mul_neg _ _)
  | _ => cases h

/-! The comparison. -/

/-- For a function without a name. This is never used where the names are checked. -/
def nameless : Both := ⟨.whole 0, .whole 0⟩

/-- The variables of a comparison. -/
def primary (bs : List Term) (g : Term) : Both := match seek g bs 0 with
  | some i => ⟨.atom i, .atom (Nat.add 64 i)⟩
  | none => nameless
def isPrimary (bs : List Term) (g : Term) : Bool := match seek g bs 0 with
  | some i => Nat.blt i 64
  | none => false

/-- Every function in terms of the variables. -/
def derived (bs : List Term) (rs : List Rule) (g : Term) : Both := match seek g bs 0 with
  | some i => ⟨.atom i, .atom (Nat.add 64 i)⟩
  | none => match replaced g rs with
    | some r => r.named (primary bs) bs.length
    | none => nameless
def isDerived (bs : List Term) (rs : List Rule) (g : Term) : Bool := match seek g bs 0 with
  | some i => Nat.blt i 64
  | none => (replaced g rs).isSome

/-- The square of the root of a number minus the number, or the same for a root of another degree. -/
def rootPower : Term → Term
  | .fn .exp (.div (.fn .log x) (.nat n)) => .sub (.pow (.fn .exp (.div (.fn .log x) (.nat n))) n) x
  | x => .sub (.pow (.fn .sqrt x) 2) x
/-- That this is zero. -/
def isRoot (hs : List Fact) : Term → Bool
  | .fn .exp (.div (.fn .log x) (.nat n)) => Nat.blt 0 n && x.evident hs .above
  | x => x.evident hs .least

/-- A difference to which products are added that are zero, as a root is raised to its degree in them. -/
def balanced (t : Term) : List (Term × Term) → Term
  | [] => t
  | r :: rs => balanced (.add t (.mul r.2 (rootPower r.1))) rs

/-- Comparison with these functions, of which the first `l` are a group. -/
def Term.equals (hs : List Fact) (bs : List Term) (rs : List Rule) (q : List (Term × Term)) (s t : Term) (l : ℕ := 0) : Bool :=
  (q.all fun r => isRoot hs r.1) && (balanced (.sub s t) q).regular hs (isDerived bs rs) bs.length && ((balanced (.sub s t) q).named (derived bs rs) bs.length).here.nil l

/-- The tangent of a part of pi. -/
def tangent : ℕ → Term
  | 3 => .fn .sqrt (.nat 3)
  | 4 => .one
  | 6 => .div .one (.fn .sqrt (.nat 3))
  | _ => .fn .log .zero

theorem tangent_value (xs : List ℝ) {n : ℕ} (h : (Nat.beq n 3 || Nat.beq n 4 || Nat.beq n 6) = true) : Real.arctan ((tangent n).denote xs) = Real.pi / (n : ℝ) := by
  have small : ∀ k : ℝ, 2 < k → Real.arctan (Real.tan (Real.pi / k)) = Real.pi / k := fun k hk =>
    Real.arctan_tan ((neg_lt_zero.2 (half_pos Real.pi_pos)).trans (div_pos Real.pi_pos (by linarith))) (div_lt_div_of_pos_left Real.pi_pos two_pos hk)
  have cases : n = 3 ∨ n = 4 ∨ n = 6 := by simpa [Nat.beq_eq, or_assoc] using h
  rcases cases with rfl | rfl | rfl
  · show Real.arctan (Real.sqrt ((3 : ℕ) : ℝ)) = _
    rw [Nat.cast_ofNat, ← Real.tan_pi_div_three]; exact small 3 (by norm_num)
  · show Real.arctan 1 = _
    rw [Real.arctan_one, Nat.cast_ofNat]
  · show Real.arctan (1 / Real.sqrt ((3 : ℕ) : ℝ)) = _
    rw [Nat.cast_ofNat, ← Real.tan_pi_div_six, Nat.cast_ofNat]; exact small 6 (by norm_num)

/-- Whether a function is given by an expression. -/
def rule (hs : List Fact) (bs : List Term) (rs : List Rule) (q : List (Term × Term)) : Term → Term → Bool
  | .fn .exp a, r => match exponent hs r with
    | some e => a.equals hs bs rs q e
    | none => false
  | .fn .log a, r => match argument hs r with
    | some e => a.equals hs bs rs q e
    | none => false
  | .fn .sqrt a, r => r.evident hs .least && match squared hs r with
    | some e => a.equals hs bs rs q e
    | none => false
  | .fn .abs a, r => r.evident hs .least && (a.equals hs bs rs q r || a.equals hs bs rs q (.neg r))
  | .fn .erfc a, .sub .one (.fn .erf b) => a.equals hs bs rs q b
  | .fn .erfc a, .add .one (.fn .erf b) => a.equals hs bs rs q (.neg b)
  | .fn .atan a, .div (.fn .pi _) (.nat n) => (Nat.beq n 3 || Nat.beq n 4 || Nat.beq n 6) && a.equals hs bs rs q (tangent n)
  | .fn .atan a, .neg (.div (.fn .pi _) (.nat n)) => (Nat.beq n 3 || Nat.beq n 4 || Nat.beq n 6) && a.equals hs bs rs q (.neg (tangent n))
  | .fn f a, .fn g b => decide (f = g) && a.equals hs bs rs q b
  | .fn f a, .neg (.fn g b) => decide (f = g) && f.odd && a.equals hs bs rs q (.neg b)
  | .fn f a, .zero => f.odd && a.equals hs bs rs q .zero
  | _, _ => false

/-- All rules are right, where each can use the ones behind it. -/
def valid (hs : List Fact) (bs : List Term) : List Rule → Bool
  | [] => true
  | r :: rs => valid hs bs rs && r.r.regular hs (isPrimary bs) bs.length && rule hs bs rs r.roots r.g r.r

/-- Whether two expressions agree where the facts hold. -/
def Term.agrees (hs : List Fact) (N : Option Names) (s t : Term) : Bool := match N with
  | none => (Term.sub s t).regular hs (fun _ => false) 0 && ((Term.sub s t).named (fun _ => nameless) 0).here.nil 0
  | some N => valid hs N.base N.rules && s.equals hs N.base N.rules N.roots t N.linear

theorem seek_value {g : Term} : ∀ {bs : List Term} {i j : ℕ}, seek g bs i = some j → ∃ k, j = i + k ∧ bs[k]? = some g
  | [], _, _, h => by cases h
  | b :: bs, i, j, h => by
    unfold seek at h
    rw [Bool.cond_eq_ite] at h
    split_ifs at h with s
    · cases h; exact ⟨0, rfl, congrArg some (Term.is_spec s)⟩
    · obtain ⟨k, e, m⟩ := seek_value h
      exact ⟨k + 1, by rw [e]; omega, m⟩
theorem replaced_value {g r : Term} : ∀ {rs : List Rule}, replaced g rs = some r → ∃ x ∈ rs, x.g = g ∧ x.r = r
  | [], h => by cases h
  | x :: rs, h => by
    unfold replaced at h
    rw [Bool.cond_eq_ite] at h
    split_ifs at h with s
    · cases h; exact ⟨x, List.mem_cons_self .., Term.is_spec s, rfl⟩
    · obtain ⟨y, m, e⟩ := replaced_value h
      exact ⟨y, List.mem_cons_of_mem _ m, e⟩

theorem atom_append (us xs : List ℝ) (i : ℕ) : atomAt (us ++ xs) (i + us.length) = atomAt xs i := by
  induction us with
  | nil => rfl
  | cons u us ih => exact ih
theorem atom_mapped {f : Term → ℝ} {xs : List ℝ} {g : Term} : ∀ {bs : List Term} {k : ℕ}, bs[k]? = some g → atomAt (bs.map f ++ xs) k = f g
  | [], k, h => by simp at h
  | b :: bs, 0, h => by cases h; rfl
  | b :: bs, k + 1, h => atom_mapped (bs := bs) (k := k) (by simpa using h)

/-- The values of the functions and the variables, with their reciprocals. -/
def values (bs : List Term) (xs : List ℝ) (i : ℕ) : ℝ := if i < 64 then atomAt (bs.map (Term.denote xs) ++ xs) i else (atomAt (bs.map (Term.denote xs) ++ xs) (i - 64))⁻¹

theorem values_inverse (bs : List Term) (xs : List ℝ) : ∀ i < 64, values bs xs (64 + i) = (values bs xs i)⁻¹ := fun i hi => by
  unfold values; rw [if_neg (by omega), if_pos hi, Nat.add_sub_cancel_left]

theorem values_atom (bs : List Term) (xs : List ℝ) (i : ℕ) (hi : i + bs.length < 64) : values bs xs (i + bs.length) = atomAt xs i := by
  unfold values; rw [if_pos hi, ← List.length_map (as := bs) (Term.denote xs)]; exact atom_append _ xs i

theorem values_function {bs : List Term} {g : Term} {i : ℕ} (hi : i < 64) (m : bs[i]? = some g) (xs : List ℝ) : Both.Stands (values bs xs) ⟨.atom i, .atom (64 + i)⟩ (g.denote xs) := by
  have e : values bs xs i = g.denote xs := by unfold values; rw [if_pos hi]; exact atom_mapped m
  refine ⟨⟨⟨show i < 128 by omega, fun n => absurd (show 64 ≤ i from n) (by omega)⟩, e⟩, fun n => ⟨⟨show 64 + i < 128 by omega, fun _ => ?_⟩, ?_⟩⟩
  · rw [Nat.add_sub_cancel_left, e]; exact n
  · show values bs xs (64 + i) = _
    rw [values_inverse bs xs i hi, e]

theorem primary_value {xs : List ℝ} {bs : List Term} {g : Term} (e : isPrimary bs g = true) : (primary bs g).Stands (values bs xs) (g.denote xs) := by
  unfold isPrimary at e
  unfold primary
  split at e
  · rename_i i hi
    obtain ⟨k, rfl, m⟩ := seek_value hi
    rw [Nat.zero_add] at e ⊢
    exact values_function (Nat.le_of_ble_eq_true e) m xs
  · cases e

/-- What the rules say. -/
def Right (hs : List Fact) (bs : List Term) (rs : List Rule) (xs : List ℝ) : Prop := ∀ r ∈ rs, r.r.regular hs (isPrimary bs) bs.length = true ∧ r.g.denote xs = r.r.denote xs

section
variable {hs : List Fact} {xs : List ℝ} (h : ∀ f ∈ hs, Fact.holds xs f)
include h

theorem derived_value {bs : List Term} {rs : List Rule} (k : Right hs bs rs xs) {g : Term} (e : isDerived bs rs g = true) : (derived bs rs g).Stands (values bs xs) (g.denote xs) := by
  unfold isDerived at e
  unfold derived
  split at e
  · rename_i i hi
    obtain ⟨k, rfl, m⟩ := seek_value hi
    rw [Nat.zero_add] at e ⊢
    exact values_function (Nat.le_of_ble_eq_true e) m xs
  · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 e
    simp only [hr]
    obtain ⟨x, hx, rfl, rfl⟩ := replaced_value hr
    obtain ⟨a, b⟩ := k x hx
    rw [b]; exact Term.named_value h (values_inverse bs xs) (values_atom bs xs) (fun g => primary_value (xs := xs)) x.r a

/-- An expression that is zero in terms of the variables. -/
theorem zero_named {bs : List Term} {rs : List Rule} (k : Right hs bs rs xs) {t : Term} (r : t.regular hs (isDerived bs rs) bs.length = true) {l : ℕ}
    (z : (t.named (derived bs rs) bs.length).here.nil l = true) : t.denote xs = 0 := by
  obtain ⟨p, e⟩ := (Term.named_value h (values_inverse bs xs) (values_atom bs xs) (fun g => derived_value h k) t r).here
  rw [← e]; exact Shape.nil_value (values_inverse bs xs) p z

theorem rootPower_value {x : Term} (e : isRoot hs x = true) : (rootPower x).denote xs = 0 := by
  unfold isRoot at e
  unfold rootPower
  split at e
  · rename_i x n
    obtain ⟨n0, e⟩ := Bool.and_eq_true_iff.1 e
    have n0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 (Nat.le_of_ble_eq_true n0))
    show Real.exp (Real.log (x.denote xs) / (n : ℝ)) ^ n - x.denote xs = 0
    rw [← Real.exp_nat_mul, mul_div_cancel₀ _ n0, Real.exp_log (Term.evident_spec (g := .above) h e), sub_self]
  · show Real.sqrt (x.denote xs) ^ 2 - x.denote xs = 0
    rw [Real.sq_sqrt (Term.evident_spec (g := .least) h e), sub_self]

theorem balanced_value : ∀ {rs : List (Term × Term)} (t : Term), (rs.all fun r => isRoot hs r.1) = true → (balanced t rs).denote xs = t.denote xs
  | [], _, _ => rfl
  | r :: rs, t, e => by
    rw [List.all_cons, Bool.and_eq_true] at e
    rw [balanced, balanced_value _ e.2]
    show t.denote xs + r.2.denote xs * (rootPower r.1).denote xs = _
    rw [rootPower_value h e.1, mul_zero, add_zero]

theorem Term.equals_value {bs : List Term} {rs : List Rule} (k : Right hs bs rs xs) {q : List (Term × Term)} {s t : Term} {l : ℕ} (e : s.equals hs bs rs q t l = true) : s.denote xs = t.denote xs := by
  obtain ⟨e, z⟩ := Bool.and_eq_true_iff.1 e
  obtain ⟨e, r⟩ := Bool.and_eq_true_iff.1 e
  refine sub_eq_zero.1 (show (Term.sub s t).denote xs = 0 from ?_)
  rw [← balanced_value h (.sub s t) e]; exact zero_named h k r z

theorem rule_value {bs : List Term} {rs : List Rule} (k : Right hs bs rs xs) {q : List (Term × Term)} {g r : Term} (e : rule hs bs rs q g r = true) : g.denote xs = r.denote xs := by
  have same : ∀ {s t : Term}, s.equals hs bs rs q t = true → s.denote xs = t.denote xs := fun e => Term.equals_value h k e
  have odd : ∀ {f : Fun}, f.odd = true → f.at 0 = 0 := fun {f} o => by
    have := Fun.odd_value o 0
    rw [neg_zero] at this; linarith
  unfold rule at e
  split at e
  · split at e
    · rename_i s hs'; exact (congrArg Real.exp (same e)).trans (exponent_value h hs').symm
    · cases e
  · split at e
    · rename_i s hs'; exact (congrArg Real.log (same e)).trans (argument_value h hs').2.symm
    · cases e
  · rename_i a
    obtain ⟨p, e⟩ := Bool.and_eq_true_iff.1 e
    split at e
    · rename_i s hs'
      show Real.sqrt (a.denote xs) = r.denote xs
      rw [same e, ← squared_value h hs']; exact Real.sqrt_sq (Term.evident_spec (g := .least) h p)
    · cases e
  · rename_i a
    obtain ⟨p, e⟩ := Bool.and_eq_true_iff.1 e
    have p : 0 ≤ r.denote xs := Term.evident_spec (g := .least) h p
    show |a.denote xs| = r.denote xs
    rcases Bool.or_eq_true_iff.1 e with e | e
    · rw [same e, abs_of_nonneg p]
    · rw [same e]; show |-r.denote xs| = _; rw [abs_neg, abs_of_nonneg p]
  · rename_i a b
    show Functions.erfcR.value (a.denote xs) = 1 - Functions.erfR.value (b.denote xs)
    rw [same e]; rfl
  · rename_i a b
    show 1 - Functions.erfR.value (a.denote xs) = 1 + Functions.erfR.value (b.denote xs)
    rw [same e, show Functions.erfR.value ((Term.neg b).denote xs) = -Functions.erfR.value (b.denote xs) from Fun.odd_value (f := .erf) rfl _, sub_neg_eq_add]
  · rename_i a _ n
    obtain ⟨p, e⟩ := Bool.and_eq_true_iff.1 e
    show Real.arctan (a.denote xs) = Real.pi / (n : ℝ)
    rw [same e]; exact tangent_value xs p
  · rename_i a _ n
    obtain ⟨p, e⟩ := Bool.and_eq_true_iff.1 e
    show Real.arctan (a.denote xs) = -(Real.pi / (n : ℝ))
    rw [same e, show (Term.neg (tangent n)).denote xs = -(tangent n).denote xs from rfl, Real.arctan_neg, tangent_value xs p]
  · rename_i f a g b _ _ _ _
    obtain ⟨p, e⟩ := Bool.and_eq_true_iff.1 e
    show f.at (a.denote xs) = g.at (b.denote xs)
    rw [of_decide_eq_true p, same e]
  · rename_i f a g b _ _ _ _
    obtain ⟨p, e⟩ := Bool.and_eq_true_iff.1 e
    obtain ⟨p, o⟩ := Bool.and_eq_true_iff.1 p
    show f.at (a.denote xs) = -g.at (b.denote xs)
    rw [← of_decide_eq_true p, same e]; exact Fun.odd_value o _
  · rename_i f a _ _ _ _
    obtain ⟨o, e⟩ := Bool.and_eq_true_iff.1 e
    show f.at (a.denote xs) = 0
    rw [same e]; exact odd o
  · cases e

theorem valid_right {bs : List Term} : ∀ {rs : List Rule}, valid hs bs rs = true → Right hs bs rs xs
  | [], _ => fun _ hr => absurd hr List.not_mem_nil
  | r :: rs, e => by
    obtain ⟨e, u⟩ := Bool.and_eq_true_iff.1 e
    obtain ⟨e, p⟩ := Bool.and_eq_true_iff.1 e
    have k := valid_right e
    intro s hs'
    rcases List.mem_cons.1 hs' with rfl | hs'
    · exact ⟨p, rule_value h k u⟩
    · exact k s hs'

theorem Term.agrees_value {N : Option Names} {s t : Term} (e : s.agrees hs N t = true) : s.denote xs = t.denote xs := by
  cases N with
  | none =>
    obtain ⟨r, z⟩ := Bool.and_eq_true_iff.1 e
    refine sub_eq_zero.1 (show (Term.sub s t).denote xs = 0 from ?_)
    obtain ⟨p, e⟩ := (Term.named_value h (values_inverse [] xs) (values_atom [] xs) (fun _ e => absurd e Bool.false_ne_true) (.sub s t) r).here
    rw [← e]; exact Shape.nil_value (values_inverse [] xs) p z
  | some N =>
    obtain ⟨v, e⟩ := Bool.and_eq_true_iff.1 e
    exact Term.equals_value h (valid_right h v) e
end
#qsym_check_axioms Term.agrees_value

end QSym.RealTerm
