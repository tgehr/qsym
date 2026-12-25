import QSym.PointTerm

/-!
Expressions with functions. A comparison names the functions that occur. Some
of them are variables for it, and every other one is given by these, with a
rule: the exponential of a sum is a product, the logarithm of a product is a
sum, the root of a product is a product, and an odd function changes its sign
with the argument. The arguments are compared in the same way.
-/
noncomputable section
namespace QSym.RealTerm

/-- A function in terms of others. The numbers in the list have roots that are
squared in the comparison of the arguments: to the difference that is zero,
the square minus the number is added with the factor behind it. -/
structure Rule where
  g : Term
  r : Term
  roots : List (Term × Term)

/-- The functions in a comparison. -/
structure Names where
  /-- The ones that are variables. -/
  base : List Term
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

/-- An expression in variables that stand before the others. -/
def Term.named (look : Term → Term) (k : ℕ) (t : Term) : Term := Term.rec (motive := fun _ => Term)
  (zero := .zero) (one := .one) (nat := .nat) (int := .int) (rat := .rat) (atom := fun i => .atom (Nat.add i k))
  (neg := fun _ x => .neg x) (inv := fun _ x => .inv x) (add := fun _ _ x y => .add x y) (sub := fun _ _ x y => .sub x y) (mul := fun _ _ x y => .mul x y) (div := fun _ _ x y => .div x y)
  (pow := fun _ n x => .pow x n) (fn := fun f a _ => look (.fn f a)) t

/-- No denominator is zero, and all functions are known. -/
def Term.regular (hs : List Fact) (known : Term → Bool) (k : ℕ) (t : Term) : Bool := Term.rec (motive := fun _ => Bool)
  (zero := true) (one := true) (nat := fun _ => true) (int := fun _ => true) (rat := fun _ => true) (atom := fun i => Nat.blt (Nat.add i k) 32)
  (neg := fun _ x => x) (inv := fun a x => x && a.evident hs .apart) (add := fun _ _ x y => x && y) (sub := fun _ _ x y => x && y) (mul := fun _ _ x y => x && y)
  (div := fun _ b x y => x && y && b.evident hs .apart) (pow := fun _ _ x => x) (fn := fun f a _ => known (.fn f a)) t

theorem Term.named_value {hs : List Fact} {known : Term → Bool} {look : Term → Term} {k : ℕ} {xs ys : List ℝ} (h : ∀ f ∈ hs, Fact.holds xs f) (shift : ∀ i, atomAt ys (i + k) = atomAt xs i)
    (l : ∀ g, known g = true → (look g).Proper ys ∧ (look g).denote ys = g.denote xs) (t : Term) : t.regular hs known k = true → (t.named look k).Proper ys ∧ (t.named look k).denote ys = t.denote xs := by
  induction t with
  | zero | one | nat | int | rat => exact fun _ => ⟨trivial, rfl⟩
  | atom i => exact fun e => ⟨Nat.le_of_ble_eq_true e, shift i⟩
  | neg a ih => exact fun e => ⟨(ih e).1, congrArg (- ·) (ih e).2⟩
  | pow a n ih => exact fun e => ⟨(ih e).1, congrArg (· ^ n) (ih e).2⟩
  | inv a ih =>
    intro e
    obtain ⟨e, d⟩ := Bool.and_eq_true_iff.1 e
    exact ⟨⟨(ih e).1, fun z => Term.evident_spec h d ((ih e).2.symm.trans z)⟩, congrArg (·⁻¹) (ih e).2⟩
  | add a b iha ihb => exact fun e => ⟨⟨(iha (Bool.and_eq_true_iff.1 e).1).1, (ihb (Bool.and_eq_true_iff.1 e).2).1⟩, congrArg₂ (· + ·) (iha (Bool.and_eq_true_iff.1 e).1).2 (ihb (Bool.and_eq_true_iff.1 e).2).2⟩
  | sub a b iha ihb => exact fun e => ⟨⟨(iha (Bool.and_eq_true_iff.1 e).1).1, (ihb (Bool.and_eq_true_iff.1 e).2).1⟩, congrArg₂ (· - ·) (iha (Bool.and_eq_true_iff.1 e).1).2 (ihb (Bool.and_eq_true_iff.1 e).2).2⟩
  | mul a b iha ihb => exact fun e => ⟨⟨(iha (Bool.and_eq_true_iff.1 e).1).1, (ihb (Bool.and_eq_true_iff.1 e).2).1⟩, congrArg₂ (· * ·) (iha (Bool.and_eq_true_iff.1 e).1).2 (ihb (Bool.and_eq_true_iff.1 e).2).2⟩
  | div a b iha ihb =>
    intro e
    obtain ⟨e, d⟩ := Bool.and_eq_true_iff.1 e
    obtain ⟨ea, eb⟩ := Bool.and_eq_true_iff.1 e
    exact ⟨⟨(iha ea).1, (ihb eb).1, fun z => Term.evident_spec h d ((ihb eb).2.symm.trans z)⟩, congrArg₂ (· / ·) (iha ea).2 (ihb eb).2⟩
  | fn f a _ => exact fun e => l _ e

/-- Without names, an expression has no functions. -/
theorem Term.regular_proper {hs : List Fact} {xs : List ℝ} (h : ∀ f ∈ hs, Fact.holds xs f) (t : Term) : t.regular hs (fun _ => false) 0 = true → t.Proper xs := by
  induction t with
  | zero | one | nat | int | rat => exact fun _ => trivial
  | atom i => exact fun e => Nat.le_of_ble_eq_true e
  | neg a ih | pow a n ih => exact ih
  | inv a ih => exact fun e => ⟨ih (Bool.and_eq_true_iff.1 e).1, Term.evident_spec h (Bool.and_eq_true_iff.1 e).2⟩
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb => exact fun e => ⟨iha (Bool.and_eq_true_iff.1 e).1, ihb (Bool.and_eq_true_iff.1 e).2⟩
  | div a b iha ihb =>
    intro e
    obtain ⟨e, d⟩ := Bool.and_eq_true_iff.1 e
    exact ⟨iha (Bool.and_eq_true_iff.1 e).1, ihb (Bool.and_eq_true_iff.1 e).2, Term.evident_spec h d⟩
  | fn => exact fun e => absurd e Bool.false_ne_true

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

/-- The variables of a comparison. A function that is not known is left, so that the comparison fails. -/
def primary (bs : List Term) (g : Term) : Term := match seek g bs 0 with
  | some i => .atom i
  | none => g
def isPrimary (bs : List Term) (g : Term) : Bool := match seek g bs 0 with
  | some i => Nat.blt i 32
  | none => false

/-- Every function in terms of the variables. -/
def derived (bs : List Term) (rs : List Rule) (g : Term) : Term := match seek g bs 0 with
  | some i => .atom i
  | none => match replaced g rs with
    | some r => r.named (primary bs) bs.length
    | none => g
def isDerived (bs : List Term) (rs : List Rule) (g : Term) : Bool := match seek g bs 0 with
  | some i => Nat.blt i 32
  | none => (replaced g rs).isSome

/-- A difference to which products are added that are zero, as a root is squared in them. -/
def balanced (t : Term) : List (Term × Term) → Term
  | [] => t
  | r :: rs => balanced (.add t (.mul r.2 (.sub (.pow (.fn .sqrt r.1) 2) r.1))) rs

/-- Comparison with these functions. -/
def Term.equals (hs : List Fact) (bs : List Term) (rs : List Rule) (q : List (Term × Term)) (s t : Term) : Bool :=
  (q.all fun r => r.1.evident hs .least) && (balanced (.sub s t) q).regular hs (isDerived bs rs) bs.length && ((balanced (.sub s t) q).named (derived bs rs) bs.length).nil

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
  | none => (Term.sub s t).regular hs (fun _ => false) 0 && (Term.sub s t).nil
  | some N => valid hs N.base N.rules && s.equals hs N.base N.rules N.roots t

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

theorem shifted_atom (bs : List Term) (xs : List ℝ) (i : ℕ) : atomAt (bs.map (Term.denote xs) ++ xs) (i + bs.length) = atomAt xs i := by
  rw [← List.length_map (as := bs) (Term.denote xs)]; exact atom_append _ xs i

theorem primary_value {xs : List ℝ} {bs : List Term} {g : Term} (e : isPrimary bs g = true) :
    (primary bs g).Proper (bs.map (Term.denote xs) ++ xs) ∧ (primary bs g).denote (bs.map (Term.denote xs) ++ xs) = g.denote xs := by
  unfold isPrimary at e
  unfold primary
  split at e
  · rename_i i hi
    obtain ⟨k, rfl, m⟩ := seek_value hi
    rw [Nat.zero_add] at e ⊢
    exact ⟨Nat.le_of_ble_eq_true e, atom_mapped m⟩
  · cases e

/-- What the rules say. -/
def Right (hs : List Fact) (bs : List Term) (rs : List Rule) (xs : List ℝ) : Prop := ∀ r ∈ rs, r.r.regular hs (isPrimary bs) bs.length = true ∧ r.g.denote xs = r.r.denote xs

section
variable {hs : List Fact} {xs : List ℝ} (h : ∀ f ∈ hs, Fact.holds xs f)
include h

theorem derived_value {bs : List Term} {rs : List Rule} (k : Right hs bs rs xs) {g : Term} (e : isDerived bs rs g = true) :
    (derived bs rs g).Proper (bs.map (Term.denote xs) ++ xs) ∧ (derived bs rs g).denote (bs.map (Term.denote xs) ++ xs) = g.denote xs := by
  unfold isDerived at e
  unfold derived
  split at e
  · rename_i i hi
    obtain ⟨k, rfl, m⟩ := seek_value hi
    rw [Nat.zero_add] at e ⊢
    exact ⟨Nat.le_of_ble_eq_true e, atom_mapped m⟩
  · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 e
    simp only [hr]
    obtain ⟨x, hx, rfl, rfl⟩ := replaced_value hr
    obtain ⟨a, b⟩ := k x hx
    obtain ⟨c, d⟩ := Term.named_value h (shifted_atom bs xs) (fun g => primary_value (xs := xs)) x.r a
    exact ⟨c, d.trans b.symm⟩

/-- An expression that is zero in terms of the variables. -/
theorem zero_named {bs : List Term} {rs : List Rule} (k : Right hs bs rs xs) {t : Term} (r : t.regular hs (isDerived bs rs) bs.length = true)
    (z : (t.named (derived bs rs) bs.length).nil = true) : t.denote xs = 0 := by
  obtain ⟨p, e⟩ := Term.named_value h (shifted_atom bs xs) (fun g => derived_value h k) t r
  rw [← e]; exact Term.nil_value p z

theorem balanced_value : ∀ {rs : List (Term × Term)} (t : Term), (rs.all fun r => r.1.evident hs .least) = true → (balanced t rs).denote xs = t.denote xs
  | [], _, _ => rfl
  | r :: rs, t, e => by
    rw [List.all_cons, Bool.and_eq_true] at e
    rw [balanced, balanced_value _ e.2]
    show t.denote xs + r.2.denote xs * (Real.sqrt (r.1.denote xs) ^ 2 - r.1.denote xs) = _
    rw [Real.sq_sqrt (Term.evident_spec (g := .least) h e.1), sub_self, mul_zero, add_zero]

theorem Term.equals_value {bs : List Term} {rs : List Rule} (k : Right hs bs rs xs) {q : List (Term × Term)} {s t : Term} (e : s.equals hs bs rs q t = true) : s.denote xs = t.denote xs := by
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
    exact Term.nil_value (Term.regular_proper h _ r) z
  | some N =>
    obtain ⟨v, e⟩ := Bool.and_eq_true_iff.1 e
    exact Term.equals_value h (valid_right h v) e
end
#qsym_check_axioms Term.agrees_value

end QSym.RealTerm
