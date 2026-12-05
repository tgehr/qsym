import QSym.Binding
import QSym.RawPolynomial
import QSym.AxiomCheck

/-! Strict polynomials. A value built of sums, products and powers of atoms,
with the embeddings of natural, integer and rational ones into the reals, under
guards, is strict in each of its atoms: it is defined exactly where its atoms
are defined and the conditions of its guards hold, and there it is a polynomial
in its atoms. Two such values with one set of atoms, one set of conditions and
one polynomial agree.

A certificate writes the two values that it compares as terms of this syntax,
read at a valuation of their atoms and conditions, with the values of the
atoms that are literals; the kernel computes and compares the two readings. -/
namespace QSym.StrictPolynomial
open Classical

inductive Kind where
  | natural | integer | rational | real
  deriving DecidableEq

abbrev Kind.denote : Kind → Type
  | .natural => ℕ
  | .integer => ℤ
  | .rational => ℚ
  | .real => ℝ

def Kind.index : Kind → ℕ
  | .natural => 0
  | .integer => 1
  | .rational => 2
  | .real => 3

/-- The atoms of each kind, and the conditions of the guards. -/
structure Valuation where
  natural : ℕ → Option ℕ
  integer : ℕ → Option ℤ
  rational : ℕ → Option ℚ
  real : ℕ → Option ℝ
  condition : ℕ → Option Bool

def Valuation.read (v : Valuation) : (k : Kind) → ℕ → Option k.denote
  | .natural => v.natural
  | .integer => v.integer
  | .rational => v.rational
  | .real => v.real

inductive Term : Kind → Type where
  | atom {k : Kind} (i : ℕ) : Term k
  | add {k : Kind} (a b : Term k) : Term k
  | mul {k : Kind} (a b : Term k) : Term k
  | pow {k : Kind} (a : Term k) (n : ℕ) : Term k
  | guard {k : Kind} (c : ℕ) (a : Term k) : Term k
  | castNZ (a : Term .natural) : Term .integer
  | castZQ (a : Term .integer) : Term .rational
  | castQR (a : Term .rational) : Term .real

/-- The operations as values read them. -/
noncomputable def addOf : (k : Kind) → Option k.denote → Option k.denote → Option k.denote
  | .natural => Functions.addN.apply
  | .integer => Functions.addZ.apply
  | .rational => Functions.addQ.apply
  | .real => Value.add

noncomputable def mulOf : (k : Kind) → Option k.denote → Option k.denote → Option k.denote
  | .natural => Functions.mulN.apply
  | .integer => Functions.mulZ.apply
  | .rational => Functions.mulQ.apply
  | .real => Value.mul

noncomputable def powOf : (k : Kind) → Option k.denote → ℕ → Option k.denote
  | .natural, x, n => x.map (fun (y : ℕ) => y ^ n)
  | .integer, x, n => x.map (fun (y : ℤ) => y ^ n)
  | .rational, x, n => x.map (fun (y : ℚ) => y ^ n)
  | .real, x, n => x.map (fun (y : ℝ) => y ^ n)

noncomputable def Term.eval (v : Valuation) : {k : Kind} → Term k → Option k.denote
  | k, .atom i => v.read k i
  | k, .add a b => addOf k (a.eval v) (b.eval v)
  | k, .mul a b => mulOf k (a.eval v) (b.eval v)
  | k, .pow a n => powOf k (a.eval v) n
  | _, .guard c a => Binding.guardValue (v.condition c) (a.eval v)
  | _, .castNZ a => Functions.castNZ.apply (a.eval v)
  | _, .castZQ a => Functions.castZQ.apply (a.eval v)
  | _, .castQR a => Functions.castQR.apply (a.eval v)

noncomputable def embed : (k : Kind) → k.denote → ℂ
  | .natural => fun x => (x : ℂ)
  | .integer => fun x => (x : ℂ)
  | .rational => fun x => (x : ℂ)
  | .real => fun x => (x : ℂ)

theorem embed_injective (k : Kind) : Function.Injective (embed k) := by
  cases k
  · exact Nat.cast_injective
  · exact Int.cast_injective
  · exact Rat.cast_injective
  · exact Complex.ofReal_injective

theorem addOf_map (k : Kind) (x y : Option k.denote) :
    (addOf k x y).map (embed k) = Value.add (x.map (embed k)) (y.map (embed k)) := by
  cases k <;> cases x <;> cases y <;>
    simp [addOf, embed, Value.add, Function2.apply, Functions.addN, Functions.addZ, Functions.addQ]

theorem mulOf_map (k : Kind) (x y : Option k.denote) :
    (mulOf k x y).map (embed k) = Value.mul (x.map (embed k)) (y.map (embed k)) := by
  cases k <;> cases x <;> cases y <;>
    simp [mulOf, embed, Value.mul, Function2.apply, Functions.mulN, Functions.mulZ, Functions.mulQ]

/-- An atom by its code: its index and its kind. -/
def code (k : Kind) (i : ℕ) : ℕ := 4*i + k.index

/-- The value of an atom by its code, as a complex number. -/
noncomputable def readCode (v : Valuation) (n : ℕ) : Option ℂ :=
  match n % 4 with
  | 0 => (v.natural (n/4)).map (embed .natural)
  | 1 => (v.integer (n/4)).map (embed .integer)
  | 2 => (v.rational (n/4)).map (embed .rational)
  | _ => (v.real (n/4)).map (embed .real)

theorem readCode_code (v : Valuation) (k : Kind) (i : ℕ) :
    readCode v (code k i) = (v.read k i).map (embed k) := by
  cases k
  · have h1 : (4*i + 0) % 4 = 0 := by omega
    have h2 : (4*i + 0) / 4 = i := by omega
    simp only [readCode, code, Kind.index, h1, h2, Valuation.read]
  · have h1 : (4*i + 1) % 4 = 1 := by omega
    have h2 : (4*i + 1) / 4 = i := by omega
    simp only [readCode, code, Kind.index, h1, h2, Valuation.read]
  · have h1 : (4*i + 2) % 4 = 2 := by omega
    have h2 : (4*i + 2) / 4 = i := by omega
    simp only [readCode, code, Kind.index, h1, h2, Valuation.read]
  · have h1 : (4*i + 3) % 4 = 3 := by omega
    have h2 : (4*i + 3) / 4 = i := by omega
    simp only [readCode, code, Kind.index, h1, h2, Valuation.read]

noncomputable def σ (v : Valuation) (n : ℕ) : ℂ := (readCode v n).getD 0

/-- The values of the atoms that are literals, as fractions that the kernel
reads without normalizing them. -/
def KnownFacts (v : Valuation) : List (ℕ × AlgebraCertificate.Raw.Fraction) → Prop
  | [] => True
  | (n, q) :: rest => readCode v n = some (AlgebraCertificate.Raw.fractionValue q) ∧ KnownFacts v rest

theorem KnownFacts.lookup {v : Valuation} {known : List (ℕ × AlgebraCertificate.Raw.Fraction)} (h : KnownFacts v known)
    {n : ℕ} {q : AlgebraCertificate.Raw.Fraction} (hq : known.lookup n = some q) :
    readCode v n = some (AlgebraCertificate.Raw.fractionValue q) := by
  induction known with
  | nil => simp [List.lookup] at hq
  | cons p rest ih =>
    rcases p with ⟨m, r⟩
    obtain ⟨hm, hr⟩ := h
    by_cases hnm : n = m
    · subst hnm
      simp [List.lookup] at hq
      subst hq; exact hm
    · have hb : (n == m) = false := by simpa using hnm
      simp only [List.lookup, hb] at hq
      exact ih hr hq

structure Normal where
  atoms : List ℕ
  conditions : List ℕ
  poly : AlgebraCertificate.Raw.Polynomial

def one : AlgebraCertificate.Raw.Polynomial := [([], ((1, 0), (0, 0)))]

def literalPoly (q : AlgebraCertificate.Raw.Fraction) : AlgebraCertificate.Raw.Polynomial :=
  if q.1 = 0 then [] else [([], (q, (0, 0)))]

def atomPoly (n : ℕ) : AlgebraCertificate.Raw.Polynomial := [([(n, 1)], ((1, 0), (0, 0)))]

def rawPower (p : AlgebraCertificate.Raw.Polynomial) : ℕ → AlgebraCertificate.Raw.Polynomial
  | 0 => one
  | n+1 => AlgebraCertificate.Raw.mul (rawPower p n) p

def normal (known : List (ℕ × AlgebraCertificate.Raw.Fraction)) : {k : Kind} → Term k → Normal
  | k, .atom i =>
    match known.lookup (code k i) with
    | some q => ⟨[], [], literalPoly q⟩
    | none => ⟨[code k i], [], atomPoly (code k i)⟩
  | _, .add a b =>
    let x := normal known a; let y := normal known b
    ⟨x.atoms ++ y.atoms, x.conditions ++ y.conditions, AlgebraCertificate.Raw.add x.poly y.poly⟩
  | _, .mul a b =>
    let x := normal known a; let y := normal known b
    ⟨x.atoms ++ y.atoms, x.conditions ++ y.conditions, AlgebraCertificate.Raw.mul x.poly y.poly⟩
  | _, .pow a n => let x := normal known a; ⟨x.atoms, x.conditions, rawPower x.poly n⟩
  | _, .guard c a => let x := normal known a; ⟨x.atoms, c :: x.conditions, x.poly⟩
  | _, .castNZ a => normal known a
  | _, .castZQ a => normal known a
  | _, .castQR a => normal known a

/-- Where the atoms of a reading are defined and the conditions of its
guards hold. -/
def Holds (v : Valuation) (x : Normal) : Prop :=
  (∀ n ∈ x.atoms, (readCode v n).isSome) ∧ (∀ c ∈ x.conditions, v.condition c = some true)

theorem one_value (τ : ℕ → ℂ) : AlgebraCertificate.Raw.value τ one = 1 := by
  simp [one, AlgebraCertificate.Raw.value, AlgebraCertificate.Raw.coefficientValue,
    AlgebraCertificate.Raw.fractionValue, AlgebraCertificate.Raw.denominator, AlgebraCertificate.monomialValue]

theorem fractionValue_zero : AlgebraCertificate.Raw.fractionValue (0, 0) = 0 := by
  simp [AlgebraCertificate.Raw.fractionValue]

theorem literal_value (τ : ℕ → ℂ) (q : AlgebraCertificate.Raw.Fraction) :
    AlgebraCertificate.Raw.value τ (literalPoly q) = AlgebraCertificate.Raw.fractionValue q := by
  unfold literalPoly
  split_ifs with h
  · simp [h, AlgebraCertificate.Raw.value, AlgebraCertificate.Raw.fractionValue]
  · simp only [AlgebraCertificate.Raw.value, AlgebraCertificate.Raw.coefficientValue,
      fractionValue_zero, AlgebraCertificate.monomialValue]
    ring

theorem atom_value (τ : ℕ → ℂ) (n : ℕ) : AlgebraCertificate.Raw.value τ (atomPoly n) = τ n := by
  simp [atomPoly, AlgebraCertificate.Raw.value, AlgebraCertificate.Raw.coefficientValue,
    AlgebraCertificate.Raw.fractionValue, AlgebraCertificate.Raw.denominator, AlgebraCertificate.monomialValue]

theorem rawPower_value (τ : ℕ → ℂ) (p : AlgebraCertificate.Raw.Polynomial) (n : ℕ) :
    AlgebraCertificate.Raw.value τ (rawPower p n) = AlgebraCertificate.Raw.value τ p ^ n := by
  induction n with
  | zero => simp [rawPower, one_value]
  | succ n ih => simp [rawPower, AlgebraCertificate.Raw.mul_value, ih, pow_succ]

theorem holds_append (v : Valuation) (x y : Normal) (p : AlgebraCertificate.Raw.Polynomial) :
    Holds v ⟨x.atoms ++ y.atoms, x.conditions ++ y.conditions, p⟩ ↔ Holds v x ∧ Holds v y := by
  simp only [Holds, List.mem_append]
  constructor
  · rintro ⟨ha, hc⟩
    exact ⟨⟨fun n hn => ha n (Or.inl hn), fun c h => hc c (Or.inl h)⟩,
      ⟨fun n hn => ha n (Or.inr hn), fun c h => hc c (Or.inr h)⟩⟩
  · rintro ⟨⟨ha1, hc1⟩, ⟨ha2, hc2⟩⟩
    exact ⟨fun n hn => hn.elim (ha1 n) (ha2 n), fun c h => h.elim (hc1 c) (hc2 c)⟩

theorem holds_cons (v : Valuation) (x : Normal) (c : ℕ) (p : AlgebraCertificate.Raw.Polynomial) :
    Holds v ⟨x.atoms, c :: x.conditions, p⟩ ↔ v.condition c = some true ∧ Holds v x := by
  simp only [Holds, List.mem_cons, forall_eq_or_imp]
  tauto

/-- The reading of a term: its value, embedded, is the polynomial of its
normal form where that holds, and missing elsewhere. -/
theorem normal_spec (v : Valuation) (known : List (ℕ × AlgebraCertificate.Raw.Fraction)) (hk : KnownFacts v known) :
    ∀ {k : Kind} (t : Term k), (t.eval v).map (embed k) =
      if Holds v (normal known t) then some (AlgebraCertificate.Raw.value (σ v) (normal known t).poly) else none := by
  intro k t
  induction t with
  | @atom k i =>
    simp only [normal]
    cases hl : known.lookup (code k i) with
    | some q =>
      have hr := hk.lookup hl
      rw [readCode_code] at hr
      simp only [Term.eval, hr, Holds, List.not_mem_nil, false_implies, implies_true, and_self,
        if_true, literal_value]
    | none =>
      simp only [Term.eval, Holds, List.mem_singleton, forall_eq, List.not_mem_nil, false_implies,
        implies_true, and_true, atom_value, σ, readCode_code]
      cases (v.read k i) <;> simp
  | @add k a b iha ihb =>
    simp only [Term.eval, normal]
    rw [addOf_map, iha, ihb]
    by_cases ha : Holds v (normal known a) <;> by_cases hb : Holds v (normal known b) <;>
      simp [ha, hb, holds_append, Value.add, AlgebraCertificate.Raw.add_value]
  | @mul k a b iha ihb =>
    simp only [Term.eval, normal]
    rw [mulOf_map, iha, ihb]
    by_cases ha : Holds v (normal known a) <;> by_cases hb : Holds v (normal known b) <;>
      simp [ha, hb, holds_append, Value.mul, AlgebraCertificate.Raw.mul_value]
  | @pow k a n ih =>
    have he : ∀ x : Option k.denote, (powOf k x n).map (embed k) = (x.map (embed k)).map (· ^ n) := by
      intro x; cases k <;> cases x <;> simp [powOf, embed]
    simp only [Term.eval, normal]
    rw [he, ih]
    have hh : Holds v ⟨(normal known a).atoms, (normal known a).conditions, rawPower (normal known a).poly n⟩ ↔
        Holds v (normal known a) := Iff.rfl
    by_cases ha : Holds v (normal known a) <;> simp [ha, hh, rawPower_value]
  | guard c a ih =>
    have he : ∀ (p : Option Bool) {α : Type} (f : α → ℂ) (x : Option α),
        (Binding.guardValue p x).map f = Binding.guardValue p (x.map f) := by
      intro p α f x; unfold Binding.guardValue; split_ifs <;> rfl
    simp only [Term.eval, normal]
    rw [he, ih]
    unfold Binding.guardValue
    by_cases hc : v.condition c = some true <;> by_cases ha : Holds v (normal known a) <;>
      simp [hc, ha, holds_cons]
  | castNZ a ih =>
    have he : ∀ x : Option ℕ, (Functions.castNZ.apply x).map (embed .integer) = x.map (embed .natural) := by
      intro x; cases x <;> simp [Functions.castNZ, Function1.apply, embed]
    simp only [Term.eval, normal, he, ih]
  | castZQ a ih =>
    have he : ∀ x : Option ℤ, (Functions.castZQ.apply x).map (embed .rational) = x.map (embed .integer) := by
      intro x; cases x <;> simp [Functions.castZQ, Function1.apply, embed]
    simp only [Term.eval, normal, he, ih]
  | castQR a ih =>
    have he : ∀ x : Option ℚ, (Functions.castQR.apply x).map (embed .real) = x.map (embed .rational) := by
      intro x; cases x <;> simp [Functions.castQR, Function1.apply, embed]
    simp only [Term.eval, normal, he, ih]

def sameSet (a b : List ℕ) : Bool := a.all (fun x => b.contains x) && b.all (fun x => a.contains x)

theorem sameSet_iff {a b : List ℕ} (h : sameSet a b = true) (P : ℕ → Prop) :
    (∀ n ∈ a, P n) ↔ (∀ n ∈ b, P n) := by
  simp only [sameSet, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  exact ⟨fun ha n hn => ha n (h.2 n hn), fun hb n hn => hb n (h.1 n hn)⟩

def check (known : List (ℕ × AlgebraCertificate.Raw.Fraction)) {k : Kind} (t u : Term k) : Bool :=
  let x := normal known t; let y := normal known u
  sameSet x.atoms y.atoms && sameSet x.conditions y.conditions &&
    AlgebraCertificate.Raw.same x.poly y.poly

/-- Two strict polynomials whose readings agree agree. -/
theorem agree (known : List (ℕ × AlgebraCertificate.Raw.Fraction)) (v : Valuation) (hk : KnownFacts v known)
    {k : Kind} (t u : Term k) (h : check known t u = true) : t.eval v = u.eval v := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨⟨ha, hc⟩, hp⟩ := h
  apply Option.map_injective (embed_injective k)
  rw [normal_spec v known hk t, normal_spec v known hk u]
  have hh : Holds v (normal known t) ↔ Holds v (normal known u) := by
    unfold Holds
    rw [sameSet_iff ha (fun n => (readCode v n).isSome = true),
      sameSet_iff hc (fun c => v.condition c = some true)]
  by_cases ht : Holds v (normal known t)
  · rw [if_pos ht, if_pos (hh.mp ht), AlgebraCertificate.Raw.same_value (σ v) hp]
  · rw [if_neg ht, if_neg (fun hu => ht (hh.mpr hu))]

/-! The facts of literals, from their calculations: a natural or an integer
`k` as the fraction `k / 1`, a rational or a real `n / d` as `n / d`. -/
theorem fact_natural (v : Valuation) (i : ℕ) (k : ℕ) (h : v.natural i = some k) :
    readCode v (code .natural i) = some (AlgebraCertificate.Raw.fractionValue ((k : ℤ), 0)) := by
  rw [readCode_code]; simp [Valuation.read, h, embed, AlgebraCertificate.Raw.fractionValue, AlgebraCertificate.Raw.denominator]
theorem fact_integer (v : Valuation) (i : ℕ) (k : ℤ) (h : v.integer i = some k) :
    readCode v (code .integer i) = some (AlgebraCertificate.Raw.fractionValue (k, 0)) := by
  rw [readCode_code]; simp [Valuation.read, h, embed, AlgebraCertificate.Raw.fractionValue, AlgebraCertificate.Raw.denominator]
theorem fact_rational (v : Valuation) (i : ℕ) (q : ℚ) (n : ℤ) (d : ℕ) (hd : 0 < d)
    (hq : q = (n : ℚ) / (d : ℚ)) (h : v.rational i = some q) :
    readCode v (code .rational i) = some (AlgebraCertificate.Raw.fractionValue (n, d - 1)) := by
  rw [readCode_code]
  simp [Valuation.read, h, embed, AlgebraCertificate.Raw.fractionValue, AlgebraCertificate.Raw.denominator, hq,
    Nat.sub_add_cancel hd]
theorem fact_real (v : Valuation) (i : ℕ) (q : ℚ) (n : ℤ) (d : ℕ) (hd : 0 < d)
    (hq : q = (n : ℚ) / (d : ℚ)) (h : v.real i = some (q : ℝ)) :
    readCode v (code .real i) = some (AlgebraCertificate.Raw.fractionValue (n, d - 1)) := by
  rw [readCode_code]
  simp [Valuation.read, h, embed, AlgebraCertificate.Raw.fractionValue, AlgebraCertificate.Raw.denominator, hq,
    Nat.sub_add_cancel hd]
theorem fact_rational_integer (v : Valuation) (i : ℕ) (k : ℤ) (h : v.rational i = some (k : ℚ)) :
    readCode v (code .rational i) = some (AlgebraCertificate.Raw.fractionValue (k, 0)) := by
  rw [readCode_code]; simp [Valuation.read, h, embed, AlgebraCertificate.Raw.fractionValue, AlgebraCertificate.Raw.denominator]
theorem fact_real_integer (v : Valuation) (i : ℕ) (k : ℤ) (h : v.real i = some ((k : ℚ) : ℝ)) :
    readCode v (code .real i) = some (AlgebraCertificate.Raw.fractionValue (k, 0)) := by
  rw [readCode_code]; simp [Valuation.read, h, embed, AlgebraCertificate.Raw.fractionValue, AlgebraCertificate.Raw.denominator]

#qsym_check_axioms agree

end QSym.StrictPolynomial
