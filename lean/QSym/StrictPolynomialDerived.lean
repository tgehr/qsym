import QSym.StrictPolynomial

/-! Strict polynomials with derived atoms. A natural less a literal, `x - c`,
is defined exactly where `c ≤ x`, and there its value is that of `x` less
`c`: an atom that is such a difference is read as the polynomial of its base
less the literal, where it is defined. Its base is defined there too, so the
atoms that two readings need are compared with the bases of their derived
atoms added. Two readings, one of which writes `x` where the other writes
`(x - 1) + 1`, so agree. -/
namespace QSym.StrictPolynomial
open Classical

/-- A derived atom: its code, the code of its base, and the literal. -/
abbrev Derived := ℕ × ℕ × ℕ

/-- Where a derived atom is defined, its base is, and exceeds it by the literal. -/
def DerivedFacts (v : Valuation) : List Derived → Prop
  | [] => True
  | (s, x, c) :: rest => (∀ w, readCode v s = some w → readCode v x = some (w + c)) ∧ DerivedFacts v rest

def derivedLookup : List Derived → ℕ → Option (ℕ × ℕ)
  | [], _ => none
  | (s, x, c) :: rest, n => if n = s then some (x, c) else derivedLookup rest n

theorem DerivedFacts.lookup {v : Valuation} {derived : List Derived} (h : DerivedFacts v derived)
    {n x c : ℕ} (hl : derivedLookup derived n = some (x, c)) :
    ∀ w, readCode v n = some w → readCode v x = some (w + c) := by
  induction derived with
  | nil => simp [derivedLookup] at hl
  | cons d rest ih =>
    rcases d with ⟨s, y, e⟩
    obtain ⟨hd, hr⟩ := h
    by_cases hns : n = s
    · subst hns
      simp only [derivedLookup, if_true, Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      exact hd
    · simp only [derivedLookup, hns, if_false] at hl
      exact ih hr hl

def derivedPoly (x c : ℕ) : AlgebraCertificate.Raw.Polynomial :=
  AlgebraCertificate.Raw.add (atomPoly x) (literalPoly (-(c : ℤ), 0))

theorem derivedPoly_value (τ : ℕ → ℂ) (x c : ℕ) :
    AlgebraCertificate.Raw.value τ (derivedPoly x c) = τ x - c := by
  simp only [derivedPoly, AlgebraCertificate.Raw.add_value, atom_value, literal_value,
    AlgebraCertificate.Raw.fractionValue, AlgebraCertificate.Raw.denominator]
  push_cast; ring

/-- The normal form, with the derived atoms read through their bases. -/
def normalD (known : List (ℕ × AlgebraCertificate.Raw.Fraction)) (derived : List Derived) : {k : Kind} → Term k → Normal
  | k, .atom i =>
    match known.lookup (code k i) with
    | some q => ⟨[], [], literalPoly q⟩
    | none =>
      match derivedLookup derived (code k i) with
      | some (x, c) => ⟨[code k i], [], derivedPoly x c⟩
      | none => ⟨[code k i], [], atomPoly (code k i)⟩
  | _, .add a b =>
    let x := normalD known derived a; let y := normalD known derived b
    ⟨x.atoms ++ y.atoms, x.conditions ++ y.conditions, AlgebraCertificate.Raw.add x.poly y.poly⟩
  | _, .mul a b =>
    let x := normalD known derived a; let y := normalD known derived b
    ⟨x.atoms ++ y.atoms, x.conditions ++ y.conditions, AlgebraCertificate.Raw.mul x.poly y.poly⟩
  | _, .pow a n => let x := normalD known derived a; ⟨x.atoms, x.conditions, rawPower x.poly n⟩
  | _, .guard c a => let x := normalD known derived a; ⟨x.atoms, c :: x.conditions, x.poly⟩
  | _, .castNZ a => normalD known derived a
  | _, .castZQ a => normalD known derived a
  | _, .castQR a => normalD known derived a

theorem normalD_spec (v : Valuation) (known : List (ℕ × AlgebraCertificate.Raw.Fraction)) (derived : List Derived)
    (hk : KnownFacts v known) (hd : DerivedFacts v derived) :
    ∀ {k : Kind} (t : Term k), (t.eval v).map (embed k) =
      if Holds v (normalD known derived t) then
        some (AlgebraCertificate.Raw.value (σ v) (normalD known derived t).poly) else none := by
  intro k t
  induction t with
  | @atom k i =>
    simp only [normalD]
    cases hl : known.lookup (code k i) with
    | some q =>
      have hr := hk.lookup hl
      rw [readCode_code] at hr
      simp only [Term.eval, hr, Holds, List.not_mem_nil, false_implies, implies_true, and_self,
        if_true, literal_value]
    | none =>
      cases hm : derivedLookup derived (code k i) with
      | some p =>
        rcases p with ⟨x, c⟩
        have hf := hd.lookup hm
        simp only [Term.eval, Holds, List.mem_singleton, forall_eq, List.not_mem_nil, false_implies,
          implies_true, and_true, derivedPoly_value]
        rw [← readCode_code]
        cases hw : readCode v (code k i) with
        | none => simp
        | some w =>
          have hx := hf w hw
          simp [σ, hx]
      | none =>
        simp only [Term.eval, Holds, List.mem_singleton, forall_eq, List.not_mem_nil, false_implies,
          implies_true, and_true, atom_value, σ, readCode_code]
        cases (v.read k i) <;> simp
  | @add k a b iha ihb =>
    simp only [Term.eval, normalD]
    rw [addOf_map, iha, ihb]
    by_cases ha : Holds v (normalD known derived a) <;> by_cases hb : Holds v (normalD known derived b) <;>
      simp [ha, hb, holds_append, Value.add, AlgebraCertificate.Raw.add_value]
  | @mul k a b iha ihb =>
    simp only [Term.eval, normalD]
    rw [mulOf_map, iha, ihb]
    by_cases ha : Holds v (normalD known derived a) <;> by_cases hb : Holds v (normalD known derived b) <;>
      simp [ha, hb, holds_append, Value.mul, AlgebraCertificate.Raw.mul_value]
  | @pow k a n ih =>
    have he : ∀ x : Option k.denote, (powOf k x n).map (embed k) = (x.map (embed k)).map (· ^ n) := by
      intro x; cases k <;> cases x <;> simp [powOf, embed]
    simp only [Term.eval, normalD]
    rw [he, ih]
    have hh : Holds v ⟨(normalD known derived a).atoms, (normalD known derived a).conditions,
        rawPower (normalD known derived a).poly n⟩ ↔ Holds v (normalD known derived a) := Iff.rfl
    by_cases ha : Holds v (normalD known derived a) <;> simp [ha, hh, rawPower_value]
  | guard c a ih =>
    have he : ∀ (p : Option Bool) {α : Type} (f : α → ℂ) (x : Option α),
        (Binding.guardValue p x).map f = Binding.guardValue p (x.map f) := by
      intro p α f x; unfold Binding.guardValue; split_ifs <;> rfl
    simp only [Term.eval, normalD]
    rw [he, ih]
    unfold Binding.guardValue
    by_cases hc : v.condition c = some true <;> by_cases ha : Holds v (normalD known derived a) <;>
      simp [hc, ha, holds_cons]
  | castNZ a ih =>
    have he : ∀ x : Option ℕ, (Functions.castNZ.apply x).map (embed .integer) = x.map (embed .natural) := by
      intro x; cases x <;> simp [Functions.castNZ, Function1.apply, embed]
    simp only [Term.eval, normalD, he, ih]
  | castZQ a ih =>
    have he : ∀ x : Option ℤ, (Functions.castZQ.apply x).map (embed .rational) = x.map (embed .integer) := by
      intro x; cases x <;> simp [Functions.castZQ, Function1.apply, embed]
    simp only [Term.eval, normalD, he, ih]
  | castQR a ih =>
    have he : ∀ x : Option ℚ, (Functions.castQR.apply x).map (embed .real) = x.map (embed .rational) := by
      intro x; cases x <;> simp [Functions.castQR, Function1.apply, embed]
    simp only [Term.eval, normalD, he, ih]

/-- The atoms with the bases of the derived ones among them. -/
def closeAtoms (derived : List Derived) (atoms : List ℕ) : List ℕ :=
  atoms ++ derived.filterMap (fun d => if atoms.contains d.1 then some d.2.1 else none)

theorem close_holds {v : Valuation} {derived : List Derived} (hd : DerivedFacts v derived) (atoms : List ℕ) :
    (∀ n ∈ closeAtoms derived atoms, (readCode v n).isSome) ↔ (∀ n ∈ atoms, (readCode v n).isSome) := by
  constructor
  · intro h n hn; exact h n (List.mem_append_left _ hn)
  · intro h n hn
    rcases List.mem_append.mp hn with hn | hn
    · exact h n hn
    · obtain ⟨d, hdm, hdn⟩ := List.mem_filterMap.mp hn
      rcases d with ⟨s, x, c⟩
      by_cases hs : atoms.contains s
      · simp only [hs, if_true, Option.some.injEq] at hdn
        subst hdn
        have hsome := h s (List.contains_iff_mem.mp hs)
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hsome
        -- the facts of the derived atom in the list
        have facts : ∀ (l : List Derived), DerivedFacts v l → (s, x, c) ∈ l →
            ∀ w, readCode v s = some w → readCode v x = some (w + c) := by
          intro l
          induction l with
          | nil => intro _ hm; simp at hm
          | cons e rest ih =>
            intro hl hm
            rcases e with ⟨s', x', c'⟩
            obtain ⟨he, hr⟩ := hl
            rcases List.mem_cons.mp hm with hm | hm
            · simp only [Prod.mk.injEq] at hm
              obtain ⟨rfl, rfl, rfl⟩ := hm
              exact he
            · exact ih hr hm
        rw [facts derived hd hdm w hw]; rfl
      · rw [if_neg hs] at hdn
        exact absurd hdn (by simp)

def checkD (known : List (ℕ × AlgebraCertificate.Raw.Fraction)) (derived : List Derived) {k : Kind} (t u : Term k) : Bool :=
  let x := normalD known derived t; let y := normalD known derived u
  sameSet (closeAtoms derived x.atoms) (closeAtoms derived y.atoms) && sameSet x.conditions y.conditions &&
    AlgebraCertificate.Raw.same x.poly y.poly

/-- Two strict polynomials whose readings with derived atoms agree agree. -/
theorem agreeD (known : List (ℕ × AlgebraCertificate.Raw.Fraction)) (derived : List Derived) (v : Valuation)
    (hk : KnownFacts v known) (hd : DerivedFacts v derived)
    {k : Kind} (t u : Term k) (h : checkD known derived t u = true) : t.eval v = u.eval v := by
  simp only [checkD, Bool.and_eq_true] at h
  obtain ⟨⟨ha, hc⟩, hp⟩ := h
  apply Option.map_injective (embed_injective k)
  rw [normalD_spec v known derived hk hd t, normalD_spec v known derived hk hd u]
  have hh : Holds v (normalD known derived t) ↔ Holds v (normalD known derived u) := by
    unfold Holds
    rw [← close_holds hd (normalD known derived t).atoms, ← close_holds hd (normalD known derived u).atoms,
      sameSet_iff ha (fun n => (readCode v n).isSome = true),
      sameSet_iff hc (fun c => v.condition c = some true)]
  by_cases ht : Holds v (normalD known derived t)
  · rw [if_pos ht, if_pos (hh.mp ht), AlgebraCertificate.Raw.same_value (σ v) hp]
  · rw [if_neg ht, if_neg (fun hu => ht (hh.mpr hu))]

/-- The fact of a natural less a literal: where it is defined, its base
exceeds it by the literal. -/
theorem fact_derived_natural (v : Valuation) (i j c : ℕ)
    (h : Functions.subN.apply (v.natural j) (some c) = v.natural i) :
    ∀ w, readCode v (code .natural i) = some w → readCode v (code .natural j) = some (w + c) := by
  intro w hw
  rw [readCode_code] at hw ⊢
  simp only [Valuation.read] at hw ⊢
  rw [← h] at hw
  cases hj : v.natural j with
  | none => rw [hj] at hw; simp [Function2.apply] at hw
  | some y =>
    rw [hj] at hw
    simp only [Function2.apply, Functions.subN, Option.some_bind, Option.map_some', Option.map_eq_some'] at hw
    split_ifs at hw with hle
    · obtain ⟨z, hz, rfl⟩ := hw
      simp only [Option.some.injEq] at hz
      subst hz
      simp only [Option.map_some', embed, Option.some.injEq]
      push_cast [Nat.cast_sub hle]; ring
    · simp at hw

end QSym.StrictPolynomial
