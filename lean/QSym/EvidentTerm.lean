import QSym.DensityTerm
import QSym.FactTerm

/-!
What is evident of the sign of an expression: by the operations in it, where
the facts are only taken as they are written. Everything else needs a reason
in a certificate, so that no time is spent on a search.
-/
set_option linter.unusedSectionVars false
noncomputable section
namespace QSym.RealTerm
variable [Values] [Knowledge] [Sound]

/-! Whether two expressions are written in the same way. -/

def Term.is (t : Term) : Term → Bool := Term.rec (motive := fun _ => Term → Bool)
  (zero := fun u => match u with | .zero => true | _ => false)
  (one := fun u => match u with | .one => true | _ => false)
  (nat := fun n u => match u with | .nat m => Nat.beq n m | _ => false)
  (int := fun n u => match u with | .int m => decide (n = m) | _ => false)
  (rat := fun n u => match u with | .rat m => decide (n = m) | _ => false)
  (atom := fun n u => match u with | .atom m => Nat.beq n m | _ => false)
  (neg := fun _ x u => match u with | .neg a => x a | _ => false)
  (inv := fun _ x u => match u with | .inv a => x a | _ => false)
  (add := fun _ _ x y u => match u with | .add a b => x a && y b | _ => false)
  (sub := fun _ _ x y u => match u with | .sub a b => x a && y b | _ => false)
  (mul := fun _ _ x y u => match u with | .mul a b => x a && y b | _ => false)
  (div := fun _ _ x y u => match u with | .div a b => x a && y b | _ => false)
  (pow := fun _ n x u => match u with | .pow a m => Nat.beq n m && x a | _ => false)
  (fn := fun f _ x u => match u with | .fn g a => decide (f = g) && x a | _ => false) t

theorem Term.is_spec : ∀ {t u : Term}, t.is u = true → t = u := by
  intro t
  induction t with
  | zero | one => intro u h; cases u <;> first | rfl | exact absurd h Bool.false_ne_true
  | nat n | atom n => intro u h; cases u <;> first | exact congrArg _ (Nat.eq_of_beq_eq_true h) | exact absurd h Bool.false_ne_true
  | int n | rat n => intro u h; cases u <;> first | exact congrArg _ (of_decide_eq_true h) | exact absurd h Bool.false_ne_true
  | neg a ih | inv a ih => intro u h; cases u <;> first | exact congrArg _ (ih h) | exact absurd h Bool.false_ne_true
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | div a b iha ihb =>
    intro u h
    cases u <;> first | exact congrArg₂ _ (iha (Bool.and_eq_true_iff.1 h).1) (ihb (Bool.and_eq_true_iff.1 h).2) | exact absurd h Bool.false_ne_true
  | pow a n ih =>
    intro u h
    cases u <;> first | exact congrArg₂ _ (ih (Bool.and_eq_true_iff.1 h).2) (Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.1 h).1) | exact absurd h Bool.false_ne_true
  | fn f a ih =>
    intro u h
    cases u <;> first | exact congrArg₂ _ (of_decide_eq_true (Bool.and_eq_true_iff.1 h).1) (ih (Bool.and_eq_true_iff.1 h).2) | exact absurd h Bool.false_ne_true

/-! What is known of a number. -/

/-- That it is not negative, and that it is not zero. -/
structure Known where
  least : Bool
  apart : Bool

def Known.says (k : Known) : Bound → Bool
  | .least => k.least
  | .above => k.least && k.apart
  | .apart => k.apart

def Known.holds (k : Known) (x : ℝ) : Prop := (k.least = true → 0 ≤ x) ∧ (k.apart = true → x ≠ 0)

theorem Known.holds.above {k : Known} {x : ℝ} (h : k.holds x) (l : k.least = true) (a : k.apart = true) : 0 < x := lt_of_le_of_ne (h.1 l) (h.2 a).symm

theorem Known.says_spec {k : Known} {x : ℝ} (h : k.holds x) : ∀ {g : Bound}, k.says g = true → g.says x
  | .least, e => h.1 e
  | .above, e => h.above (Bool.and_eq_true_iff.1 e).1 (Bool.and_eq_true_iff.1 e).2
  | .apart, e => h.2 e

/-- What the facts say of an expression, or of its negation, where this is known already: that it is not negative, and that it is not zero. -/
def listed (t : Term) : List Fact → Bool → Bool → Known
  | [], l, a => ⟨l, a⟩
  | f :: hs, l, a => match f.2.is t with
    | true => match f.1 with
      | .above => ⟨true, true⟩
      | .least => match a with | true => ⟨true, true⟩ | false => listed t hs true false
      | .apart => match l with | true => ⟨true, true⟩ | false => listed t hs false true
    | false => match f.2.is (.neg t) with
      | true => match f.1 with
        | .least => listed t hs l a
        | _ => match l with | true => ⟨true, true⟩ | false => listed t hs false true
      | false => listed t hs l a

private theorem Known.full {x : ℝ} (l : 0 ≤ x) (a : x ≠ 0) : Known.holds ⟨true, true⟩ x := ⟨fun _ => l, fun _ => a⟩

theorem listed_holds {xs : List ℝ} {t : Term} : ∀ {hs : List Fact} {l a : Bool}, (∀ f ∈ hs, Fact.holds xs f) → Known.holds ⟨l, a⟩ (t.denote xs) → (listed t hs l a).holds (t.denote xs)
  | [], _, _, _, h => h
  | f :: hs, l, a, hf, h => by
    have rest := fun g hg => hf g (List.mem_cons_of_mem _ hg)
    have here : f.1.says (f.2.denote xs) := hf f (List.mem_cons_self ..)
    have none_ : ∀ {b : Bool}, b = false → b = true → False := fun e e' => absurd (e.symm.trans e') Bool.false_ne_true
    unfold listed
    split
    · rename_i same
      rw [Term.is_spec same] at here
      split
      · rename_i e; rw [e] at here
        exact Known.full (le_of_lt here) (ne_of_gt here)
      · rename_i e; rw [e] at here
        split
        · exact Known.full here (h.2 rfl)
        · exact listed_holds rest ⟨fun _ => here, fun e => (none_ rfl e).elim⟩
      · rename_i e; rw [e] at here
        split
        · exact Known.full (h.1 rfl) here
        · exact listed_holds rest ⟨fun e => (none_ rfl e).elim, fun _ => here⟩
    · split
      · rename_i opposite
        rw [Term.is_spec opposite] at here
        split
        · exact listed_holds rest h
        · rename_i ne
          have a : t.denote xs ≠ 0 := fun z => by
            have here : f.1.says (-t.denote xs) := here
            rw [z, neg_zero] at here
            cases hb : f.1 with
            | least => exact ne hb
            | above => rw [hb] at here; exact lt_irrefl _ here
            | apart => rw [hb] at here; exact here rfl
          split
          · exact Known.full (h.1 rfl) a
          · exact listed_holds rest ⟨fun e => (none_ rfl e).elim, fun _ => a⟩
      · exact listed_holds rest h

/-- By these facts, and by those on the parameters where they do not suffice. -/
def stated (t : Term) (hs : List Fact) (l a : Bool) : Known := match listed t hs l a with
  | ⟨true, true⟩ => ⟨true, true⟩
  | ⟨l, a⟩ => listed t Knowledge.facts l a

theorem stated_holds {xs : List ℝ} {t : Term} {hs : List Fact} {l a : Bool} (h : ∀ f ∈ hs, Fact.holds xs f) (k : Known.holds ⟨l, a⟩ (t.denote xs)) : (stated t hs l a).holds (t.denote xs) := by
  have k := listed_holds h k
  unfold stated
  split
  · rename_i e; rwa [e] at k
  · rename_i l a _ e; rw [e] at k
    exact listed_holds (fun f hf => Sound.known f hf xs) k

/-- The facts are only used where something is not known. -/
def settled (t : Term) (hs : List Fact) (k : Known) : Known := match k.least, k.apart with
  | true, true => ⟨true, true⟩
  | l, a => stated t hs l a

theorem settled_holds {xs : List ℝ} {t : Term} {hs : List Fact} {k : Known} (hf : ∀ f ∈ hs, Fact.holds xs f) (h : k.holds (t.denote xs)) : (settled t hs k).holds (t.denote xs) := by
  unfold settled
  split
  · rename_i l a; exact Known.full (h.1 l) (h.2 a)
  · exact stated_holds hf h

/-! The operations. -/

def Known.none : Known := ⟨false, false⟩
def Known.any : Known := ⟨true, true⟩
def Known.both (a b : Known) : Known := ⟨a.least && b.least, a.apart && b.apart⟩
def Known.sum (a b : Known) : Known := ⟨a.least && b.least, a.least && b.least && (a.apart || b.apart)⟩

/-- For a function, where `k` is known of the argument, and `l` of this minus one. -/
def Fun.known (f : Fun) (k l : Known) : Known := match f with
  | .exp | .cosh | .erfc | .pi => .any
  | .erf | .erfi | .sinh | .tanh | .atan => k
  | .sqrt => ⟨true, k.least && k.apart⟩
  | .abs => ⟨true, k.apart⟩
  | .power _ => ⟨k.least, k.least && k.apart⟩
  | .log => ⟨l.least, l.least && l.apart⟩
  | .expint => ⟨k.least && k.apart, k.least && k.apart⟩
  | .bessel _ => ⟨true, k.least && k.apart⟩
  | .sin | .cos | .par _ => .none

theorem Known.none_holds (x : ℝ) : Known.none.holds x := ⟨fun e => absurd e Bool.false_ne_true, fun e => absurd e Bool.false_ne_true⟩
theorem Known.any_holds {x : ℝ} (h : 0 < x) : Known.any.holds x := ⟨fun _ => h.le, fun _ => h.ne'⟩

def Fun.increasing : Fun → Bool
  | .exp | .erf | .erfi | .sinh | .tanh | .atan => true
  | _ => false

/-- For a difference of two values of an increasing function. -/
def risen (hs : List Fact) : Term → Term → Known
  | .fn f a, .fn g b => match decide (f = g) with
    | true => match f.increasing with
      | true => stated (.sub a b) hs false false
      | false => match (decide (f = .log) && (stated b hs false false).says .above) || (decide (f = .sqrt) && (stated b hs false false).least) with
        | true => ⟨(stated (.sub a b) hs false false).least, (stated (.sub a b) hs false false).says .above⟩
        | false => .none
    | false => .none
  | _, _ => .none

/-- What is evident of an expression. -/
def Term.evidence (hs : List Fact) (t : Term) : Known := Term.rec (motive := fun _ => Known)
  (zero := ⟨true, false⟩) (one := .any) (nat := fun n => ⟨true, !Nat.beq n 0⟩) (int := fun z => ⟨decide (0 ≤ z), decide (z ≠ 0)⟩) (rat := fun q => ⟨decide (0 ≤ q), decide (q ≠ 0)⟩)
  (atom := fun i => stated (.atom i) hs false false)
  (neg := fun a x => stated (.neg a) hs false x.apart)
  (inv := fun a x => settled (.inv a) hs x)
  (add := fun a b x y => settled (.add a b) hs (x.sum y))
  (sub := fun a b _ _ => stated (.sub a b) hs (risen hs a b).least (risen hs a b).apart)
  (mul := fun a b x y => settled (.mul a b) hs (x.both y))
  (div := fun a b x y => settled (.div a b) hs (x.both y))
  (pow := fun a n x => settled (.pow a n) hs ⟨x.least || Nat.beq (n % 2) 0, x.apart⟩)
  (fn := fun f a x => settled (.fn f a) hs (f.known x (stated (.sub a .one) hs false false))) t

theorem Fun.strictMono : ∀ {f : Fun}, f.increasing = true → StrictMono f.at
  | .exp, _ => Real.exp_strictMono
  | .erf, _ => fun _ _ h => FunctionOrder.erf trivial trivial h
  | .erfi, _ => fun _ _ h => FunctionOrder.erfi trivial trivial h
  | .sinh, _ => Real.sinh_strictMono
  | .tanh, _ => fun _ _ h => FunctionOrder.tanh trivial trivial h
  | .atan, _ => Real.arctan_strictMono

private theorem carried {f : ℝ → ℝ} (hf : StrictMono f) (h0 : f 0 = 0) {k : Known} {x : ℝ} (h : k.holds x) : k.holds (f x) :=
  ⟨fun e => h0.symm.le.trans (hf.monotone (h.1 e)), fun e z => h.2 e (hf.injective (z.trans h0.symm))⟩

theorem Fun.known_holds {k l : Known} {x : ℝ} (h : k.holds x) (hl : l.holds (x - 1)) (f : Fun) : (f.known k l).holds (f.at x) := by
  have origin (k : ℝ → ℝ) : 2 / Real.sqrt Real.pi * (∫ t in (0 : ℝ)..0, k t) = 0 := by rw [intervalIntegral.integral_same, mul_zero]
  cases f with
  | exp => exact Known.any_holds (Real.exp_pos x)
  | cosh => exact Known.any_holds (Real.cosh_pos x)
  | erfc => exact Known.any_holds (FunctionOrder.erfc_pos x)
  | pi => exact Known.any_holds Real.pi_pos
  | erf => exact carried (fun _ _ h => FunctionOrder.erf trivial trivial h) (origin _) h
  | erfi => exact carried (fun _ _ h => FunctionOrder.erfi trivial trivial h) (origin _) h
  | sinh => exact carried Real.sinh_strictMono Real.sinh_zero h
  | tanh => exact carried (fun _ _ h => FunctionOrder.tanh trivial trivial h) Real.tanh_zero h
  | atan => exact carried Real.arctan_strictMono Real.arctan_zero h
  | sqrt => exact ⟨fun _ => Real.sqrt_nonneg x, fun e => (Real.sqrt_pos.2 (h.above (Bool.and_eq_true_iff.1 e).1 (Bool.and_eq_true_iff.1 e).2)).ne'⟩
  | abs => exact ⟨fun _ => abs_nonneg x, fun e => abs_ne_zero.2 (h.2 e)⟩
  | power q => exact ⟨fun e => Real.rpow_nonneg (h.1 e) _, fun e => (Real.rpow_pos_of_pos (h.above (Bool.and_eq_true_iff.1 e).1 (Bool.and_eq_true_iff.1 e).2) _).ne'⟩
  | log => exact ⟨fun e => Real.log_nonneg (sub_nonneg.1 (hl.1 e)), fun e => (Real.log_pos (sub_pos.1 (hl.above (Bool.and_eq_true_iff.1 e).1 (Bool.and_eq_true_iff.1 e).2))).ne'⟩
  | expint =>
    have := fun e => Special.expint_pos (h.above (Bool.and_eq_true_iff.1 e).1 (Bool.and_eq_true_iff.1 e).2)
    exact ⟨fun e => (this e).le, fun e => (this e).ne'⟩
  | bessel n => exact ⟨fun _ => Special.besselK_nonneg n x, fun e => (Special.besselK_pos n (h.above (Bool.and_eq_true_iff.1 e).1 (Bool.and_eq_true_iff.1 e).2)).ne'⟩
  | sin | cos | par => exact Known.none_holds _

theorem risen_holds {hs : List Fact} {xs : List ℝ} (h : ∀ f ∈ hs, Fact.holds xs f) (a b : Term) : (risen hs a b).holds (a.denote xs - b.denote xs) := by
  unfold risen
  split
  · rename_i f a g b
    have d : (stated (.sub a b) hs false false).holds (a.denote xs - b.denote xs) := stated_holds (t := .sub a b) h (Known.none_holds _)
    have k : (stated b hs false false).holds (b.denote xs) := stated_holds h (Known.none_holds _)
    split
    · rename_i e
      have e := of_decide_eq_true e
      subst e
      split
      · rename_i m
        exact ⟨fun l => sub_nonneg.2 ((Fun.strictMono m).monotone (sub_nonneg.1 (d.1 l))), fun l z => d.2 l (sub_eq_zero.2 ((Fun.strictMono m).injective (sub_eq_zero.1 z)))⟩
      · split
        · rename_i p
          rcases Bool.or_eq_true_iff.1 p with p | p <;> obtain ⟨e, p⟩ := Bool.and_eq_true_iff.1 p <;> have e := of_decide_eq_true e <;> subst e
          · have b0 : 0 < b.denote xs := Known.says_spec (g := .above) k p
            exact ⟨fun l => sub_nonneg.2 (Real.log_le_log b0 (sub_nonneg.1 (d.1 l))), fun l => (sub_pos.2 (Real.log_lt_log b0 (sub_pos.1 (Known.says_spec (g := .above) d l)))).ne'⟩
          · have b0 : 0 ≤ b.denote xs := k.1 p
            exact ⟨fun l => sub_nonneg.2 (Real.sqrt_le_sqrt (sub_nonneg.1 (d.1 l))), fun l => (sub_pos.2 (Real.sqrt_lt_sqrt b0 (sub_pos.1 (Known.says_spec (g := .above) d l)))).ne'⟩
        · exact Known.none_holds _
    · exact Known.none_holds _
  · exact Known.none_holds _

theorem Term.evidence_holds {hs : List Fact} {xs : List ℝ} (h : ∀ f ∈ hs, Fact.holds xs f) (t : Term) : (t.evidence hs).holds (t.denote xs) := by
  induction t with
  | zero => exact ⟨fun _ => le_rfl, fun e => absurd e Bool.false_ne_true⟩
  | one => exact Known.any_holds zero_lt_one
  | nat n =>
    refine ⟨fun _ => Nat.cast_nonneg n, fun e => Nat.cast_ne_zero.2 fun z => ?_⟩
    subst z; exact absurd e Bool.false_ne_true
  | int z => exact ⟨fun e => Int.cast_nonneg.2 (of_decide_eq_true e), fun e => Int.cast_ne_zero.2 (of_decide_eq_true e)⟩
  | rat q => exact ⟨fun e => Rat.cast_nonneg.2 (of_decide_eq_true e), fun e => Rat.cast_ne_zero.2 (of_decide_eq_true e)⟩
  | atom i => exact stated_holds h (Known.none_holds _)
  | sub a b => exact stated_holds h (risen_holds h a b)
  | neg a ih => exact stated_holds h ⟨fun e => absurd e Bool.false_ne_true, fun e => neg_ne_zero.2 (ih.2 e)⟩
  | inv a ih => exact settled_holds h ⟨fun e => inv_nonneg.2 (ih.1 e), fun e => inv_ne_zero (ih.2 e)⟩
  | add a b iha ihb =>
    refine settled_holds h ⟨fun e => add_nonneg (iha.1 (Bool.and_eq_true_iff.1 e).1) (ihb.1 (Bool.and_eq_true_iff.1 e).2), fun e => ?_⟩
    obtain ⟨l, r⟩ := Bool.and_eq_true_iff.1 e
    obtain ⟨la, lb⟩ := Bool.and_eq_true_iff.1 l
    rcases Bool.or_eq_true_iff.1 r with r | r
    · exact (add_pos_of_pos_of_nonneg (iha.above la r) (ihb.1 lb)).ne'
    · exact (add_pos_of_nonneg_of_pos (iha.1 la) (ihb.above lb r)).ne'
  | mul a b iha ihb =>
    exact settled_holds h ⟨fun e => mul_nonneg (iha.1 (Bool.and_eq_true_iff.1 e).1) (ihb.1 (Bool.and_eq_true_iff.1 e).2),
      fun e => mul_ne_zero (iha.2 (Bool.and_eq_true_iff.1 e).1) (ihb.2 (Bool.and_eq_true_iff.1 e).2)⟩
  | div a b iha ihb =>
    exact settled_holds h ⟨fun e => div_nonneg (iha.1 (Bool.and_eq_true_iff.1 e).1) (ihb.1 (Bool.and_eq_true_iff.1 e).2),
      fun e => div_ne_zero (iha.2 (Bool.and_eq_true_iff.1 e).1) (ihb.2 (Bool.and_eq_true_iff.1 e).2)⟩
  | pow a n ih =>
    refine settled_holds h ⟨fun e => (Bool.or_eq_true_iff.1 e).elim (fun e => pow_nonneg (ih.1 e) n) fun e => ?_, fun e => pow_ne_zero n (ih.2 e)⟩
    exact (Nat.even_iff.2 (Nat.eq_of_beq_eq_true e)).pow_nonneg _
  | fn f a ih => exact settled_holds h (Fun.known_holds ih (stated_holds (t := .sub a .one) h (Known.none_holds _)) f)

/-- Whether this is evident. -/
def Term.evident (hs : List Fact) (t : Term) (g : Bound) : Bool := (t.evidence hs).says g

theorem Term.evident_spec {hs : List Fact} {xs : List ℝ} (h : ∀ f ∈ hs, Fact.holds xs f) {t : Term} {g : Bound} (e : t.evident hs g = true) : g.says (t.denote xs) :=
  Known.says_spec (t.evidence_holds h) e
#qsym_check_axioms Term.evident_spec

end QSym.RealTerm
