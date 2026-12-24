import QSym.UniformPartition
import QSym.DrawData
import QSym.FiniteLaw
import QSym.NullRows

/-! Programs that test one uniform draw as data. The tests compare expressions
that are affine in the draw, so that on each of finitely many intervals the
program rejects, or returns one point with one rate. What it returns there is
the part of the law that is shown for this interval. -/
noncomputable section
namespace QSym.Distribution.Uniform.Cuts
open MeasureTheory Set
open Partition (Outcome Total Probe)
open RealTerm (Term Cond Piece Cell Poly atomAt variableAt)
open Spline (Range boxOf rational rational_value interval interval_box Leaf)

/-- What a program does with a draw. A point of the kind `π` has a value for every draw. -/
inductive Image (π : Type) where
  | reject
  | point (p : π)
  | weighted (r : Piece) (p : π)
  | choose (c : Cond) (a b : Image π)

namespace Image
variable {π α : Type} (value : π → ℝ → α)

def run : Image π → ℝ → Option (D α)
  | reject, _ => some .zero
  | point p, x => some (.dirac (value p x))
  | weighted r p, x => some (.scale (r.denote [x]) (.dirac (value p x)))
  | choose c a b, x => if c.holds [x] = true then a.run x else b.run x

theorem total : ∀ e : Image π, Total (e.run value)
  | reject, _ => .inl rfl
  | point _, _ => .inr (.inl ⟨_, rfl⟩)
  | weighted _ _, _ => .inr (.inr ⟨_, _, rfl⟩)
  | choose c a b, x => by
    show Outcome (if c.holds [x] = true then a.run value x else b.run value x)
    split_ifs
    · exact total a x
    · exact total b x

/-- What is left of the program on an interval: a point, perhaps with a rate, or nothing. -/
def on (c : Cell) : Image π → Option (Option (Option Piece × π))
  | reject => some none
  | point p => some (some (none, p))
  | weighted r p => some (some (some r, p))
  | choose q a b => match q.on 0 c with
    | some true => a.on c
    | some false => b.on c
    | none => none

def outcome : Option (Option Piece × π) → ℝ → Option (D α)
  | none, _ => some .zero
  | some (none, p), x => some (.dirac (value p x))
  | some (some r, p), x => some (.scale (r.denote [x]) (.dirac (value p x)))

theorem on_run {c : Cell} {x : ℝ} (hx : c.has x) : ∀ {e : Image π} {o}, e.on c = some o → e.run value x = outcome value o x
  | reject, _, h => by cases h; rfl
  | point _, _, h => by cases h; rfl
  | weighted _ _, _, h => by cases h; rfl
  | choose q a b, o, h => by
    unfold on at h
    show (if q.holds [x] = true then a.run value x else b.run value x) = _
    split at h
    · rename_i e; rw [Cond.on_value [x] 0 hx e, if_pos rfl]; exact on_run hx h
    · rename_i e; rw [Cond.on_value [x] 0 hx e, if_neg Bool.false_ne_true]; exact on_run hx h
    · cases h
end Image

/-- The rate of a point on an interval, where it is constant. -/
def rate (c : Cell) : Option Piece → Option ℚ
  | none => some 1
  | some r => (r.on 0 c).bind fun p => match RealTerm.affine 0 p with
    | some (a, b) => if a = 0 then some b else none
    | none => none

/-- The coefficients of a point that is affine in the draw on an interval. -/
def place (c : Cell) (p : Piece) : Option (ℚ × ℚ) := (p.on 0 c).bind (RealTerm.affine 0)

theorem place_value {c : Cell} {p : Piece} {a b : ℚ} (h : place c p = some (a, b)) {x : ℝ} (hx : c.has x) : p.denote [x] = a * x + b := by
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.1 h
  exact (Piece.on_value [x] 0 hx hq).trans (RealTerm.affine_value [x] 0 h)

theorem rate_value {c : Cell} {r : Piece} {q : ℚ} (h : rate c (some r) = some q) {x : ℝ} (hx : c.has x) : r.denote [x] = q := by
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.1 h
  rw [Piece.on_value [x] 0 hx hp]
  split at h
  · rename_i a b e
    split_ifs at h with ha
    cases h; subst ha
    rw [RealTerm.affine_value [x] 0 e]; simp
  · cases h

/-- The law on an interval, with its mass. -/
inductive Share where
  | zero
  | atom (p y : Term)
  | slab (p : Term) (r : Range)
  | square (p : Term) (r : Range) (s c d : Term)

namespace Share
def law : Share → D ℝ
  | zero => .zero
  | atom p y => Partition.atom (p.denote []) (y.denote [])
  | slab p r => Partition.slab (p.denote []) (r.1.denote []) (r.2.denote [])
  | square p r s _ _ => Partition.shiftedSquare (p.denote []) (r.1.denote []) (r.2.denote []) (s.denote [])

/-- The image of the interval from `l` to `u` under `c * x + d`. -/
def onto (l u c d : ℚ) (r : Range) : Bool := decide (c ≠ 0) &&
  decide (interval r = some (if 0 < c then (c * l + d, c * u + d) else (c * u + d, c * l + d)))

/-- What a program does on an interval, on which the draw has the density `w`,
is this part of the law. -/
def fits (w l u : ℚ) : Option (Option Piece × Piece) → Share → Bool
  | none, zero => true
  | some (r, q), atom p y => match rate (.between l u) r, place (.between l u) q with
    | some ρ, some (c, d) => decide (c = 0) && decide (rational y = some d) && decide (rational p = some (w * ρ * (u - l)))
    | _, _ => false
  | some (r, q), slab p v => match rate (.between l u) r, place (.between l u) q with
    | some ρ, some (c, d) => onto l u c d v && decide (rational p = some (w * ρ * (u - l)))
    | _, _ => false
  | some (r, q), square p v s c d => match rate (.between l u) r, rational c, rational d with
    | some ρ, some c', some d' => onto l u c' d' v && decide (rational p = some (w * ρ * (u - l))) &&
      (match q.on 0 (.between l u), (Term.add (.pow (.add (.mul c (.atom 0)) d) 2) s).poly with
        | some p, some q => decide (p = q)
        | _, _ => false) && (rational s).isSome
    | _, _, _ => false
  | _, _ => false
end Share

variable {l u w : ℚ} {f : ℝ → ℝ} {k : ℝ → Option (D ℝ)}

/-- The ends of the image, and the mass on it. -/
theorem onto_ends {c d : ℚ} {r : Range} (hl : l < u) (h : Share.onto l u c d r = true) {p : Term} (hp : rational p = some (w * (u - l))) :
    (c : ℝ) ≠ 0 ∧ r.1.denote [] < r.2.denote [] ∧
    ((r.1.denote [] = c * l + d ∧ r.2.denote [] = c * u + d ∧ p.denote [] * (r.2.denote [] - r.1.denote [])⁻¹ = w * (c : ℝ)⁻¹) ∨
     (r.2.denote [] = c * l + d ∧ r.1.denote [] = c * u + d ∧ p.denote [] * (r.2.denote [] - r.1.denote [])⁻¹ = -(w * (c : ℝ)⁻¹))) := by
  simp only [Share.onto, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hc, h⟩ := h
  have hc' : (c : ℝ) ≠ 0 := Rat.cast_ne_zero.2 hc
  have hl' : ((u : ℝ) - l) ≠ 0 := by have : (l : ℝ) < u := Rat.cast_lt.2 hl; linarith
  obtain ⟨order, ends⟩ := interval_box h
  have e1 := congrArg Prod.fst ends
  have e2 := congrArg Prod.snd ends
  simp only [Leaf.box, boxOf] at e1 e2
  rw [rational_value hp []]
  refine ⟨hc', by rw [← e1, ← e2]; exact Rat.cast_lt.2 order, ?_⟩
  split_ifs at e1 e2 with s
  · left
    push_cast at e1 e2 ⊢
    refine ⟨e1.symm, e2.symm, ?_⟩
    rw [← e1, ← e2, show (c : ℝ) * u + d - (c * l + d) = c * (u - l) by ring, mul_inv]
    field_simp; ring
  · right
    push_cast at e1 e2 ⊢
    refine ⟨e2.symm, e1.symm, ?_⟩
    rw [← e1, ← e2, show (c : ℝ) * l + d - (c * u + d) = -(c * (u - l)) by ring, inv_neg, mul_inv]
    field_simp; ring

/-- On one interval. -/
theorem Share.piece {s : Share} {o : Option (Option Piece × Piece)} (hl : l < u) (h : s.fits w l u o = true)
    (hk : ∀ x : ℝ, (Cell.between l u).has x → k x = Image.outcome (fun p x => p.denote [x]) o x)
    (hf : Probe f) (hs : ∀ t : ℝ, Probe (fun x => f (GraphFibre.square x + t))) : Partition.Piece k f w l u s.law := by
  have hab : (l : ℝ) ≤ u := (Rat.cast_lt.2 hl).le
  -- A rate moves into the density of the draw.
  have weigh : ∀ {r : Option Piece} {q : Piece} {ρ : ℚ}, o = some (r, q) → rate (.between l u) r = some ρ → ∀ {d : D ℝ},
      (∀ k' : ℝ → Option (D ℝ), (∀ x : ℝ, (l : ℝ) < x → x < u → k' x = some (.dirac (q.denote [x]))) → Partition.Piece k' f ((w * ρ : ℚ) : ℝ) l u d) →
      Partition.Piece k f w l u d := fun {r q ρ} ho hr {d} H => by
    subst ho
    cases r with
    | none =>
      cases hr
      have := H k fun x h1 h2 => hk x ⟨h1, h2⟩
      rwa [mul_one] at this
    | some r =>
      refine Partition.weight (ρ : ℝ) hab (fun x h1 h2 => ⟨q.denote [x], ?_⟩) ?_
      · rw [hk x ⟨h1, h2⟩]
        show some (Presentation.scale (r.denote [x]) _) = _
        rw [rate_value hr ⟨h1, h2⟩]
      · have := H (fun x => Partition.unscale (k x)) fun x h1 h2 => by
          show Partition.unscale (k x) = _
          rw [hk x ⟨h1, h2⟩]; rfl
        rwa [Rat.cast_mul] at this
  cases o with
  | none =>
    cases s <;> simp only [Share.fits] at h
    · exact Partition.reject hab fun x h1 h2 => hk x ⟨h1, h2⟩
    all_goals cases h
  | some o =>
    obtain ⟨r, q⟩ := o
    cases s with
    | zero => cases h
    | atom p y =>
      simp only [Share.fits] at h
      split at h
      · rename_i ρ c d hr hq
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨rfl, hy⟩, hp⟩ := h
        refine weigh rfl hr fun k' hk' => Partition.point hab ?_ fun x h1 h2 => ?_
        · rw [rational_value hp []]; push_cast; ring
        · rw [hk' x h1 h2, place_value hq ⟨h1, h2⟩, rational_value hy []]; simp
      · cases h
    | slab p v =>
      simp only [Share.fits] at h
      split at h
      · rename_i ρ c d hr hq
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨hv, hp⟩ := h
        obtain ⟨hc, order, image⟩ := onto_ends (w := w * ρ) hl hv hp
        exact weigh rfl hr fun k' hk' => Partition.affine (c : ℝ) d hf hab hc order.le image fun x h1 h2 => by
          rw [hk' x h1 h2, place_value hq ⟨h1, h2⟩]
      · cases h
    | square p v s c d =>
      simp only [Share.fits] at h
      split at h
      · rename_i ρ c' d' hr hc hd
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨hv, hp⟩, hq⟩, closed⟩ := h
        obtain ⟨hc0, order, image⟩ := onto_ends (w := w * ρ) hl hv hp
        split at hq
        · rename_i a b ha hb
          have e := of_decide_eq_true hq
          subst e
          exact weigh rfl hr fun k' hk' => Partition.affine_square (c' : ℝ) d' hs hab hc0 order.le image fun x h1 h2 => by
            rw [hk' x h1 h2, Piece.on_value [x] 0 (c := .between l u) ⟨h1, h2⟩ ha, ← RealTerm.poly_value [x] _ hb]
            show some (Presentation.dirac ((c.denote [x] * x + d.denote [x]) ^ 2 + s.denote [x])) = _
            obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.1 closed
            rw [rational_value hc, rational_value hd, rational_value hs', ← rational_value hs' []]
        · cases hq
      · cases h

/-- The parts of a law that follow each other on the line. -/
def laws : List Share → D ℝ
  | [] => .zero
  | [s] => s.law
  | s :: t :: ss => .add s.law (laws (t :: ss))

/-- The program has these parts on the intervals from `l` that end at the numbers `us`. -/
def Image.fits (e : Image Piece) (w l : ℚ) : List ℚ → List Share → Bool
  | [u], [s] => decide (l < u) && (match e.on (.between l u) with | some o => s.fits w l u o | none => false)
  | u :: v :: us, s :: t :: ss => decide (l < u) && (match e.on (.between l u) with | some o => s.fits w l u o | none => false) &&
    e.fits w u (v :: us) (t :: ss)
  | _, _ => false

abbrev pieceAt (p : Piece) (x : ℝ) : ℝ := p.denote [x]

theorem Image.pieces (e : Image Piece) (hf : Probe f) (hs : ∀ t : ℝ, Probe (fun x => f (GraphFibre.square x + t))) : ∀ (us : List ℚ) (ss : List Share) (l : ℚ),
    e.fits w l us ss = true → l < (us.getLast?.getD l) ∧ Partition.Piece (e.run pieceAt) f w l (us.getLast?.getD l : ℚ) (laws ss)
  | [], ss, _, h => by cases ss <;> cases h
  | [u], ss, l, h => by
    match ss with
    | [s] =>
      simp only [Image.fits, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hl, h⟩ := h
      split at h
      · rename_i o ho
        exact ⟨hl, Share.piece hl h (fun x hx => Image.on_run _ hx ho) hf hs⟩
      · cases h
    | [] => cases h
    | _ :: _ :: _ => cases h
  | u :: v :: us, ss, l, h => by
    match ss with
    | s :: t :: ss =>
      simp only [Image.fits, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hl, h⟩, hr⟩ := h
      obtain ⟨hu, rest⟩ := Image.pieces e hf hs (v :: us) (t :: ss) u hr
      have last : ∀ m : ℚ, ((u :: v :: us).getLast?.getD m) = ((v :: us).getLast?.getD u) := fun m => by
        rw [List.getLast?_cons_cons]
        cases h : (v :: us).getLast? with
        | none => simp at h
        | some _ => rfl
      rw [last]
      refine ⟨hl.trans hu, Partition.join (u : ℝ) ?_ rest⟩
      split at h
      · rename_i o ho
        exact Share.piece hl h (fun x hx => Image.on_run _ hx ho) hf hs
      · cases h
    | [] => cases h
    | [_] => cases h

/-- The mass and the first moment of a part. -/
def Share.mass : Share → Term
  | .zero => .zero
  | .atom p _ | .slab p _ | .square p _ _ _ _ => p
def Share.moment : Share → Term
  | .zero => .zero
  | .atom p y => .mul p y
  | .slab p r => .mul p (.div (.add r.1 r.2) (.nat 2))
  | .square p r s _ _ => .mul p (.add (.div (.add (.add (.mul r.1 r.1) (.mul r.1 r.2)) (.mul r.2 r.2)) (.nat 3)) s)
/-- The ranges of the parts are in order. -/
def Share.proper : Share → Bool
  | .zero | .atom _ _ => true
  | .slab _ r | .square _ r _ _ _ => Spline.ascends r
def sum (g : Share → Term) : List Share → Term
  | [] => .zero
  | [s] => g s
  | s :: t :: ss => .add (g s) (sum g (t :: ss))

theorem Share.integrate_mass : ∀ s : Share, s.proper = true → integrate s.law (fun _ => some 1) = some (s.mass.denote [])
  | .zero, _ => rfl
  | .atom p y, _ => by
    show Value.mul (some _) (some 1) = _
    simp [Value.mul, mass]
  | .slab p r, h => Partition.slab_mass _ _ _ (Spline.ascending h)
  | .square p r s _ _, h => Partition.squared_mass _ _ _ _ (Spline.ascending h)
theorem Share.integrate_moment : ∀ s : Share, s.proper = true → integrate s.law (fun x => some x) = some (s.moment.denote [])
  | .zero, _ => rfl
  | .atom p y, _ => rfl
  | .slab p r, h => (Partition.slab_moment _ _ _ (Spline.ascending h)).trans (congrArg some (by simp only [moment, Term.denote, boxOf]; norm_num))
  | .square p r s _ _, h => (Partition.squared_moment _ _ _ _ (Spline.ascending h)).trans (congrArg some (by simp only [moment, Term.denote, boxOf]; norm_num))

theorem integrate_laws {g : Share → Term} {t : ℝ → ℝ} (h : ∀ s : Share, s.proper = true → integrate s.law (fun x => some (t x)) = some ((g s).denote [])) :
    ∀ ss : List Share, ss.all Share.proper = true → integrate (laws ss) (fun x => some (t x)) = some ((sum g ss).denote [])
  | [], _ => rfl
  | [s], hs => h s (by simpa using hs)
  | s :: r :: ss, hs => by
    rw [List.all_cons, Bool.and_eq_true] at hs
    rw [laws, integrate, h s hs.1, integrate_laws h (r :: ss) hs.2]; rfl

/-- The law of a program that tests a draw, with the evidence `z`. The program is
divided at the numbers `cs`, and `ss` are its parts between them. -/
def Image.shows (e : Image Piece) (r : Range) (z : Term) (cs : List ℚ) (ss : List Share) : Bool :=
  match interval r, rational z, cs with
  | some (a, b), some z, c :: cs => decide (0 < z) && decide (c = a) && decide (cs.getLast? = some b) && ss.all Share.proper &&
    (sum Share.mass ss).same .one && e.fits (z⁻¹ * (b - a)⁻¹) a cs ss
  | _, _, _ => false

theorem Image.shows_spec {e : Image Piece} {r : Range} {z : Term} {cs : List ℚ} {ss : List Share} (h : e.shows r z cs ss = true) :
    0 < z.denote [] ∧ r.1.denote [] < r.2.denote [] ∧ integrate (laws ss) (fun _ => some 1) = some 1 ∧ ss.all Share.proper = true ∧
    ∀ f, Probe f → (∀ s : ℝ, Probe (fun x => f (GraphFibre.square x + s))) →
      Partition.Piece (e.run pieceAt) f ((z.denote [])⁻¹ * (r.2.denote [] - r.1.denote [])⁻¹) (r.1.denote []) (r.2.denote []) (laws ss) := by
  unfold Image.shows at h
  split at h
  · rename_i a b z' c cs hr hz
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨positive, rfl⟩, last⟩, proper⟩, one⟩, fits⟩ := h
    obtain ⟨order, ends⟩ := interval_box hr
    have e1 : (c : ℝ) = r.1.denote [] := congrArg Prod.fst ends
    have e2 : (b : ℝ) = r.2.denote [] := congrArg Prod.snd ends
    rw [← e1, ← e2, rational_value hz []]
    refine ⟨Rat.cast_pos.2 positive, Rat.cast_lt.2 order, ?_, proper, fun f hf hs => ?_⟩
    · rw [integrate_laws (t := fun _ => 1) Share.integrate_mass ss proper, RealTerm.equal [] _ _ one]; rfl
    · have := (Image.pieces e hf hs cs ss c fits).2
      rw [last] at this
      push_cast at this
      exact this
  · cases h

/-- The program with its draw. -/
def Image.law (e : Image Piece) (r : Range) : Option (D ℝ) :=
  GraphFibre.realBindValue (Convolution.law (pdf (r.1.denote []) (r.2.denote []))) (some (e.run pieceAt))

section
variable (e : Image Piece) (r : Range) (z : Term) (cs : List ℚ) (ss : List Share)

theorem Image.report (h : e.shows r z cs ss = true) : BoundedNormalized (e.law r) (some (laws ss)) := by
  obtain ⟨positive, order, one, _, pieces⟩ := e.shows_spec h
  rw [Image.law, ← Convolution.weight_law (f := fun x => some (pdf (r.1.denote []) (r.2.denote []) x)) fun _ => rfl]
  exact Partition.report _ _ _ positive order (fun _ => rfl) (e.total _) pieces one

theorem Image.mean (v : Term) (h : (e.shows r z cs ss && (sum Share.moment ss).same v) = true) :
    ConditionalMean (e.law r) (fun x => x) (v.denote []) := by
  rw [Bool.and_eq_true] at h
  obtain ⟨positive, order, one, proper, pieces⟩ := e.shows_spec h.1
  rw [Image.law, ← Convolution.weight_law (f := fun x => some (pdf (r.1.denote []) (r.2.denote []) x)) fun _ => rfl]
  exact Partition.report_mean _ _ _ _ positive order (fun _ => rfl) (e.total _) pieces one
    ((integrate_laws (t := fun x => x) Share.integrate_moment ss proper).trans (congrArg some (RealTerm.equal [] _ _ h.2)))
end

/-! A point that is marked as a success. -/

def marked (p : Piece) (r : Range) : Option (D (D ℝ)) :=
  bindValue (Convolution.law (pdf (r.1.denote []) (r.2.denote []))) (some fun x => some (.dirac (.dirac (p.denote [x]))))

section
variable (p : Piece) (r : Range) (cs : List ℚ) (ss : List Share)

theorem marked_report (h : (Image.point p).shows r .one cs ss = true) :
    MarkedBoundedNormalized (marked p r) (withFailure (some (laws ss)) 0) :=
  Partition.checked_real (fun _ => ⟨_, rfl⟩) (Image.report (.point p) r .one cs ss h)
theorem marked_mean (v : Term) (h : ((Image.point p).shows r .one cs ss && (sum Share.moment ss).same v) = true) :
    ConditionalMean (bindValue (marked p r) (some some)) (fun x => x) (v.denote []) :=
  Partition.checked_real_mean (fun _ => ⟨_, rfl⟩) (Image.mean (.point p) r .one cs ss v h)
end

/-! Points whose coordinates are truth values and integers. On an interval they
are constant, so that such a program has a finite law. -/

/-- An integer that rounds expressions in the draw. -/
inductive Whole where
  | number (n : ℤ)
  | floor (t : Term)
  | ceil (t : Term)
  | add (a b : Whole)
  | mul (a b : Whole)

def Whole.value (x : ℝ) : Whole → ℤ
  | number n => n
  | floor t => ⌊t.denote [x]⌋
  | ceil t => ⌈t.denote [x]⌉
  | add a b => a.value x + b.value x
  | mul a b => a.value x * b.value x

/-- The integer on an interval where a rounded expression does not cross one. -/
def Whole.on (l u : ℚ) : Whole → Option ℤ
  | number n => some n
  | floor t => (t.poly.bind (RealTerm.affine 0)).bind fun (c, d) =>
    let n := (c * ((l + u) / 2) + d).floor
    if (Cell.between l u).nonneg c (d - n) && (Cell.between l u).pos (-c) (n + 1 - d) then some n else none
  | ceil t => (t.poly.bind (RealTerm.affine 0)).bind fun (c, d) =>
    let n := (c * ((l + u) / 2) + d).ceil
    if (Cell.between l u).pos c (d - (n - 1)) && (Cell.between l u).nonneg (-c) (n - d) then some n else none
  | add a b => (a.on l u).bind fun m => (b.on l u).map (m + ·)
  | mul a b => (a.on l u).bind fun m => (b.on l u).map (m * ·)

theorem Whole.on_value {x : ℝ} (hx : (Cell.between l u).has x) : ∀ {a : Whole} {n : ℤ}, a.on l u = some n → a.value x = n
  | number _, _, h => by cases h; rfl
  | floor t, m, h => by
    obtain ⟨⟨c, d⟩, ht, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨p, hp, ha⟩ := Option.bind_eq_some_iff.1 ht
    have e : t.denote [x] = c * x + d := (RealTerm.poly_value [x] t hp).trans (RealTerm.affine_value [x] 0 ha)
    dsimp only at h
    split_ifs at h with hn
    cases h
    rw [Bool.and_eq_true] at hn
    have h1 := Cell.nonneg_value hn.1 hx
    have h2 := Cell.pos_value hn.2 hx
    push_cast at h1 h2
    exact Int.floor_eq_iff.2 ⟨by rw [e]; linarith, by rw [e]; linarith⟩
  | ceil t, m, h => by
    obtain ⟨⟨c, d⟩, ht, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨p, hp, ha⟩ := Option.bind_eq_some_iff.1 ht
    have e : t.denote [x] = c * x + d := (RealTerm.poly_value [x] t hp).trans (RealTerm.affine_value [x] 0 ha)
    dsimp only at h
    split_ifs at h with hn
    cases h
    rw [Bool.and_eq_true] at hn
    have h1 := Cell.pos_value hn.1 hx
    have h2 := Cell.nonneg_value hn.2 hx
    push_cast at h1 h2
    exact Int.ceil_eq_iff.2 ⟨by rw [e]; linarith, by rw [e]; linarith⟩
  | add a b, _, h => by
    obtain ⟨m, hm, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.1 h
    show a.value x + b.value x = _
    rw [on_value hx hm, on_value hx hn]
  | mul a b, _, h => by
    obtain ⟨m, hm, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.1 h
    show a.value x * b.value x = _
    rw [on_value hx hm, on_value hx hn]

inductive Digit where
  | bit (c : Cond)
  | whole (n : Whole)

/-- A truth value, or an integer. -/
def Digit.read (x : ℝ) : Digit → Bool × ℤ
  | bit c => (c.holds [x], 0)
  | whole n => (false, n.value x)
def Digit.on (l u : ℚ) : Digit → Option (Bool × ℤ)
  | bit c => (c.on 0 (.between l u)).map (·, 0)
  | whole n => (n.on l u).map (false, ·)

theorem Digit.on_read {x : ℝ} (hx : (Cell.between l u).has x) {a : Digit} {v : Bool × ℤ} (h : a.on l u = some v) : a.read x = v := by
  cases a with
  | bit c => obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h; exact congrArg (·, 0) (Cond.on_value [x] 0 hx hb)
  | whole n => obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h; exact congrArg (false, ·) (Whole.on_value hx hb)

/-- The coordinates of a point, and those of its value. -/
def readings (ds : List Digit) (x : ℝ) : List (Bool × ℤ) := ds.map (·.read x)
def readingAt : List (Bool × ℤ) → ℕ → Bool × ℤ
  | [], _ => (false, 0)
  | v :: _, 0 => v
  | _ :: vs, i+1 => readingAt vs i
def digits (l u : ℚ) : List Digit → Option (List (Bool × ℤ))
  | [] => some []
  | d :: ds => (d.on l u).bind fun v => (digits l u ds).map (v :: ·)

theorem digits_value {x : ℝ} (hx : (Cell.between l u).has x) : ∀ {ds : List Digit} {vs}, digits l u ds = some vs → readings ds x = vs
  | [], _, h => by cases h; rfl
  | d :: ds, _, h => by
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨vs, hs, rfl⟩ := Option.map_eq_some_iff.1 h
    exact congrArg₂ List.cons (Digit.on_read hx hv) (digits_value hx hs)

/-! Programs with a finite law. -/

section
variable {π σ α : Type} {value : π → ℝ → α} {shown : σ → α} {agree : ℚ → ℚ → π → σ → Bool} {f : α → ℝ}

/-- What an interval contributes to a finite law: nothing, or a point with a mass. -/
def entry (shown : σ → α) : Option (Term × σ) → D α
  | none => .zero
  | some (p, s) => .scale (p.denote []) (.dirac (shown s))
def outputs (shown : σ → α) : List (Option (Term × σ)) → Option (D α)
  | [] => zeroValue
  | none :: es => outputs shown es
  | some (p, s) :: es => addValue (scaleValue (some (p.denote [])) (diracValue (some (shown s)))) (outputs shown es)

def fitsEntry (agree : ℚ → ℚ → π → σ → Bool) (w l u : ℚ) : Option (Option Piece × π) → Option (Term × σ) → Bool
  | none, none => true
  | some (r, q), some (p, s) => match rate (.between l u) r with
    | some ρ => decide (rational p = some (w * ρ * (u - l))) && agree l u q s
    | none => false
  | _, _ => false

def Image.divides (agree : ℚ → ℚ → π → σ → Bool) (e : Image π) (w l : ℚ) : List ℚ → List (Option (Term × σ)) → Bool
  | [], [] => true
  | u :: us, s :: ss => decide (l < u) && (match e.on (.between l u) with | some o => fitsEntry agree w l u o s | none => false) && e.divides agree w u us ss
  | _, _ => false

theorem entry_piece (sound : ∀ {l u : ℚ} {p s}, agree l u p s = true → ∀ {x : ℝ}, (Cell.between l u).has x → value p x = shown s) {l u w : ℚ}
    {k : ℝ → Option (D α)} {o : Option (Option Piece × π)} {s : Option (Term × σ)} (hl : l < u) (h : fitsEntry agree w l u o s = true)
    (hk : ∀ x : ℝ, (Cell.between l u).has x → k x = Image.outcome value o x) : Partition.Piece k f w l u (entry shown s) := by
  have hab : (l : ℝ) ≤ u := (Rat.cast_lt.2 hl).le
  cases o with
  | none =>
    cases s with
    | none => exact Partition.reject hab fun x h1 h2 => hk x ⟨h1, h2⟩
    | some s => cases h
  | some o =>
    obtain ⟨r, q⟩ := o
    cases s with
    | none => cases h
    | some s =>
      obtain ⟨p, s⟩ := s
      simp only [fitsEntry] at h
      split at h
      · rename_i ρ hr
        rw [Bool.and_eq_true, decide_eq_true_eq] at h
        have mass : p.denote [] = ((w * ρ : ℚ) : ℝ) * (u - l) := by rw [rational_value h.1 []]; push_cast; ring
        cases r with
        | none =>
          cases hr
          rw [mul_one] at mass
          exact Partition.point hab mass fun x h1 h2 => (hk x ⟨h1, h2⟩).trans (congrArg (fun y => some (Presentation.dirac y)) (sound h.2 ⟨h1, h2⟩))
        | some r =>
          refine Partition.weight (ρ : ℝ) hab (fun x h1 h2 => ⟨value q x, ?_⟩) ?_
          · rw [hk x ⟨h1, h2⟩]
            show some (Presentation.scale (r.denote [x]) _) = _
            rw [rate_value hr ⟨h1, h2⟩]
          · rw [← Rat.cast_mul]
            exact Partition.point hab mass fun x h1 h2 => by
              show Partition.unscale (k x) = _
              rw [hk x ⟨h1, h2⟩]
              exact congrArg (fun y => some (Presentation.dirac y)) (sound h.2 ⟨h1, h2⟩)
      · cases h

/-- A test of the program is an integral over the range of the draw. -/
theorem draw_tests {a b : ℝ} (hab : a < b) {k : ℝ → Option (D α)} (hk : Total k) (hi : IntervalIntegrable (Partition.test k f) volume a b) :
    (bindValue (Convolution.law (pdf a b)) (some k)).bind (fun d => integrate d (fun x => some (f x))) = some ((b - a)⁻¹ * ∫ x in a..b, Partition.test k f x) := by
  rw [← pairing hab.le, ← Convolution.partial_of_integrable (Partition.pdf_int hab.le hi)]
  change partialIntegral volume (fun x => integrate ((scaleValue (some (pdf a b x)) (k x)).getD .invalid) (fun y => some (f y))) = _
  apply congrArg (partialIntegral volume)
  funext x
  unfold Partition.test
  rcases hk x with h | ⟨y, h⟩ | ⟨r, y, h⟩ <;> rw [h] <;> rfl

/-- The integral over the intervals behind `l`, and that of the finite law. -/
theorem outputs_pieces (sound : ∀ {l u : ℚ} {p s}, agree l u p s = true → ∀ {x : ℝ}, (Cell.between l u).has x → value p x = shown s) (e : Image π) (f : α → ℝ)
    {w : ℚ} : ∀ (us : List ℚ) (ss : List (Option (Term × σ))) (l : ℚ), e.divides agree w l us ss = true →
    l ≤ us.getLast?.getD l ∧ IntervalIntegrable (Partition.test (e.run value) f) volume l (us.getLast?.getD l : ℚ) ∧
      (outputs shown ss).bind (fun d => integrate d (fun x => some (f x))) = some (w * ∫ x in (l : ℝ)..(us.getLast?.getD l : ℚ), Partition.test (e.run value) f x)
  | [], ss, l, h => by
    cases ss with
    | nil => exact ⟨le_rfl, IntervalIntegrable.refl, by simp only [List.getLast?_nil, Option.getD_none, intervalIntegral.integral_same, mul_zero]; rfl⟩
    | cons _ _ => cases h
  | u :: us, ss, l, h => by
    cases ss with
    | nil => cases h
    | cons s ss =>
      simp only [Image.divides, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hl, h⟩, hr⟩ := h
      obtain ⟨hu, integrable, rest⟩ := outputs_pieces sound e f us ss u hr
      have last : (u :: us).getLast?.getD l = us.getLast?.getD u := by
        cases us with
        | nil => rfl
        | cons v us =>
          rw [List.getLast?_cons_cons]
          cases h : (v :: us).getLast? with
          | none => simp at h
          | some _ => rfl
      rw [last]
      split at h
      · rename_i o ho
        have piece := entry_piece (f := f) (value := value) (shown := shown) sound hl h (fun x hx => Image.on_run value hx ho)
        refine ⟨hl.le.trans hu, piece.1.trans integrable, ?_⟩
        rw [← intervalIntegral.integral_add_adjacent_intervals piece.1 integrable, mul_add]
        have here := piece.2
        cases s with
        | none =>
          have zero : some (0 : ℝ) = some (w * ∫ x in (l : ℝ)..u, Partition.test (e.run value) f x) := here
          rw [outputs, rest, ← Option.some.inj zero, zero_add]
        | some s =>
          obtain ⟨p, s⟩ := s
          rw [outputs, integrate_addValue, rest]
          exact congrArg (Value.add · _) here
      · cases h

/-- The check of a program with a finite law on the range of its draw. -/
def Image.finite (agree : ℚ → ℚ → π → σ → Bool) (e : Image π) (r : Range) (cs : List ℚ) (ss : List (Option (Term × σ))) : Bool :=
  match interval r, cs with
  | some (a, b), c :: cs => decide (c = a) && decide (cs.getLast? = some b) && e.divides agree (b - a)⁻¹ a cs ss
  | _, _ => false

theorem Image.finite_tests (sound : ∀ {l u : ℚ} {p s}, agree l u p s = true → ∀ {x : ℝ}, (Cell.between l u).has x → value p x = shown s) {e : Image π}
    {r : Range} {cs : List ℚ} {ss : List (Option (Term × σ))} (h : e.finite agree r cs ss = true) :
    TotalEq (bindValue (Convolution.law (pdf (r.1.denote []) (r.2.denote []))) (some (e.run value))) (outputs shown ss) := by
  intro f
  unfold Image.finite at h
  split at h
  · rename_i a b c cs hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, last⟩, h⟩ := h
    obtain ⟨order, ends⟩ := interval_box hr
    have e1 : (c : ℝ) = r.1.denote [] := congrArg Prod.fst ends
    have e2 : (b : ℝ) = r.2.denote [] := congrArg Prod.snd ends
    obtain ⟨_, integrable, value_⟩ := outputs_pieces (agree := agree) sound e f cs ss c h
    rw [last] at integrable value_
    simp only [Option.getD_some] at integrable value_
    rw [value_, ← e1, ← e2]
    exact (draw_tests (Rat.cast_lt.2 order) (e.total value) integrable).trans (congrArg some (by push_cast; rfl))
  · cases h
end

section
open NullRows (Pruning scores markers)
variable {α : Type} (pack : (ℕ → Bool × ℤ) → α)

/-- The point with certain coordinates. -/
def sample (ds : List Digit) (x : ℝ) : α := pack (readingAt (readings ds x))
def sampled (vs : List (Bool × ℤ)) : α := pack (readingAt vs)
def reads (l u : ℚ) (ds : List Digit) (vs : List (Bool × ℤ)) : Bool := decide (digits l u ds = some vs)

theorem reads_sound {l u : ℚ} {ds : List Digit} {vs : List (Bool × ℤ)} (h : reads l u ds vs = true) {x : ℝ} (hx : (Cell.between l u).has x) :
    sample pack ds x = sampled pack vs := congrArg (fun vs => pack (readingAt vs)) (digits_value hx (of_decide_eq_true h))

/-- The same with a mark, where a failure has no point. -/
def mark : Option (List Digit) → ℝ → D α
  | none, _ => .zero
  | some ds, x => .dirac (sample pack ds x)
def markSampled : Option (List (Bool × ℤ)) → D α
  | none => .zero
  | some vs => .dirac (sampled pack vs)
def markReads (l u : ℚ) : Option (List Digit) → Option (List (Bool × ℤ)) → Bool
  | none, none => true
  | some ds, some vs => reads l u ds vs
  | _, _ => false

theorem mark_sound {l u : ℚ} : ∀ {ds : Option (List Digit)} {vs}, markReads l u ds vs = true → ∀ {x : ℝ}, (Cell.between l u).has x →
    mark pack ds x = markSampled pack vs
  | none, none, _, _, _ => rfl
  | some _, some _, h, _, hx => congrArg _ (reads_sound pack h hx)
  | none, some _, h, _, _ => by cases h
  | some _, none, h, _, _ => by cases h

variable {q : ℝ → Option ℝ}

/-- The program as a finite law, for tests of its points. The law is `out`, as a
program that adds its points one after the other. -/
def Image.prune (e : Image (List Digit)) (r : Range) (cs : List ℚ) (ss : List (Option (Term × List (Bool × ℤ)))) (h : e.finite reads r cs ss = true)
    (hq : ∀ x, q x = some (pdf (r.1.denote []) (r.2.denote []) x)) {k : ℝ → Option (D α)} (hk : ∀ x, k x = e.run (sample pack) x)
    {out : Option (D α)} (ho : out = outputs (sampled pack) ss) : Pruning (scores (α := α)) where
  input := bindValue (weightValue (some q) lebesgueValue) (some k)
  output := out
  tests := by
    rintro _ ⟨f, rfl⟩
    rw [Convolution.weight_law hq, funext hk, ho]
    exact Image.finite_tests (agree := reads) (value := sample pack) (shown := sampled pack) (reads_sound pack) h f

private theorem mark_test (t : D α → Option ℝ) (ht : markers t) (e : Image (Option (List Digit))) (x : ℝ) :
    (e.run (mark pack) x).bind (fun d => integrate d t) = (e.run (mark pack) x).bind fun d => integrate d fun y => some ((t y).getD 0) := by
  have total : ∀ p, t (mark pack p x) = some ((t (mark pack p x)).getD 0) := fun p => by
    rcases ht with ⟨f, rfl⟩ | ⟨f, rfl⟩
    · rfl
    · cases p <;> rfl
  induction e with
  | reject => rfl
  | point p => exact total p
  | weighted r p => exact congrArg (Value.mul (some (r.denote [x]))) (total p)
  | choose c a b iha ihb =>
    show ((if c.holds [x] = true then a.run (mark pack) x else b.run (mark pack) x).bind _) = _
    show _ = ((if c.holds [x] = true then a.run (mark pack) x else b.run (mark pack) x).bind _)
    split_ifs
    · exact iha
    · exact ihb

private theorem outputs_test (t : D α → Option ℝ) (ht : markers t) : ∀ ss : List (Option (Term × Option (List (Bool × ℤ)))),
    (outputs (markSampled pack) ss).bind (fun d => integrate d t) = (outputs (markSampled pack) ss).bind fun d => integrate d fun y => some ((t y).getD 0)
  | [] => rfl
  | none :: ss => outputs_test t ht ss
  | some (p, s) :: ss => by
    have total : t (markSampled pack s) = some ((t (markSampled pack s)).getD 0) := by
      rcases ht with ⟨f, rfl⟩ | ⟨f, rfl⟩
      · rfl
      · cases s <;> rfl
    rw [outputs, integrate_addValue, integrate_addValue, outputs_test t ht ss]
    exact congrArg (Value.add · _) (congrArg (Value.mul (some (p.denote []))) total)

/-- The same with marks, for tests of the values behind them as well. -/
def Image.pruneMarks (e : Image (Option (List Digit))) (r : Range) (cs : List ℚ) (ss : List (Option (Term × Option (List (Bool × ℤ)))))
    (h : e.finite markReads r cs ss = true) (hq : ∀ x, q x = some (pdf (r.1.denote []) (r.2.denote []) x)) {k : ℝ → Option (D (D α))}
    (hk : ∀ x, k x = e.run (mark pack) x) {out : Option (D (D α))} (ho : out = outputs (markSampled pack) ss) : Pruning (markers (α := α)) where
  input := bindValue (weightValue (some q) lebesgueValue) (some k)
  output := out
  tests t ht := by
    show (bindValue _ _).bind (fun d => integrate d t) = _
    rw [Convolution.weight_law hq, funext hk, ho]
    refine Eq.trans ?_ ((Image.finite_tests (agree := markReads) (value := mark pack) (shown := markSampled pack) (mark_sound pack) h fun y => (t y).getD 0).trans (outputs_test pack t ht ss).symm)
    rw [MixtureObservation.bind_test, MixtureObservation.bind_test]
    simp only [mark_test pack t ht]
end

#qsym_check_axioms Image.report
#qsym_check_axioms Image.mean
#qsym_check_axioms marked_report
#qsym_check_axioms marked_mean
#qsym_check_axioms Image.prune
#qsym_check_axioms Image.pruneMarks
end QSym.Distribution.Uniform.Cuts

namespace QSym.Distribution.NullRows

/-! A normalized sample can leave scales by one, and a failure without weight. -/
section
variable {β : Type} {a b : Option (D (D β))} {w : Option ℝ}

theorem Agree.exact (h : a = b) : Agree markers a b := fun _ _ => h ▸ rfl
theorem Agree.whole (hw : w = some 1) (h : Agree markers a b) : Agree markers (scaleValue w a) b := fun f hf => by
  subst hw
  show (scaleValue (some 1) a).bind (fun d => integrate d f) = _
  rw [integrate_scaleValue, Value.mul_one_left]; exact h f hf
theorem Agree.silent (hw : w = some 0) (h : Agree markers a b) : Agree markers (addValue a (scaleValue w (diracValue zeroValue))) b := fun f hf => by
  subst hw
  have none : (scaleValue (some 0) (some (.dirac (.zero : D β)))).bind (fun d => integrate d f) = some 0 := by
    rcases hf with ⟨g, rfl⟩ | ⟨g, rfl⟩ <;> exact congrArg some (zero_mul _)
  show (addValue a (scaleValue (some 0) (some (.dirac .zero)))).bind (fun d => integrate d f) = _
  rw [integrate_addValue, none, Value.add_zero_right]; exact h f hf
end

theorem Agree.normalized {a b : Option (D (D ℝ))} {c : Option (D (D ℝ))} (h : Agree markers a b) (hb : MarkedBoundedNormalized b c) :
    MarkedBoundedNormalized a c := by
  obtain ⟨z, hz, hm, ht⟩ := hb
  exact ⟨z, hz, h.total.mass.trans hm, fun f hf hc => (scale_tests _ h.total f).trans (ht f hf hc)⟩

#qsym_check_axioms Agree.silent
#qsym_check_axioms Agree.normalized
end QSym.Distribution.NullRows

namespace QSym.Known
/-- One of two programs. -/
theorem selected {α : Type} {p : Option Bool} {x y u v : Option α} {b : Bool} (hp : p = some b) (hx : x = u) (hy : y = v) :
    Binding.conditionalValue p x y = if b = true then u else v := by
  subst hp hx hy; cases b <;> rfl
end QSym.Known
