import QSym.CellTree
import QSym.DensityLaw

/-!
Reports on programs whose integrals are found by antiderivatives. The numbers
that are results are cut into cells. On each of them the integrals of all
leaves are added up, and compared with the density that is shown.
-/
noncomputable section
namespace QSym.Distribution.Cells
open MeasureTheory Set RealTerm
open Range (Between)
open Cylinder

/-! Sums of integrals. -/

/-- The functions are not negative by their forms. -/
def nonnegative (ds : List (ℕ × Piece)) : Bool := ds.all fun d => d.2.sure []

/-- The sum of integrals over some variables, one tree for each. -/
def values (hs : List Fact) : List (ℕ × Piece) → List Tree → Option Term
  | [], [] => some .zero
  | d :: ds, T :: Ts => (T.value d.2 d.1 hs none none).bind fun u => (values hs ds Ts).map u.plus
  | _, _ => none

theorem nonnegative_spec {ds : List (ℕ × Piece)} (n : nonnegative ds = true) : ∀ d ∈ ds, ∀ xs, 0 ≤ d.2.denote xs :=
  fun d hd _ => Piece.sure_spec (List.all_eq_true.1 n d hd) fun _ h => absurd h List.not_mem_nil

theorem values_spec {hs : List Fact} {us : List ℝ} (h : ∀ f ∈ hs, Fact.holds us f) : ∀ {ds : List (ℕ × Piece)} {Ts : List Tree} {v : Term}, (∀ d ∈ ds, ∀ xs, 0 ≤ d.2.denote xs) →
    values hs ds Ts = some v → summed ds us = v.denote us ∧ ∀ d ∈ ds, Good d.1 d.2.denote us
  | [], [], v, _, e => by cases e; exact ⟨rfl, fun _ h => absurd h List.not_mem_nil⟩
  | d :: ds, T :: Ts, v, n, e => by
    obtain ⟨u, hu, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨u', hu', rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨g, i⟩ := Tree.total (n d (List.mem_cons_self ..)) hu h
    obtain ⟨j, k⟩ := values_spec h (ds := ds) (fun c hc => n c (List.mem_cons_of_mem _ hc)) hu'
    refine ⟨?_, fun c hc => ?_⟩
    · show over d.1 d.2.denote us + summed ds us = _
      rw [i, j, Term.plus_value]
    · rcases List.mem_cons.1 hc with rfl | hc
      · exact g
      · exact k c hc

/-- Facts about numbers that can be used everywhere. -/
def known (ns : List Note) : List Fact := (noted ns []).getD []

theorem known_holds (ns : List Note) : ∀ f ∈ known ns, Fact.holds [] f := by
  unfold known
  cases h : noted ns [] with
  | none => exact fun _ h => absurd h List.not_mem_nil
  | some hs => exact noted_spec h fun _ h => absurd h List.not_mem_nil

/-- Such a sum with a factor, where no variable is left. -/
def weighs (hs : List Fact) (c : Term) (ds : List (ℕ × Piece)) (Ts : List Tree) (N : Option Names) (b : Term) : Bool :=
  nonnegative ds && match values hs ds Ts with
    | some v => (c.times v).agrees hs N b
    | none => false

theorem weighs_spec {hs : List Fact} (k : ∀ f ∈ hs, Fact.holds [] f) {c : Term} {ds : List (ℕ × Piece)} {Ts : List Tree} {N : Option Names} {b : Term} (h : weighs hs c ds Ts N b = true) :
    c.denote [] * summed ds [] = b.denote [] ∧ ∀ d ∈ ds, Good d.1 d.2.denote [] := by
  obtain ⟨n, h⟩ := Bool.and_eq_true_iff.1 h
  split at h
  · rename_i v hv
    obtain ⟨e, g⟩ := values_spec k (nonnegative_spec n) hv
    have a := Term.agrees_value k h
    rw [Term.times_value] at a
    exact ⟨by rw [e, a], g⟩
  · cases h

/-! The density on every cell. -/

/-- How the line is cut, with the integrals on each part. -/
inductive Grid where
  | cell (ns : List Note) (Ts : List Tree) (p : Way) (N : Option Names)
  | cut (e : Term) (a b : Grid)

/-- The integrals with a factor are this function almost everywhere in a range. -/
def Grid.shows (c : Term) (ds : List (ℕ × Piece)) (y : Piece) : Grid → List Fact → Option Term → Option Term → Bool
  | .cell ns Ts p N, hs, lo, hi => match noted ns (within lo hi ++ hs.map Fact.up) with
    | some hs => match values hs ds Ts, y.along hs p with
      | some v, some u => (c.times v).agrees hs N u
      | _, _ => false
    | none => false
  | .cut e a b, hs, lo, hi => ordered hs lo (some e) && ordered hs (some e) hi && a.shows c ds y hs lo (some e) && b.shows c ds y hs (some e) hi

theorem Grid.shows_spec {c : Term} (hc : c.reads (fun _ => false) = true) {ds : List (ℕ × Piece)} (n : nonnegative ds = true) {y : Piece} : ∀ {G : Grid} {hs : List Fact} {lo hi : Option Term},
    G.shows c ds y hs lo hi = true → (∀ f ∈ hs, Fact.holds [] f) → ∀ᵐ z, z ∈ Between (lo.map (Term.denote [])) (hi.map (Term.denote [])) → c.denote [] * summed ds [z] = y.denote [z]
  | .cell ns Ts p N, hs, lo, hi, h, k => .of_forall fun z hz => by
    unfold shows at h
    split at h
    · rename_i hs hn
      have fs := noted_spec hn (inside_holds k hz)
      split at h
      · rename_i v u hv hu
        have a := Term.agrees_value fs h
        rw [Term.times_value, ← Piece.along_value fs hu, ← (values_spec fs (nonnegative_spec n) hv).1] at a
        rw [← a, Term.reads_value (ok := fun _ => false) (us := [z]) (vs := []) (fun _ h => by cases h) c hc]
      · cases h
    · cases h
  | .cut e a b, hs, lo, hi, h, k => by
    unfold shows at h
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
    have away : ∀ᵐ x : ℝ, x ≠ e.denote [] := by simp [ae_iff, measure_singleton]
    filter_upwards [shows_spec hc n h.1.2 k, shows_spec hc n h.2 k, away] with x h1 h2 hx hm
    rcases lt_or_gt_of_ne hx with l | l
    · exact h1 ⟨hm.1, fun b hb => by cases hb; exact l⟩
    · exact h2 ⟨fun a ha => by cases ha; exact l, hm.2⟩
#qsym_check_axioms Grid.shows_spec

/-- The density that is shown is that of the integrals. -/
def dense (hs : List Fact) (c : Term) (ds : List (ℕ × Piece)) : Option Piece → Grid → Bool
  | none, _ => ds.isEmpty
  | some y, G => c.reads (fun _ => false) && nonnegative ds && G.shows c ds y hs none none

theorem dense_spec {hs : List Fact} (k : ∀ f ∈ hs, Fact.holds [] f) {c : Term} {ds : List (ℕ × Piece)} {G : Grid} : ∀ {y : Option Piece}, dense hs c ds y G = true → Found c ds y
  | none, h => by
    have : ds = [] := List.isEmpty_iff.1 h
    subst this
    exact .of_forall fun z => by simp [summed, seen]
  | some y, h => by
    unfold dense at h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    refine (Grid.shows_spec h.1.1 h.1.2 h.2 k).mono fun z hz => hz ?_
    rw [show Between ((none : Option Term).map (Term.denote [])) ((none : Option Term).map (Term.denote [])) = univ from Range.between_none]; trivial

/-- The masses of the points. -/
def massive (hs : List Fact) (c : Term) : List (List (ℕ × Piece)) → List (List Tree × Option Names) → List (Term × Term) → Bool
  | [], [], [] => true
  | p :: ps, t :: ts, b :: bs => weighs hs c p t.1 t.2 b.1 && massive hs c ps ts bs
  | _, _, _ => false

theorem massive_spec {hs : List Fact} (k : ∀ f ∈ hs, Fact.holds [] f) {c : Term} : ∀ {ps : List (List (ℕ × Piece))} {ts : List (List Tree × Option Names)} {bs : List (Term × Term)}, massive hs c ps ts bs = true → Weighed c ps bs
  | [], [], [], _ => trivial
  | _ :: _, _ :: _, _ :: _, h => ⟨(weighs_spec k (Bool.and_eq_true_iff.1 h).1).1, massive_spec k (Bool.and_eq_true_iff.1 h).2⟩

/-! All integrals exist. -/

/-- At most as large as a number, in both directions. -/
def _root_.QSym.RealTerm.Term.capped (t : Term) : Bool := t.reads (fun _ => false) || match t with
  | .neg a | .pow a _ => a.capped
  | .add a b | .sub a b | .mul a b => a.capped && b.capped
  | .div a b => a.capped && b.reads fun _ => false
  | .fn .exp a => (Term.neg a).sure [] .least
  | .fn f _ => f.flat
  | _ => false

theorem capped_spec (t : Term) (h : t.capped = true) : ∃ C, ∀ xs, |t.denote xs| ≤ C := by
  have constant : ∀ {t : Term}, t.reads (fun _ => false) = true → ∃ C, ∀ xs, |t.denote xs| ≤ C := fun {t} s =>
    ⟨|t.denote []|, fun xs => by rw [Term.reads_value (ok := fun _ => false) (us := xs) (vs := []) (fun _ h => by cases h) t s]⟩
  induction t with
  | zero | one | nat | int | rat => exact constant rfl
  | atom i => cases h
  | neg a ih =>
    unfold Term.capped at h
    refine (Bool.or_eq_true_iff.1 h).elim constant fun h => ?_
    obtain ⟨C, hC⟩ := ih h; exact ⟨C, fun xs => by show |-a.denote xs| ≤ C; rw [abs_neg]; exact hC xs⟩
  | pow a n ih =>
    unfold Term.capped at h
    refine (Bool.or_eq_true_iff.1 h).elim constant fun h => ?_
    obtain ⟨C, hC⟩ := ih h; exact ⟨C ^ n, fun xs => by show |a.denote xs ^ n| ≤ _; rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hC xs) n⟩
  | inv a _ => unfold Term.capped at h; exact (Bool.or_eq_true_iff.1 h).elim constant fun h => by cases h
  | add a b iha ihb =>
    unfold Term.capped at h
    refine (Bool.or_eq_true_iff.1 h).elim constant fun h => ?_
    obtain ⟨C, hC⟩ := iha (Bool.and_eq_true_iff.1 h).1
    obtain ⟨D, hD⟩ := ihb (Bool.and_eq_true_iff.1 h).2
    exact ⟨C + D, fun xs => (abs_add _ _).trans (add_le_add (hC xs) (hD xs))⟩
  | sub a b iha ihb =>
    unfold Term.capped at h
    refine (Bool.or_eq_true_iff.1 h).elim constant fun h => ?_
    obtain ⟨C, hC⟩ := iha (Bool.and_eq_true_iff.1 h).1
    obtain ⟨D, hD⟩ := ihb (Bool.and_eq_true_iff.1 h).2
    exact ⟨C + D, fun xs => (abs_sub _ _).trans (add_le_add (hC xs) (hD xs))⟩
  | mul a b iha ihb =>
    unfold Term.capped at h
    refine (Bool.or_eq_true_iff.1 h).elim constant fun h => ?_
    obtain ⟨C, hC⟩ := iha (Bool.and_eq_true_iff.1 h).1
    obtain ⟨D, hD⟩ := ihb (Bool.and_eq_true_iff.1 h).2
    exact ⟨C * D, fun xs => by
      show |a.denote xs * b.denote xs| ≤ _
      rw [abs_mul]; exact mul_le_mul (hC xs) (hD xs) (abs_nonneg _) ((abs_nonneg _).trans (hC xs))⟩
  | div a b iha _ =>
    unfold Term.capped at h
    refine (Bool.or_eq_true_iff.1 h).elim constant fun h => ?_
    obtain ⟨C, hC⟩ := iha (Bool.and_eq_true_iff.1 h).1
    exact ⟨C * |b.denote []|⁻¹, fun xs => by
      show |a.denote xs / b.denote xs| ≤ _
      rw [Term.reads_value (ok := fun _ => false) (us := xs) (vs := []) (fun _ h => by cases h) b (Bool.and_eq_true_iff.1 h).2, abs_div, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hC xs) (inv_nonneg.2 (abs_nonneg _))⟩
  | fn f a _ =>
    unfold Term.capped at h
    refine (Bool.or_eq_true_iff.1 h).elim constant fun h => ?_
    by_cases e : f = .exp
    · subst e
      refine ⟨1, fun xs => ?_⟩
      have s := Term.sure_spec (g := .least) (xs := xs) (fun _ h => absurd h List.not_mem_nil) h
      show |Real.exp (a.denote xs)| ≤ 1
      rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.2 (neg_nonneg.1 s)
    · have k : f.flat = true := by cases f <;> first | exact h | exact absurd rfl e
      obtain ⟨C, hC⟩ := Fun.flat_value k
      exact ⟨C, fun xs => hC _⟩

def _root_.QSym.RealTerm.Piece.capped : Piece → Bool
  | .term t => t.capped
  | .mask _ f => f.capped
  | .add f g | .mul f g => f.capped && g.capped

theorem piece_capped : ∀ {w : Piece}, w.capped = true → ∃ C, ∀ xs, |w.denote xs| ≤ C
  | .term t, h => capped_spec t h
  | .mask p f, h => by
    obtain ⟨C, hC⟩ := piece_capped (w := f) h
    refine ⟨C, fun xs => ?_⟩
    show |if p.holds xs = true then f.denote xs else 0| ≤ C
    split
    · exact hC xs
    · rw [abs_zero]; exact (abs_nonneg _).trans (hC xs)
  | .add f g, h => by
    obtain ⟨C, hC⟩ := piece_capped (w := f) (Bool.and_eq_true_iff.1 h).1
    obtain ⟨D, hD⟩ := piece_capped (w := g) (Bool.and_eq_true_iff.1 h).2
    exact ⟨C + D, fun xs => (abs_add _ _).trans (add_le_add (hC xs) (hD xs))⟩
  | .mul f g, h => by
    obtain ⟨C, hC⟩ := piece_capped (w := f) (Bool.and_eq_true_iff.1 h).1
    obtain ⟨D, hD⟩ := piece_capped (w := g) (Bool.and_eq_true_iff.1 h).2
    exact ⟨C * D, fun xs => by
      show |f.denote xs * g.denote xs| ≤ _
      rw [abs_mul]; exact mul_le_mul (hC xs) (hD xs) (abs_nonneg _) ((abs_nonneg _).trans (hC xs))⟩

/-- A tree for the mass of a draw, which is the number `m` whatever was drawn before. -/
structure Drawn where
  ns : List Note
  T : Tree
  m : Term
  N : Option Names

def Drawn.shows (d : Drawn) (w : Piece) : Bool := d.m.reads (fun _ => false) && match noted d.ns [] with
  | some hs => match d.T.value w 1 hs none none with
    | some v => v.agrees hs d.N d.m
    | none => false
  | none => false

theorem Drawn.shows_spec {d : Drawn} {w : Piece} (pos : ∀ xs, 0 ≤ w.denote xs) (h : d.shows w = true) (xs : List ℝ) : Integrable (fun y => w.denote (y :: xs)) ∧ ∫ y, w.denote (y :: xs) = d.m.denote [] := by
  unfold shows at h
  obtain ⟨c, h⟩ := Bool.and_eq_true_iff.1 h
  split at h
  · rename_i hs hn
    have fs : ∀ f ∈ hs, Fact.holds xs f := noted_spec hn fun _ h => absurd h List.not_mem_nil
    split at h
    · rename_i v hv
      obtain ⟨g, i⟩ := Tree.value_spec pos hv (us := xs) fs
      rw [show Between ((none : Option Term).map (Term.denote xs)) ((none : Option Term).map (Term.denote xs)) = univ from Range.between_none] at i
      simp only [over_zero] at i
      refine ⟨integrableOn_univ.1 i.1, ?_⟩
      rw [← setIntegral_univ, i.2, Term.agrees_value fs h]
      exact Term.reads_value (ok := fun _ => false) (fun _ h => by cases h) d.m c
    · cases h
  · cases h

/-- Weights are bounded, and every draw has the same mass whatever was drawn before. The trees for the draws are used up. -/
def _root_.QSym.Distribution.Cylinder.Program.steady : Program → List Drawn → Option (List Drawn)
  | .point _ _, Ts | .void, Ts => some Ts
  | .scale w e, Ts => if w.capped then e.steady Ts else none
  | .choose _ a b, Ts | .add a b, Ts => (a.steady Ts).bind b.steady
  | .draw _ _, [] => none
  | .draw w e, T :: Ts => if T.shows w then e.steady Ts else none

theorem steady_spec : ∀ {e : Program} {Ts Us : List Drawn}, e.Positive → e.steady Ts = some Us →
    (∀ {f : Label → (ℕ → ℝ) → ℝ}, Mild f → e.Fine f) ∧ ∃ K, 0 ≤ K ∧ ∀ xs, ∀ l ∈ e.leaves, Good l.k (l.value one) xs ∧ over l.k (l.value one) xs ≤ K
  | .point v rs, _, _, _, _ => ⟨fun _ => trivial, 1, zero_le_one, fun xs l hl => by
      rw [List.mem_singleton.1 hl]; exact ⟨good_zero _ _, by rw [over_zero]; simp [Leaf.value, weigh, one]⟩⟩
  | .void, _, _, _, _ => ⟨fun _ => trivial, 0, le_rfl, fun _ _ hl => absurd hl List.not_mem_nil⟩
  | .scale w e, Ts, Us, p, h => by
    unfold Program.steady at h
    split_ifs at h with c
    obtain ⟨F, K, hK, k⟩ := steady_spec p.2 h
    obtain ⟨C, hC⟩ := piece_capped c
    refine ⟨fun hf => F hf, C * K, mul_nonneg ((abs_nonneg _).trans (hC [])) hK, fun xs l hl => ?_⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl
    obtain ⟨g, b⟩ := k xs m hm
    refine ⟨?_, ?_⟩
    · show Integrable (fun v : Fin m.k → ℝ => (m.times w).value one (List.ofFn v ++ xs)) volume
      simp_rw [times_value]; exact g.const_mul _
    · show over m.k ((m.times w).value one) xs ≤ _
      rw [over_times]
      exact mul_le_mul ((le_abs_self _).trans (hC xs)) b (integral_nonneg fun v => mul_nonneg (weigh_nonneg p.2 m hm _) zero_le_one) ((abs_nonneg _).trans (hC xs))
  | .choose c a b, Ts, Us, p, h => by
    obtain ⟨Vs, ha, hb⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨Fa, K, hK, ka⟩ := steady_spec p.1 ha
    obtain ⟨Fb, L, hL, kb⟩ := steady_spec p.2 hb
    have w : ∀ (d : Cond) (xs : List ℝ), 0 ≤ (when d).denote xs ∧ (when d).denote xs ≤ 1 := fun d xs => by
      show 0 ≤ (if d.holds xs = true then (1 : ℝ) else 0) ∧ (if d.holds xs = true then (1 : ℝ) else 0) ≤ 1
      split <;> simp
    have part : ∀ {e : Program} {M : ℝ}, e.Positive → (∀ xs, ∀ l ∈ e.leaves, Good l.k (l.value one) xs ∧ over l.k (l.value one) xs ≤ M) → ∀ (d : Cond) (xs : List ℝ), ∀ m ∈ e.leaves,
        Good (m.times (when d)).k ((m.times (when d)).value one) xs ∧ over (m.times (when d)).k ((m.times (when d)).value one) xs ≤ M := fun {e} {M} q k d xs m hm => by
      obtain ⟨g, b⟩ := k xs m hm
      have n : 0 ≤ over m.k (m.value one) xs := integral_nonneg fun v => mul_nonneg (weigh_nonneg q m hm _) zero_le_one
      refine ⟨?_, ?_⟩
      · show Integrable (fun v : Fin m.k → ℝ => (m.times (when d)).value one (List.ofFn v ++ xs)) volume
        simp_rw [times_value]; exact g.const_mul _
      · show over m.k ((m.times (when d)).value one) xs ≤ _
        rw [over_times]; exact (mul_le_of_le_one_left n (w d xs).2).trans b
    refine ⟨fun hf => ⟨Fa hf, Fb hf⟩, max K L, hK.trans (le_max_left _ _), fun xs l hl => ?_⟩
    rcases List.mem_append.1 hl with hl | hl <;> obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl
    · exact ⟨(part p.1 ka _ xs m hm).1, (part p.1 ka _ xs m hm).2.trans (le_max_left _ _)⟩
    · exact ⟨(part p.2 kb _ xs m hm).1, (part p.2 kb _ xs m hm).2.trans (le_max_right _ _)⟩
  | .add a b, Ts, Us, p, h => by
    obtain ⟨Vs, ha, hb⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨Fa, K, hK, ka⟩ := steady_spec p.1 ha
    obtain ⟨Fb, L, hL, kb⟩ := steady_spec p.2 hb
    refine ⟨fun hf => ⟨Fa hf, Fb hf⟩, max K L, hK.trans (le_max_left _ _), fun xs l hl => ?_⟩
    rcases List.mem_append.1 hl with hl | hl
    · exact ⟨(ka xs l hl).1, (ka xs l hl).2.trans (le_max_left _ _)⟩
    · exact ⟨(kb xs l hl).1, (kb xs l hl).2.trans (le_max_right _ _)⟩
  | .draw w e, [], Us, _, h => by cases h
  | .draw w e, T :: Ts, Us, p, h => by
    unfold Program.steady at h
    split_ifs at h with c
    obtain ⟨F, K, hK, k⟩ := steady_spec p.2 h
    have mass := Drawn.shows_spec p.1 c
    have good : ∀ {f : Label → (ℕ → ℝ) → ℝ}, Mild f → ∀ xs, ∀ l ∈ e.leaves, Good (l.k + 1) ((l.times w).value f) xs := fun hf xs l hl => by
      have pos : ∀ vs, 0 ≤ weigh (l.times w).ws vs := fun vs => mul_nonneg (p.1 _) (weigh_nonneg p.2 l hl vs)
      refine good_test (l := l.times w) hf pos ?_
      refine unpeel (leaf_measurable mild_one.tame (l.times w) (l.k + 1) xs) (fun vs => mul_nonneg (pos vs) zero_le_one) (fun y => ?_) ?_
      · show Integrable (fun v : Fin l.k → ℝ => (l.times w).value one (List.ofFn v ++ y :: xs)) volume
        simp_rw [times_value]; exact (k (y :: xs) l hl).1.const_mul _
      · refine ((mass xs).1.mul_const K).mono' (over_measurable (leaf_measurable mild_one.tame (l.times w) (l.k + 1) xs)).aestronglyMeasurable (.of_forall fun y => ?_)
        have n : 0 ≤ over l.k (l.value one) (y :: xs) := integral_nonneg fun v => mul_nonneg (weigh_nonneg p.2 l hl _) zero_le_one
        rw [over_times, Real.norm_of_nonneg (mul_nonneg (p.1 _) n)]
        exact mul_le_mul_of_nonneg_left (k (y :: xs) l hl).2 (p.1 _)
    refine ⟨fun hf => ⟨F hf, fun xs l hl => good hf xs l hl⟩, T.m.denote [] * K, ?_, fun xs l hl => ?_⟩
    · refine mul_nonneg ?_ hK
      rw [← (mass []).2]; exact integral_nonneg fun y => p.1 _
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl
      have g := good mild_one xs m hm
      have e1 : (m.drawn w).value one = (m.times w).value one := rfl
      refine ⟨g, ?_⟩
      show over (m.k + 1) ((m.times w).value one) xs ≤ _
      obtain ⟨-, i, s⟩ := peel g
      rw [s, ← (mass xs).2, ← integral_mul_const]
      refine integral_mono i ((mass xs).1.mul_const K) fun y => ?_
      dsimp only
      rw [over_times]
      exact mul_le_mul_of_nonneg_left (k (y :: xs) m hm).2 (p.1 _)
#qsym_check_axioms steady_spec

/-- The mass of a program by those of its draws. Both cases of a condition have the same one. The trees for the draws are used up. -/
def _root_.QSym.Distribution.Cylinder.Program.mass : Program → List Drawn → Option (Term × List Drawn)
  | .point _ _, Ds => some (.one, Ds)
  | .void, Ds => some (.zero, Ds)
  | .scale w e, Ds => match w with
    | .term c => if c.reads (fun _ => false) then (e.mass Ds).map fun x => (c.times x.1, x.2) else none
    | _ => none
  | .choose _ a b, Ds => (a.mass Ds).bind fun x => (b.mass x.2).bind fun y => if x.1.is y.1 then some y else none
  | .add a b, Ds => (a.mass Ds).bind fun x => (b.mass x.2).map fun y => (x.1.plus y.1, y.2)
  | .draw _ _, [] => none
  | .draw w e, T :: Ds => if T.shows w then (e.mass Ds).map fun x => (T.m.times x.1, x.2) else none

theorem mass_spec : ∀ {e : Program} {Ds : List Drawn} {x : Term × List Drawn}, e.Positive → e.mass Ds = some x → ∀ xs, e.test one xs = some (x.1.denote [])
  | .point _ _, _, _, _, h, xs => by cases h; rfl
  | .void, _, _, _, h, xs => by cases h; rfl
  | .scale w e, Ds, x, p, h, xs => by
    unfold Program.mass at h
    split at h
    · rename_i c
      split_ifs at h with r
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
      show Value.mul (some (c.denote xs)) (e.test one xs) = _
      rw [mass_spec p.2 hy xs, Term.times_value, Term.reads_value (ok := fun _ => false) (us := xs) (vs := []) (fun _ h => by cases h) c r]; rfl
    · cases h
  | .choose c a b, Ds, x, p, h, xs => by
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.1 h
    split_ifs at h with e
    cases h
    show (if c.holds xs = true then a.test one xs else b.test one xs) = _
    split
    · rw [mass_spec p.1 hy xs, Term.is_spec e]
    · exact mass_spec p.2 hz xs
  | .add a b, Ds, x, p, h, xs => by
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
    show Value.add (a.test one xs) (b.test one xs) = _
    rw [mass_spec p.1 hy xs, mass_spec p.2 hz xs, Term.plus_value]; rfl
  | .draw w e, [], _, _, h, _ => by cases h
  | .draw w e, T :: Ds, x, p, h, xs => by
    unfold Program.mass at h
    split_ifs at h with c
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨i, v⟩ := Drawn.shows_spec p.1 c xs
    show partialIntegral volume (fun y => Value.mul (some (w.denote (y :: xs))) (e.test one (y :: xs))) = _
    simp_rw [mass_spec p.2 hy]
    refine (Convolution.partial_of_integrable (i.mul_const (y.1.denote []))).trans (congrArg some ?_)
    rw [integral_mul_const, v, Term.times_value]
#qsym_check_axioms mass_spec

/-- The integrals of the whole weights. -/
def wholes (e : Program) : List (ℕ × Piece) := e.leaves.map fun l => (l.k, factors .atom l.ws)

/-- All draws are bounded by the ones before them, or each has a mass of its own. -/
def exist (e : Program) : Option (List Drawn) → Bool
  | none => e.compact
  | some Ts => (e.steady Ts).isSome

/-- Definedness of a continuation for every value of its input. Each
    successive draw has finite mass independently of the preceding draws. -/
theorem defined {F : Label → (ℕ → ℝ) → ℝ} {t : ℝ → Option ℝ} {e : Program} {xs : List ℝ}
    (Ds : List Drawn) (hf : Mild F) (pos : e.nonneg = true) (hs : (e.steady Ds).isSome = true)
    (h : ∀ a, t a = e.test F (a :: xs)) (a : ℝ) : ∃ y, t a = some y :=
  (Option.isSome_iff_exists.1 hs).elim fun _ he =>
    ⟨_, (h a).trans (Program.test_total e _ ((steady_spec (Program.positive pos) he).1 hf))⟩
#qsym_check_axioms defined

private theorem summed_value {α : Type} {make : Label → (ℕ → ℝ) → α} {d : Option (D α)} {e : Program} (hd : MildReads make d e []) (pos : e.nonneg = true) {Es : Option (List Drawn)} (he : exist e Es = true)
    {Ts : List Tree} {N : Option Names} {M : Term} {ns : List Note} (hm : weighs (known ns) .one (wholes e) Ts N M = true) : massValue d = some (M.denote []) := by
  have fine : e.Fine one := by
    cases Es with
    | none => exact Program.fine mild_one.tame e he
    | some Ts => obtain ⟨Us, h⟩ := Option.isSome_iff_exists.1 he; exact (steady_spec (Program.positive pos) h).1 mild_one
  have t := (hd (fun _ => some 1) one mild_one fun _ _ => rfl).trans (Program.test_total e [] fine)
  refine (show massValue d = _ from t).trans (congrArg some ?_)
  have w := (weighs_spec (known_holds ns) hm).1
  rw [show Term.denote [] .one = 1 from rfl, one_mul] at w
  rw [← w]
  unfold total summed wholes
  rw [List.map_map]
  refine congrArg List.sum (List.map_congr_left fun l _ => ?_)
  refine integral_congr_ae (.of_forall fun v => ?_)
  show weigh l.ws _ * 1 = (factors .atom l.ws).denote _
  rw [mul_one]; exact (factors_value (fun _ => rfl) l.ws).symm

/-- How the mass of a program is found: by those of its draws, or as a sum of integrals over all of them. -/
inductive Mass where
  | drawn (Ds : List Drawn) (N : Option Names)
  | summed (Es : Option (List Drawn)) (Ts : List Tree) (N : Option Names)

def Mass.shows (hs : List Fact) (e : Program) (M : Term) : Mass → Bool
  | .drawn Ds N => match e.mass Ds with
    | some x => x.1.agrees hs N M
    | none => false
  | .summed Es Ts N => exist e Es && weighs hs .one (wholes e) Ts N M

theorem mass_value {α : Type} {make : Label → (ℕ → ℝ) → α} {d : Option (D α)} {e : Program} (hd : MildReads make d e []) (pos : e.nonneg = true) {ns : List Note} {M : Term} :
    ∀ {W : Mass}, W.shows (known ns) e M = true → massValue d = some (M.denote [])
  | .drawn Ds N, h => by
    replace h : (match e.mass Ds with | some x => x.1.agrees (known ns) N M | none => false) = true := h
    split at h
    · rename_i x hx
      exact ((hd (fun _ => some 1) one mild_one fun _ _ => rfl).trans (mass_spec (Program.positive pos) hx [])).trans (congrArg some (Term.agrees_value (known_holds ns) h))
    · cases h
  | .summed Es Ts N, h => summed_value hd pos (Bool.and_eq_true_iff.1 h).1 (Bool.and_eq_true_iff.1 h).2

section
variable {e : Program} {bs : List (Term × Term)} {fs : List Fate} {x : Sorted} {y : Option Piece} {c p M : Term} {W : Mass} {N' : Option Names}
  {ns : List Note} {G : Grid} {ts : List (List Tree × Option Names)} {t : List Tree × Option Names}

private theorem factor_value (h : (c.times M).agrees (known ns) N' .one = true) : c.denote [] * M.denote [] = 1 := by
  have := Term.agrees_value (known_holds ns) h
  rwa [Term.times_value] at this

namespace BoundedTests
theorem report {d : Option (D ℝ)} (hd : MildReads number d e []) (pos : e.nonneg = true) (hm : W.shows (known ns) e M = true)
    (h : sorted [] (bs.map Prod.snd) e.leaves fs = some x) (none_ : x.failing = []) (hy : dense (known ns) c x.moving y G = true) (hb : massive (known ns) c x.staying ts bs = true)
    (hc : (c.times M).agrees (known ns) N' .one = true) : BoundedNormalized d (some (Uniform.Sweep.law y (visible bs))) :=
  density_report hd pos (mass_value hd pos hm) h none_ (dense_spec (known_holds ns) hy) (massive_spec (known_holds ns) hb) (factor_value hc)

theorem raw {d : Option (D ℝ)} (hd : MildReads number d e []) (pos : e.nonneg = true) (hm : W.shows (known ns) e M = true)
    (h : sorted [] (bs.map Prod.snd) e.leaves fs = some x) (none_ : x.failing = []) (hy : dense (known ns) .one x.moving y G = true) (hb : massive (known ns) .one x.staying ts bs = true) :
    BoundedEq d (some (Uniform.Sweep.law y (visible bs))) :=
  density_raw hd pos (mass_value hd pos hm) h none_ (dense_spec (known_holds ns) hy) (massive_spec (known_holds ns) hb) rfl

theorem marked_report {d : Option (D (D ℝ))} (hd : MildReads (flagged number) d e []) (pos : e.nonneg = true) (hm : W.shows (known ns) e M = true)
    (h : sorted [(false, 0)] (bs.map Prod.snd) e.leaves fs = some x) (hy : dense (known ns) c x.moving y G = true) (hb : massive (known ns) c x.staying ts bs = true)
    (hp : weighs (known ns) c x.failing t.1 t.2 p = true) (hc : (c.times M).agrees (known ns) N' .one = true) :
    MarkedBoundedNormalized d (withFailure (some (Uniform.Sweep.law y (visible bs))) (p.denote [])) :=
  marked_density_report hd pos (mass_value hd pos hm) h (dense_spec (known_holds ns) hy) (massive_spec (known_holds ns) hb) (weighs_spec (known_holds ns) hp).1 (factor_value hc)

theorem marked_raw {d : Option (D (D ℝ))} (hd : MildReads (flagged number) d e []) (pos : e.nonneg = true) (hm : W.shows (known ns) e M = true)
    (h : sorted [(false, 0)] (bs.map Prod.snd) e.leaves fs = some x) (hy : dense (known ns) .one x.moving y G = true) (hb : massive (known ns) .one x.staying ts bs = true)
    (hp : weighs (known ns) .one x.failing t.1 t.2 p = true) : MarkedBoundedEq d (withFailure (some (Uniform.Sweep.law y (visible bs))) (p.denote [])) :=
  marked_density_raw hd pos (mass_value hd pos hm) h (dense_spec (known_holds ns) hy) (massive_spec (known_holds ns) hb) (weighs_spec (known_holds ns) hp).1 rfl
end BoundedTests

-- Retain the stronger input for compact programs and their moment proofs.
theorem report {d : Option (D ℝ)} (hd : Reads number d e []) (pos : e.nonneg = true) (hm : W.shows (known ns) e M = true)
    (h : sorted [] (bs.map Prod.snd) e.leaves fs = some x) (none_ : x.failing = []) (hy : dense (known ns) c x.moving y G = true) (hb : massive (known ns) c x.staying ts bs = true)
    (hc : (c.times M).agrees (known ns) N' .one = true) : BoundedNormalized d (some (Uniform.Sweep.law y (visible bs))) :=
  BoundedTests.report hd.mild pos hm h none_ hy hb hc

theorem raw {d : Option (D ℝ)} (hd : Reads number d e []) (pos : e.nonneg = true) (hm : W.shows (known ns) e M = true)
    (h : sorted [] (bs.map Prod.snd) e.leaves fs = some x) (none_ : x.failing = []) (hy : dense (known ns) .one x.moving y G = true) (hb : massive (known ns) .one x.staying ts bs = true) :
    BoundedEq d (some (Uniform.Sweep.law y (visible bs))) :=
  BoundedTests.raw hd.mild pos hm h none_ hy hb

theorem marked_report {d : Option (D (D ℝ))} (hd : Reads (flagged number) d e []) (pos : e.nonneg = true) (hm : W.shows (known ns) e M = true)
    (h : sorted [(false, 0)] (bs.map Prod.snd) e.leaves fs = some x) (hy : dense (known ns) c x.moving y G = true) (hb : massive (known ns) c x.staying ts bs = true)
    (hp : weighs (known ns) c x.failing t.1 t.2 p = true) (hc : (c.times M).agrees (known ns) N' .one = true) :
    MarkedBoundedNormalized d (withFailure (some (Uniform.Sweep.law y (visible bs))) (p.denote [])) :=
  BoundedTests.marked_report hd.mild pos hm h hy hb hp hc

theorem marked_raw {d : Option (D (D ℝ))} (hd : Reads (flagged number) d e []) (pos : e.nonneg = true) (hm : W.shows (known ns) e M = true)
    (h : sorted [(false, 0)] (bs.map Prod.snd) e.leaves fs = some x) (hy : dense (known ns) .one x.moving y G = true) (hb : massive (known ns) .one x.staying ts bs = true)
    (hp : weighs (known ns) .one x.failing t.1 t.2 p = true) : MarkedBoundedEq d (withFailure (some (Uniform.Sweep.law y (visible bs))) (p.denote [])) :=
  BoundedTests.marked_raw hd.mild pos hm h hy hb hp

end
#qsym_check_axioms report
#qsym_check_axioms raw
#qsym_check_axioms marked_report
#qsym_check_axioms marked_raw

end QSym.Distribution.Cells
