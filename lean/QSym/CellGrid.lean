import QSym.CellGrowth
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

theorem values_spec {hs : List Fact} {us : List ℝ} (h : ∀ f ∈ hs, Fact.holds us f) : ∀ {ds : List (ℕ × Piece)} {Ts : List Tree} {v : Term}, (∀ d ∈ ds, Fits d.2.denote d.1 us) →
    values hs ds Ts = some v → summed ds us = v.denote us ∧ ∀ d ∈ ds, Good d.1 d.2.denote us
  | [], [], v, _, e => by cases e; exact ⟨rfl, fun _ h => absurd h List.not_mem_nil⟩
  | d :: ds, T :: Ts, v, n, e => by
    obtain ⟨u, hu, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨u', hu', rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨g, i⟩ := Tree.total hu (n d (List.mem_cons_self ..)) h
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
    obtain ⟨e, g⟩ := values_spec k (fun d hd => .inl (nonnegative_spec n d hd)) hv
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
        rw [Term.times_value, ← Piece.along_value fs hu, ← (values_spec fs (fun d hd => .inl (nonnegative_spec n d hd)) hv).1] at a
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

/-! The mass. -/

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

private theorem summed_value {α : Type} {make : Label → (ℕ → ℝ) → α} {d : Option (D α)} {e : Program} (hd : Reads make d e []) (pos : e.nonneg = true) {Es : Option (List Drawn)} (he : exist false e Es = true)
    {Ts : List Tree} {N : Option Names} {M : Term} {ns : List Note} (hm : weighs (known ns) .one (wholes e) Ts N M = true) : massValue d = some (M.denote []) := by
  have t := (hd (fun _ => some 1) one mild_one.tame fun _ _ => rfl).trans (Program.test_total e [] (exist_spec (Program.positive pos) mild_one.slow he).1)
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
  | .summed Es Ts N => exist false e Es && weighs hs .one (wholes e) Ts N M

theorem mass_value {α : Type} {make : Label → (ℕ → ℝ) → α} {d : Option (D α)} {e : Program} (hd : Reads make d e []) (pos : e.nonneg = true) {ns : List Note} {M : Term} :
    ∀ {W : Mass}, W.shows (known ns) e M = true → massValue d = some (M.denote [])
  | .drawn Ds N, h => by
    replace h : (match e.mass Ds with | some x => x.1.agrees (known ns) N M | none => false) = true := h
    split at h
    · rename_i x hx
      exact ((hd (fun _ => some 1) one mild_one.tame fun _ _ => rfl).trans (mass_spec (Program.positive pos) hx [])).trans (congrArg some (Term.agrees_value (known_holds ns) h))
    · cases h
  | .summed Es Ts N, h => summed_value hd pos (Bool.and_eq_true_iff.1 h).1 (Bool.and_eq_true_iff.1 h).2

section
variable {e : Program} {bs : List (Term × Term)} {fs : List Fate} {x : Sorted} {y : Option Piece} {c p M : Term} {W : Mass} {N' : Option Names}
  {ns : List Note} {G : Grid} {ts : List (List Tree × Option Names)} {t : List Tree × Option Names}

private theorem factor_value (h : (c.times M).agrees (known ns) N' .one = true) : c.denote [] * M.denote [] = 1 := by
  have := Term.agrees_value (known_holds ns) h
  rwa [Term.times_value] at this

theorem report {d : Option (D ℝ)} (hd : Reads number d e []) (pos : e.nonneg = true) (hm : W.shows (known ns) e M = true)
    (h : sorted [] (bs.map Prod.snd) e.leaves fs = some x) (none_ : x.failing = []) (hy : dense (known ns) c x.moving y G = true) (hb : massive (known ns) c x.staying ts bs = true)
    (hc : (c.times M).agrees (known ns) N' .one = true) : BoundedNormalized d (some (Uniform.Sweep.law y (visible bs))) :=
  density_report hd pos (mass_value hd pos hm) h none_ (dense_spec (known_holds ns) hy) (massive_spec (known_holds ns) hb) (factor_value hc)

theorem raw {d : Option (D ℝ)} (hd : Reads number d e []) (pos : e.nonneg = true) (hm : W.shows (known ns) e M = true)
    (h : sorted [] (bs.map Prod.snd) e.leaves fs = some x) (none_ : x.failing = []) (hy : dense (known ns) .one x.moving y G = true) (hb : massive (known ns) .one x.staying ts bs = true) :
    BoundedEq d (some (Uniform.Sweep.law y (visible bs))) :=
  density_raw hd pos (mass_value hd pos hm) h none_ (dense_spec (known_holds ns) hy) (massive_spec (known_holds ns) hb) rfl

theorem marked_report {d : Option (D (D ℝ))} (hd : Reads (flagged number) d e []) (pos : e.nonneg = true) (hm : W.shows (known ns) e M = true)
    (h : sorted [(false, 0)] (bs.map Prod.snd) e.leaves fs = some x) (hy : dense (known ns) c x.moving y G = true) (hb : massive (known ns) c x.staying ts bs = true)
    (hp : weighs (known ns) c x.failing t.1 t.2 p = true) (hc : (c.times M).agrees (known ns) N' .one = true) :
    MarkedBoundedNormalized d (withFailure (some (Uniform.Sweep.law y (visible bs))) (p.denote [])) :=
  marked_density_report hd pos (mass_value hd pos hm) h (dense_spec (known_holds ns) hy) (massive_spec (known_holds ns) hb) (weighs_spec (known_holds ns) hp).1 (factor_value hc)

theorem marked_raw {d : Option (D (D ℝ))} (hd : Reads (flagged number) d e []) (pos : e.nonneg = true) (hm : W.shows (known ns) e M = true)
    (h : sorted [(false, 0)] (bs.map Prod.snd) e.leaves fs = some x) (hy : dense (known ns) .one x.moving y G = true) (hb : massive (known ns) .one x.staying ts bs = true)
    (hp : weighs (known ns) .one x.failing t.1 t.2 p = true) : MarkedBoundedEq d (withFailure (some (Uniform.Sweep.law y (visible bs))) (p.denote [])) :=
  marked_density_raw hd pos (mass_value hd pos hm) h (dense_spec (known_holds ns) hy) (massive_spec (known_holds ns) hb) (weighs_spec (known_holds ns) hp).1 rfl
end
#qsym_check_axioms report
#qsym_check_axioms raw
#qsym_check_axioms marked_report
#qsym_check_axioms marked_raw

end QSym.Distribution.Cells
