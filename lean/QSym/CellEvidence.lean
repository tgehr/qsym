import QSym.CellGrowth
import QSym.CellMove

/-!
Evidence that the integrals of the tests of a program exist: its draws are
bounded, or have the moments that are needed, or there is a tree for every
integral. A tree is for a function that is not negative, and the test is not
larger than a multiple of it.
-/
set_option linter.unusedSectionVars false
noncomputable section
namespace QSym.Distribution.Cells
open MeasureTheory Set RealTerm
variable [Values] [Knowledge] [Sound]
open Cylinder

/-! A bound for the absolute value of an expression. -/

private def absolute : Term → Term
  | .zero => .zero
  | .one => .one
  | .nat n => .nat n
  | .fn .exp a => .fn .exp a
  | .fn .sqrt a => .fn .sqrt a
  | .fn .abs a => .fn .abs a
  | t => .fn .abs t

private theorem absolute_value (t : Term) (xs : List ℝ) : (absolute t).denote xs = |t.denote xs| := by
  cases t with
  | zero => exact abs_zero.symm
  | one => exact abs_one.symm
  | nat n => exact (abs_of_nonneg (Nat.cast_nonneg n)).symm
  | fn f a =>
    cases f with
    | exp => exact (abs_of_pos (Real.exp_pos _)).symm
    | sqrt => exact (abs_of_nonneg (Real.sqrt_nonneg _)).symm
    | abs => exact (abs_abs _).symm
    | _ => rfl
  | _ => rfl

/-- It does not depend on the first `k` variables. -/
def _root_.QSym.RealTerm.Term.outside (k : ℕ) (t : Term) : Bool := t.reads fun i => Nat.ble k i

theorem outside_value {k : ℕ} {t : Term} (h : t.outside k = true) (xs : List ℝ) (v w : Fin k → ℝ) : t.denote (List.ofFn v ++ xs) = t.denote (List.ofFn w ++ xs) := by
  refine Term.reads_value (fun i hi => ?_) t h
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_ble_eq_true hi)
  rw [← atom_drop, ← atom_drop, drop_behind, drop_behind]

/-- The parts of a sum with their absolute values. Factors that do not depend on the first `k` variables are left out. -/
def _root_.QSym.RealTerm.Term.big (k : ℕ) (t : Term) : Term := if t.outside k then .one else match t with
  | .neg a => a.big k
  | .add a b | .sub a b => .add (a.big k) (b.big k)
  | .mul a b => (a.big k).times (b.big k)
  | .div a b => if b.outside k then a.big k else .div (a.big k) (absolute b)
  | .inv a => .inv (absolute a)
  | .pow a n => .pow (a.big k) n
  | t => absolute t

theorem big_nonneg (k : ℕ) (xs : List ℝ) (t : Term) : 0 ≤ (t.big k).denote xs := by
  have start : ∀ {t u : Term}, 0 ≤ u.denote xs → 0 ≤ (if t.outside k = true then Term.one else u).denote xs := fun {t u} h => by
    split
    · exact zero_le_one
    · exact h
  have last : ∀ t : Term, 0 ≤ (absolute t).denote xs := fun t => absolute_value t xs ▸ abs_nonneg _
  induction t with
  | neg a ih => exact start ih
  | add a b iha ihb | sub a b iha ihb => exact start (add_nonneg iha ihb)
  | mul a b iha ihb => exact start (by rw [Term.times_value]; exact mul_nonneg iha ihb)
  | div a b iha _ =>
    refine start ?_
    split
    · exact iha
    · exact div_nonneg iha (last b)
  | inv a _ => exact start (inv_nonneg.2 (last a))
  | pow a n ih => exact start (pow_nonneg ih n)
  | _ => exact start (last _)

/-- An upper bound, up to a factor. -/
private def Below (k : ℕ) (xs : List ℝ) (t u : Term) : Prop := ∃ C, 0 ≤ C ∧ ∀ v : Fin k → ℝ, |t.denote (List.ofFn v ++ xs)| ≤ C * u.denote (List.ofFn v ++ xs)

theorem big_spec (k : ℕ) (xs : List ℝ) (t : Term) : ∃ C, 0 ≤ C ∧ ∀ v : Fin k → ℝ, |t.denote (List.ofFn v ++ xs)| ≤ C * (t.big k).denote (List.ofFn v ++ xs) := by
  have fixed : ∀ {t : Term}, t.outside k = true → Below k xs t .one := fun {t} h =>
    ⟨|t.denote (List.ofFn (fun _ : Fin k => (0 : ℝ)) ++ xs)|, abs_nonneg _, fun v => by rw [outside_value h xs v fun _ => 0]; exact (mul_one _).ge⟩
  have start : ∀ {t u : Term}, Below k xs t u → Below k xs t (if t.outside k = true then .one else u) := fun {t u} h => by
    split
    · rename_i o; exact fixed o
    · exact h
  have last : ∀ t : Term, Below k xs t (absolute t) := fun t => ⟨1, zero_le_one, fun v => by rw [absolute_value, one_mul]⟩
  have low : ∀ (t : Term) (v : Fin k → ℝ), 0 ≤ (t.big k).denote (List.ofFn v ++ xs) := fun t v => big_nonneg k _ t
  have sums : ∀ {a b : Term}, Below k xs a (a.big k) → Below k xs b (b.big k) → ∃ C, 0 ≤ C ∧ ∀ v : Fin k → ℝ,
      |a.denote (List.ofFn v ++ xs)| + |b.denote (List.ofFn v ++ xs)| ≤ C * ((a.big k).denote (List.ofFn v ++ xs) + (b.big k).denote (List.ofFn v ++ xs)) := fun {a b} ⟨C, hC, c⟩ ⟨D, _, d⟩ =>
    ⟨max C D, hC.trans (le_max_left _ _), fun v => by
      rw [mul_add]
      exact add_le_add ((c v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (low a v))) ((d v).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (low b v)))⟩
  induction t with
  | neg a ih => exact start (ih.imp fun C hC => ⟨hC.1, fun v => by show |-a.denote _| ≤ _; rw [abs_neg]; exact hC.2 v⟩)
  | add a b iha ihb => exact start ((sums iha ihb).imp fun C hC => ⟨hC.1, fun v => (abs_add _ _).trans (hC.2 v)⟩)
  | sub a b iha ihb => exact start ((sums iha ihb).imp fun C hC => ⟨hC.1, fun v => (abs_sub _ _).trans (hC.2 v)⟩)
  | mul a b iha ihb =>
    obtain ⟨C, hC, c⟩ := iha
    obtain ⟨D, hD, d⟩ := ihb
    refine start ⟨C * D, mul_nonneg hC hD, fun v => ?_⟩
    show |a.denote _ * b.denote _| ≤ _
    rw [abs_mul, Term.times_value, mul_mul_mul_comm]
    exact mul_le_mul (c v) (d v) (abs_nonneg _) (mul_nonneg hC (low a v))
  | div a b iha _ =>
    obtain ⟨C, hC, c⟩ := iha
    refine start ?_
    split
    · rename_i o
      obtain ⟨D, hD, d⟩ := fixed (t := .inv b) o
      refine ⟨C * D, mul_nonneg hC hD, fun v => ?_⟩
      show |a.denote _ / b.denote _| ≤ _
      rw [div_eq_mul_inv, abs_mul, mul_right_comm]
      exact mul_le_mul (c v) ((d v).trans (mul_one D).le) (abs_nonneg _) (mul_nonneg hC (low a v))
    · refine ⟨C, hC, fun v => ?_⟩
      show |a.denote _ / b.denote _| ≤ C * ((a.big k).denote _ / (absolute b).denote _)
      rw [abs_div, absolute_value, ← mul_div_assoc]; exact div_le_div_of_nonneg_right (c v) (abs_nonneg _)
  | inv a _ => exact start ⟨1, zero_le_one, fun v => by show |(a.denote _)⁻¹| ≤ 1 * ((absolute a).denote _)⁻¹; rw [abs_inv, absolute_value, one_mul]⟩
  | pow a n ih => exact start (ih.imp' (· ^ n) fun C hC => ⟨pow_nonneg hC.1 n, fun v => by
      show |a.denote _ ^ n| ≤ C ^ n * (a.big k).denote _ ^ n
      rw [abs_pow, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hC.2 v) n⟩)
  | _ => exact start (last _)

/-! Reasons for a leaf. -/

/-- A condition, and nothing else. -/
def _root_.QSym.RealTerm.Piece.only : Piece → Bool
  | .mask _ (.term .one) => true
  | _ => false

private theorem only_value {w : Piece} (h : w.only = true) (xs : List ℝ) : w.denote xs = 1 ∨ w.denote xs = 0 := by
  unfold Piece.only at h
  split at h
  · rename_i p
    show (if p.holds xs = true then (1 : ℝ) else 0) = 1 ∨ (if p.holds xs = true then (1 : ℝ) else 0) = 0
    split <;> simp
  · cases h

/-- Without some of the conditions among the weights. -/
def without : List Bool → List (ℕ × Piece) → List (ℕ × Piece)
  | d :: ds, w :: ws => bif d && w.2.only then without ds ws else w :: without ds ws
  | _, ws => ws

private theorem without_value (vs : List ℝ) : ∀ (ds : List Bool) (ws : List (ℕ × Piece)), weigh ws vs = weigh (without ds ws) vs ∨ weigh ws vs = 0
  | [], ws => .inl (by cases ws <;> rfl)
  | _ :: _, [] => .inl rfl
  | d :: ds, (j, w) :: ws => by
    have ih := without_value vs ds ws
    unfold without
    cases h : d && Piece.only w with
    | true =>
      refine (only_value (Bool.and_eq_true_iff.1 h).2 (vs.drop j)).elim (fun e => ?_) fun e => .inr ?_
      · show w.denote _ * weigh ws vs = _ ∨ w.denote _ * weigh ws vs = 0
        rw [e, one_mul]; exact ih
      · show w.denote _ * weigh ws vs = 0
        rw [e, zero_mul]
    | false =>
      show w.denote _ * weigh ws vs = w.denote _ * weigh (without ds ws) vs ∨ w.denote _ * weigh ws vs = 0
      exact ih.imp (fun e => by rw [e]) fun e => by rw [e, mul_zero]

/-- What holds where the weights are not zero. -/
def _root_.QSym.RealTerm.Piece.tells : Piece → List Fact
  | .mask p f => p.facts true ++ f.tells
  | .mul f g => f.tells ++ g.tells
  | _ => []

private theorem tells_holds {xs : List ℝ} : ∀ {w : Piece}, w.denote xs ≠ 0 → ∀ f ∈ w.tells, Fact.holds xs f
  | .mask p f, h, g, hg => by
    have c : p.holds xs = true := by_contra fun c => h (show (if p.holds xs = true then f.denote xs else 0) = 0 from if_neg c)
    have h : f.denote xs ≠ 0 := fun z => h (show (if p.holds xs = true then f.denote xs else 0) = 0 from (if_pos c).trans z)
    exact (List.mem_append.1 hg).elim (Cond.facts_spec c g) (tells_holds h g)
  | .mul f g, h, u, hu => (List.mem_append.1 hu).elim (tells_holds (left_ne_zero_of_mul h) u) (tells_holds (right_ne_zero_of_mul h) u)
  | .term _, _, _, h | .add _ _, _, _, h => absurd h List.not_mem_nil

/-- Why the weights of a leaf times the size of its result can be integrated, whatever the variables outside are. -/
inductive Cause where
  /-- There is a tree, and it can use more facts. -/
  | tree (ns : List Note) (T : Tree)
  /-- Both signs of an expression in the variables outside. -/
  | split (e : Term) (a b : Cause)
  /-- Some of the conditions are not needed. -/
  | free (ds : List Bool) (a : Cause)
  /-- The result is not larger than this where there are weights. -/
  | capped (B : Term) (ns : List Note) (a : Cause)

/-- The function that is integrated is `t` times the weights `ws` over `k` draws, for a result `r`. -/
def Cause.shows (r : Option Term) (k : ℕ) : Cause → List Fact → Term → List (ℕ × Piece) → Bool
  | .tree ns T, hs, t, ws => ((noted ns hs).bind fun ks => T.result (.mul (.term t) (factors .atom ws)) k ks).isSome
  | .split e a b, hs, t, ws => a.shows r k ((.above, e) :: hs) t ws && b.shows r k ((.least, .neg e) :: hs) t ws
  | .free ds a, hs, t, ws => (factors .atom (without ds ws)).sure [] && a.shows r k hs t (without ds ws)
  | .capped B ns a, hs, _, ws => match r with
    | some r => B.sure [] .least && ((noted ns (factors .atom ws).tells).any fun ks => (Term.sub B r).evident ks .least && (Term.add B r).evident ks .least) && a.shows (some r) k hs (.add .one B) ws
    | none => false

/-- One, and the absolute value of a result. -/
def size (r : Option Term) (vs : List ℝ) : ℝ := r.elim 1 fun r => 1 + |r.denote vs|

theorem Cause.shows_spec {us : List (ℕ × Piece)} (posu : ∀ vs, 0 ≤ weigh us vs) {r : Option Term} {k : ℕ} {xs : List ℝ} (m : Measurable fun v : Fin k → ℝ => weigh us (List.ofFn v ++ xs) * size r (List.ofFn v ++ xs)) :
    ∀ {c : Cause} {hs : List Fact} {t : Term} {ws : List (ℕ × Piece)}, c.shows r k hs t ws = true → (∀ f ∈ hs, Fact.holds xs f) → (∀ vs, 0 ≤ t.denote vs) → (∀ vs, weigh us vs ≤ weigh ws vs) →
      (∃ C, 0 ≤ C ∧ ∀ v : Fin k → ℝ, weigh us (List.ofFn v ++ xs) * size r (List.ofFn v ++ xs) ≤ C * (weigh us (List.ofFn v ++ xs) * t.denote (List.ofFn v ++ xs))) →
      Integrable fun v : Fin k → ℝ => weigh us (List.ofFn v ++ xs) * size r (List.ofFn v ++ xs)
  | .tree ns T, hs, t, ws, h, holds, low, more, ⟨C, hC, bound⟩ => by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨ks, hn, hv⟩ := Option.bind_eq_some_iff.1 hv
    have value : ∀ vs, (Piece.mul (.term t) (factors .atom ws)).denote vs = t.denote vs * weigh ws vs := fun vs => congrArg (t.denote vs * ·) (factors_value (fun _ => rfl) ws)
    have g := (Tree.result_total hv (.inl fun ys => (mul_nonneg (low ys) ((posu ys).trans (more ys))).trans_eq (value ys).symm) (noted_spec hn holds) (us := xs)).1
    refine (Integrable.const_mul g C).mono' m.aestronglyMeasurable (.of_forall fun v => ?_)
    have one : 0 ≤ size r (List.ofFn v ++ xs) := by
      cases r with
      | none => exact zero_le_one
      | some r => exact add_nonneg zero_le_one (abs_nonneg _)
    rw [Real.norm_of_nonneg (mul_nonneg (posu _) one)]
    show _ ≤ C * Piece.denote _ _
    rw [value, mul_comm (t.denote _)]
    exact (bound v).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (more _) (low _)) hC)
  | .split e a b, hs, t, ws, h, holds, low, more, bound => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    rcases lt_or_ge 0 (e.denote xs) with s | s
    · exact shows_spec posu m h1 (fun f hf => (List.mem_cons.1 hf).elim (fun e => e ▸ s) (holds f)) low more bound
    · exact shows_spec posu m h2 (fun f hf => (List.mem_cons.1 hf).elim (fun e => e ▸ neg_nonneg.2 s) (holds f)) low more bound
  | .free ds a, hs, t, ws, h, holds, low, more, bound => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    refine shows_spec posu m h2 holds low (fun vs => ?_) bound
    refine (more vs).trans ((without_value vs ds ws).elim (fun e => e.le) fun e => e ▸ ?_)
    rw [← factors_value (σ := .atom) (us := vs) (fun _ => rfl)]
    exact Piece.sure_spec h1 fun _ h => absurd h List.not_mem_nil
  | .capped B ns a, hs, t, ws, h, holds, low, more, bound => by
    cases r with
    | none => cases h
    | some r =>
      obtain ⟨h, h3⟩ := Bool.and_eq_true_iff.1 h
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
      cases hn : noted ns (factors .atom ws).tells with
      | none => rw [hn] at h2; cases h2
      | some ks =>
      rw [hn] at h2
      obtain ⟨u, w⟩ := Bool.and_eq_true_iff.1 h2
      refine shows_spec posu m h3 holds (fun vs => add_nonneg zero_le_one (Term.sure_spec (g := .least) (fun _ h => absurd h List.not_mem_nil) h1)) more ⟨1, zero_le_one, fun v => ?_⟩
      rw [one_mul]
      rcases (posu (List.ofFn v ++ xs)).eq_or_lt with z | z
      · rw [← z, zero_mul, zero_mul]
      · have facts := noted_spec hn (tells_holds (by rw [factors_value fun _ => rfl]; exact (z.trans_le (more _)).ne'))
        have u := Term.evident_spec (g := .least) facts u
        have w := Term.evident_spec (g := .least) facts w
        exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (abs_le.2 ⟨neg_le_iff_add_nonneg'.2 w, sub_nonneg.1 u⟩)) z.le

/-! A cause for every integral. -/

/-- The first result, if it matters. -/
def outcome (b : Bool) (l : Leaf) : Option Term := bif b then l.rs.head? else none

theorem slow_size (b : Bool) (l : Leaf) (vs : List ℝ) : slow b l.v (numbers l.rs vs) = size (outcome b l) vs := by
  cases b with
  | false => rfl
  | true =>
    cases h : l.rs with
    | nil => show 1 + |numbers [] vs 0| = _; simp [numbers, Term.denote, outcome, h, size]
    | cons r rs => simp only [outcome, h]; rfl

/-- One for each of these leaves. The rest is for others. -/
def covered (b : Bool) : List Leaf → List Cause → Option (List Cause)
  | [], Cs => some Cs
  | l :: ls, C :: Cs => bif C.shows (outcome b l) l.k [] ((outcome b l).elim .one fun r => .add .one (r.big l.k)) l.ws then covered b ls Cs else none
  | _ :: _, [] => none

theorem covered_spec {b : Bool} : ∀ {ls : List Leaf} {Cs Us : List Cause}, covered b ls Cs = some Us → (∀ l ∈ ls, ∀ vs, 0 ≤ weigh l.ws vs) →
    ∀ xs, ∀ l ∈ ls, Good l.k (l.value (slow b)) xs
  | [], _, _, _, _ => fun _ _ h => absurd h List.not_mem_nil
  | l :: ls, [], _, h, _ => by cases h
  | l :: ls, C :: Cs, Us, h, pos => fun xs m hm => by
    unfold covered at h
    cases hc : C.shows (outcome b l) l.k [] ((outcome b l).elim .one fun r => .add .one (r.big l.k)) l.ws with
    | false => rw [hc] at h; cases h
    | true =>
      rw [hc] at h
      rcases List.mem_cons.1 hm with rfl | hm
      · have same : (fun v : Fin m.k → ℝ => m.value (slow b) (List.ofFn v ++ xs)) = fun v => weigh m.ws (List.ofFn v ++ xs) * size (outcome b m) (List.ofFn v ++ xs) :=
          funext fun v => congrArg (weigh m.ws _ * ·) (slow_size b m _)
        show Integrable (fun v : Fin m.k → ℝ => m.value (slow b) (List.ofFn v ++ xs)) volume
        rw [same]
        have p := pos m (List.mem_cons_self ..)
        refine Cause.shows_spec p (same ▸ leaf_measurable (slow_slow b).tame m m.k xs) hc (fun _ h => absurd h List.not_mem_nil) ?_ (fun _ => le_rfl) ?_
        · cases outcome b m with
          | none => exact fun _ => zero_le_one
          | some r => exact fun vs => add_nonneg zero_le_one (big_nonneg _ vs r)
        · cases outcome b m with
          | none => exact ⟨1, zero_le_one, fun v => (one_mul _).ge⟩
          | some r =>
            obtain ⟨C, hC, c⟩ := big_spec m.k xs r
            refine ⟨1 + C, add_nonneg zero_le_one hC, fun v => ?_⟩
            rw [mul_left_comm]
            refine mul_le_mul_of_nonneg_left ?_ (p _)
            show 1 + |r.denote _| ≤ (1 + C) * (1 + (r.big m.k).denote _)
            have low := big_nonneg m.k (List.ofFn v ++ xs) r
            nlinarith [c v, mul_nonneg hC low]
      · exact covered_spec h (fun l hl => pos l (List.mem_cons_of_mem _ hl)) xs m hm

/-- Causes for the integrals over every draw and the ones inside it, the innermost first. -/
def _root_.QSym.Distribution.Cylinder.Program.traced (b : Bool) : Program → List Cause → Option (List Cause)
  | .point _ _, Ts | .void, Ts => some Ts
  | .scale _ e, Ts => e.traced b Ts
  | .choose _ p q, Ts | .add p q, Ts => (p.traced b Ts).bind (q.traced b)
  | .draw w e, Ts => (e.traced b Ts).bind (covered b (e.leaves.map (.drawn w)))
  | .undefined, _ => none

theorem traced_spec {b : Bool} {f : Label → (ℕ → ℝ) → ℝ} (hf : Slow b f) : ∀ {e : Program} {Ts Us : List Cause}, e.Positive → e.traced b Ts = some Us →
    e.Fine f ∧ ∀ xs, ∀ l ∈ e.leaves, Good l.k (l.value f) xs := by
  have scaled : ∀ {w : Piece} {ls : List Leaf}, (∀ xs, ∀ l ∈ ls, Good l.k (l.value f) xs) → ∀ xs, ∀ l ∈ ls.map (Leaf.times w), Good l.k (l.value f) xs := fun h xs l hl => by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl
    show Integrable (fun v : Fin m.k → ℝ => (m.times _).value f (List.ofFn v ++ xs)) volume
    simp_rw [times_value]; exact (h xs m hm).const_mul _
  intro e
  induction e with
  | point v rs => exact fun _ _ => ⟨trivial, fun xs l hl => by rw [List.mem_singleton.1 hl]; exact good_zero _ _⟩
  | void => exact fun _ _ => ⟨trivial, fun _ _ hl => absurd hl List.not_mem_nil⟩
  | scale w e ih => exact fun p h => ⟨(ih p.2 h).1, scaled (ih p.2 h).2⟩
  | choose c a a' iha ihb =>
    intro Ts Us p h
    obtain ⟨Vs, ha, hb⟩ := Option.bind_eq_some_iff.1 h
    refine ⟨⟨(iha p.1 ha).1, (ihb p.2 hb).1⟩, fun xs l hl => ?_⟩
    exact (List.mem_append.1 hl).elim (scaled (iha p.1 ha).2 xs l) (scaled (ihb p.2 hb).2 xs l)
  | add a a' iha ihb =>
    intro Ts Us p h
    obtain ⟨Vs, ha, hb⟩ := Option.bind_eq_some_iff.1 h
    refine ⟨⟨(iha p.1 ha).1, (ihb p.2 hb).1⟩, fun xs l hl => ?_⟩
    exact (List.mem_append.1 hl).elim ((iha p.1 ha).2 xs l) ((ihb p.2 hb).2 xs l)
  | draw w e ih =>
    intro Ts Us p h
    obtain ⟨Vs, he, h⟩ := Option.bind_eq_some_iff.1 h
    have pos : ∀ l ∈ e.leaves.map (Leaf.drawn w), ∀ vs, 0 ≤ weigh l.ws vs := weigh_nonneg (e := .draw w e) p
    have g : ∀ xs, ∀ l ∈ e.leaves.map (Leaf.drawn w), Good l.k (l.value f) xs := fun xs l hl => slow_good hf (pos l hl) (covered_spec h pos xs l hl)
    exact ⟨⟨(ih p.2 he).1, fun xs l hl => g xs _ (List.mem_map_of_mem hl)⟩, g⟩
  | undefined => exact fun p => p.elim
#qsym_check_axioms traced_spec

/-- Why all integrals of the tests exist. -/
inductive Evidence where
  /-- The draws are between polynomials in the ones before them. -/
  | bounds
  /-- The draws have the moments that are needed. -/
  | moments (Ds : List Drawn)
  /-- There is a reason for every integral. -/
  | trees (Ts : List Cause)

def Evidence.shows (b : Bool) (e : Program) : Evidence → Bool
  | .bounds => e.compact
  | .moments Ds => (e.grows b Ds).isSome
  | .trees Ts => (e.traced b Ts).isSome

theorem exist {b : Bool} {e : Program} (p : e.Positive) {f : Label → (ℕ → ℝ) → ℝ} (hf : Slow b f) : ∀ {E : Evidence}, E.shows b e = true → e.Fine f ∧ ∀ l ∈ e.leaves, Good l.k (l.value f) []
  | .bounds, h => ⟨Program.fine hf.tame e h, Program.good hf.tame h []⟩
  | .moments _, h => by
    obtain ⟨t, _, _, g⟩ := grows_spec p (Option.isSome_iff_exists.1 h).choose_spec
    exact ⟨t hf, fun l hl => slow_good hf (weigh_nonneg p l hl) (g [] l hl).1⟩
  | .trees _, h => (traced_spec hf p (Option.isSome_iff_exists.1 h).choose_spec).imp_right fun g => g []
#qsym_check_axioms exist

end QSym.Distribution.Cells
