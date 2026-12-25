import QSym.CellGrowth

/-!
Evidence that the integrals of the tests of a program exist: its draws are
bounded, or have the moments that are needed, or there is a tree for every
integral. A tree is for a function that is not negative and not smaller than
the test.
-/
noncomputable section
namespace QSym.Distribution.Cells
open MeasureTheory Set RealTerm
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

/-- The parts of a sum with their absolute values. -/
def _root_.QSym.RealTerm.Term.big : Term → Term
  | .neg a => a.big
  | .add a b | .sub a b => .add a.big b.big
  | .mul a b => .mul a.big b.big
  | .div a b => .div a.big (absolute b)
  | .inv a => .inv (absolute a)
  | .pow a n => .pow a.big n
  | t => absolute t

theorem big_spec (xs : List ℝ) : ∀ t : Term, |t.denote xs| ≤ t.big.denote xs
  | .neg a => by show |-a.denote xs| ≤ _; rw [abs_neg]; exact big_spec xs a
  | .add a b => (abs_add _ _).trans (add_le_add (big_spec xs a) (big_spec xs b))
  | .sub a b => (abs_sub _ _).trans (add_le_add (big_spec xs a) (big_spec xs b))
  | .mul a b => (abs_mul _ _).trans_le (mul_le_mul (big_spec xs a) (big_spec xs b) (abs_nonneg _) ((abs_nonneg _).trans (big_spec xs a)))
  | .div a b => by
    show |a.denote xs / b.denote xs| ≤ a.big.denote xs / (absolute b).denote xs
    rw [abs_div, absolute_value]; exact div_le_div_of_nonneg_right (big_spec xs a) (abs_nonneg _)
  | .inv a => by show |(a.denote xs)⁻¹| ≤ ((absolute a).denote xs)⁻¹; rw [abs_inv, absolute_value]
  | .pow a n => by show |a.denote xs ^ n| ≤ a.big.denote xs ^ n; rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (big_spec xs a) n
  | .zero | .one | .nat _ | .int _ | .rat _ | .atom _ | .fn _ _ => (absolute_value _ xs).ge

/-! A tree for every integral. -/

/-- The weights of a leaf times one, or times a number that is not smaller than one and the absolute value of the first result. -/
def above (b : Bool) (l : Leaf) : Piece := .mul (.term (if b then (match l.rs with
  | [] => .one
  | r :: _ => .add .one r.big) else .one)) (factors .atom l.ws)

theorem above_value (b : Bool) {l : Leaf} (pos : ∀ vs, 0 ≤ weigh l.ws vs) (vs : List ℝ) : |l.value (slow b) vs| ≤ (above b l).denote vs := by
  have s := one_le_slow b l.v (numbers l.rs vs)
  show |weigh l.ws vs * slow b l.v (numbers l.rs vs)| ≤ Term.denote vs _ * (factors .atom l.ws).denote vs
  rw [abs_mul, abs_of_nonneg (pos vs), abs_of_nonneg (zero_le_one.trans s), show (factors .atom l.ws).denote vs = _ from factors_value (fun _ => rfl) l.ws, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (pos vs)
  cases b with
  | false => exact le_rfl
  | true =>
    show 1 + |numbers l.rs vs 0| ≤ _
    cases h : l.rs with
    | nil => simp [numbers, Term.denote]
    | cons r rs => exact add_le_add le_rfl (big_spec vs r)

/-- One tree for each of these leaves, whatever the other variables are. The rest of the trees is for others. -/
def covered (b : Bool) : List Leaf → List (List Note × Tree) → Option (List (List Note × Tree))
  | [], Ts => some Ts
  | l :: ls, T :: Ts => match (noted T.1 []).bind fun hs => T.2.value (above b l) l.k hs none none with
    | some _ => covered b ls Ts
    | none => none
  | _ :: _, [] => none

theorem covered_spec {b : Bool} : ∀ {ls : List Leaf} {Ts Us : List (List Note × Tree)}, covered b ls Ts = some Us → (∀ l ∈ ls, ∀ vs, 0 ≤ weigh l.ws vs) →
    ∀ xs, ∀ l ∈ ls, Good l.k (l.value (slow b)) xs
  | [], _, _, _, _ => fun _ _ h => absurd h List.not_mem_nil
  | l :: ls, [], _, h, _ => by cases h
  | l :: ls, T :: Ts, Us, h, pos => fun xs m hm => by
    unfold covered at h
    split at h
    · rename_i v hv
      rcases List.mem_cons.1 hm with rfl | hm
      · obtain ⟨hs, hn, hv⟩ := Option.bind_eq_some_iff.1 hv
        have up := above_value b (pos m (List.mem_cons_self ..))
        have g := (Tree.total hv (.inl fun ys => (abs_nonneg _).trans (up ys)) (noted_spec hn fun _ h => absurd h List.not_mem_nil) (us := xs)).1
        exact Integrable.mono' g (leaf_measurable (slow_slow b).tame m m.k xs).aestronglyMeasurable (.of_forall fun v => up _)
      · exact covered_spec h (fun l hl => pos l (List.mem_cons_of_mem _ hl)) xs m hm
    · cases h

/-- Trees for the integrals over every draw and the ones inside it, the innermost first. -/
def _root_.QSym.Distribution.Cylinder.Program.traced (b : Bool) : Program → List (List Note × Tree) → Option (List (List Note × Tree))
  | .point _ _, Ts | .void, Ts => some Ts
  | .scale _ e, Ts => e.traced b Ts
  | .choose _ p q, Ts | .add p q, Ts => (p.traced b Ts).bind (q.traced b)
  | .draw w e, Ts => (e.traced b Ts).bind (covered b (e.leaves.map (.drawn w)))

theorem traced_spec {b : Bool} {f : Label → (ℕ → ℝ) → ℝ} (hf : Slow b f) : ∀ {e : Program} {Ts Us : List (List Note × Tree)}, e.Positive → e.traced b Ts = some Us →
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
#qsym_check_axioms traced_spec

/-- Why all integrals of the tests exist. -/
inductive Evidence where
  /-- The draws are between polynomials in the ones before them. -/
  | bounds
  /-- The draws have the moments that are needed. -/
  | moments (Ds : List Drawn)
  | trees (Ts : List (List Note × Tree))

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
