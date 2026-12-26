import QSym.DefiniteTerm
import QSym.CylinderData

/-!
Integrals over several variables, one after the other. The range of each
variable is cut into parts on which all conditions of the function are
decided, and an antiderivative is given for every part. The outermost
variable is the first one, so that everything can depend on it.
-/
set_option linter.unusedSectionVars false
noncomputable section
namespace QSym.RealTerm
variable [Values] [Knowledge] [Sound]

/-! Facts. -/

/-- The same with one more variable in front. -/
def Fact.up (f : Fact) : Fact := (f.1, f.2.up)
theorem Fact.up_holds (f : Fact) (x : ℝ) (us : List ℝ) : Fact.holds (x :: us) f.up ↔ Fact.holds us f := by
  unfold Fact.holds Fact.up; rw [Term.up_value]

/-- A fact with a reason: it is evident of another expression for the same number. -/
inductive Note where
  | as (g : Bound) (t e : Term) (N : Option Names)

def Note.fact : Note → Fact
  | .as g t _ _ => (g, t)

def Note.valid (hs : List Fact) : Note → Bool
  | .as g t e N => e.evident hs g && t.agrees hs N e

theorem Note.valid_spec {hs : List Fact} {xs : List ℝ} (h : ∀ f ∈ hs, Fact.holds xs f) : ∀ {n : Note}, n.valid hs = true → Fact.holds xs n.fact
  | .as g t e N, k => by
    obtain ⟨k1, k2⟩ := Bool.and_eq_true_iff.1 k
    show g.says (t.denote xs)
    rw [Term.agrees_value h k2]; exact Term.evident_spec h k1

/-- The facts with those of the notes. -/
def noted : List Note → List Fact → Option (List Fact)
  | [], hs => some hs
  | n :: ns, hs => bif n.valid hs then noted ns (n.fact :: hs) else none

theorem noted_spec {xs : List ℝ} : ∀ {ns : List Note} {hs ks : List Fact}, noted ns hs = some ks → (∀ f ∈ hs, Fact.holds xs f) → ∀ f ∈ ks, Fact.holds xs f
  | [], _, _, e, h => by cases e; exact h
  | n :: ns, hs, ks, e, h => by
    unfold noted at e
    rw [Bool.cond_eq_ite] at e
    split_ifs at e with v
    exact noted_spec e fun f hf => (List.mem_cons.1 hf).elim (fun e => e ▸ n.valid_spec h v) (h f)

/-- The sign of a number, by notes on the numbers in it. -/
theorem surely_noted (xs : List ℝ) (ns : List Note) (t : Term) (g : Bound) (h : ((noted ns []).any fun ks => t.evident ks g) = true) : g.says (t.denote xs) := by
  cases e : noted ns [] with
  | none => rw [e] at h; cases h
  | some ks =>
    rw [e] at h
    exact Term.evident_spec (noted_spec e fun _ h => absurd h List.not_mem_nil) h

/-! Functions that are given piece by piece, where all conditions are decided. -/

def Cond.decided (hs : List Fact) : Cond → Option Bool
  | .truth b => some b
  | .le a b => bif (b.minus a).evident hs .least then some true else bif (a.minus b).evident hs .above then some false else none
  | .lt a b => bif (b.minus a).evident hs .above then some true else bif (a.minus b).evident hs .least then some false else none
  | .not p => (p.decided hs).map (! ·)
  | .and p q => match p.decided hs with
    | some false => some false
    | some true => q.decided hs
    | none => match q.decided hs with
      | some false => some false
      | _ => none
  | .or p q => match p.decided hs with
    | some true => some true
    | some false => q.decided hs
    | none => match q.decided hs with
      | some true => some true
      | _ => none

theorem Cond.decided_spec {hs : List Fact} {xs : List ℝ} (h : ∀ f ∈ hs, Fact.holds xs f) : ∀ {p : Cond} {b : Bool}, p.decided hs = some b → p.holds xs = b
  | .truth _, _, e => by cases e; rfl
  | .le a b, _, e => by
    unfold decided at e
    rw [Bool.cond_eq_ite, Bool.cond_eq_ite] at e
    split_ifs at e with s t
    · cases e
      have := Term.evident_spec (g := .least) h s
      exact decide_eq_true (sub_nonneg.1 (Term.minus_value xs b a ▸ this))
    · cases e
      have := Term.evident_spec (g := .above) h t
      exact decide_eq_false (not_le.2 (sub_pos.1 (Term.minus_value xs a b ▸ this)))
  | .lt a b, _, e => by
    unfold decided at e
    rw [Bool.cond_eq_ite, Bool.cond_eq_ite] at e
    split_ifs at e with s t
    · cases e
      have := Term.evident_spec (g := .above) h s
      exact decide_eq_true (sub_pos.1 (Term.minus_value xs b a ▸ this))
    · cases e
      have := Term.evident_spec (g := .least) h t
      exact decide_eq_false (not_lt.2 (sub_nonneg.1 (Term.minus_value xs a b ▸ this)))
  | .not p, _, e => by
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 e
    exact congrArg (! ·) (decided_spec h hb)
  | .and p q, _, e => by
    show (p.holds xs && q.holds xs) = _
    unfold decided at e
    split at e
    · rename_i hp; cases e; rw [decided_spec h hp, Bool.false_and]
    · rename_i hp; rw [decided_spec h hp, Bool.true_and]; exact decided_spec h e
    · split at e
      · rename_i s; cases e; rw [decided_spec h s, Bool.and_false]
      · cases e
  | .or p q, _, e => by
    show (p.holds xs || q.holds xs) = _
    unfold decided at e
    split at e
    · rename_i hp; cases e; rw [decided_spec h hp, Bool.true_or]
    · rename_i hp; rw [decided_spec h hp, Bool.false_or]; exact decided_spec h e
    · split at e
      · rename_i s; cases e; rw [decided_spec h s, Bool.or_true]
      · cases e

/-- What the function is where the facts hold. -/
def Piece.under (hs : List Fact) : Piece → Option Term
  | .term t => some t
  | .mask p f => match p.decided hs with
    | some true => f.under hs
    | some false => some .zero
    | none => match f.under hs with
      | some .zero => some .zero
      | _ => none
  | .add f g => (f.under hs).bind fun s => (g.under hs).map s.plus
  | .mul f g => match f.under hs, g.under hs with
    | some .zero, _ => some .zero
    | _, some .zero => some .zero
    | some s, some u => some (s.times u)
    | _, _ => none

theorem Piece.under_value {hs : List Fact} {xs : List ℝ} (h : ∀ f ∈ hs, Fact.holds xs f) : ∀ {w : Piece} {t : Term}, w.under hs = some t → w.denote xs = t.denote xs
  | .term _, _, e => by cases e; rfl
  | .mask p f, t, e => by
    show (if p.holds xs = true then f.denote xs else 0) = _
    unfold under at e
    split at e
    · rename_i hp; rw [if_pos (Cond.decided_spec h hp)]; exact under_value h e
    · rename_i hp; cases e; rw [if_neg (by rw [Cond.decided_spec h hp]; exact Bool.false_ne_true)]; rfl
    · split at e
      · rename_i s
        cases e
        rw [show f.denote xs = 0 from under_value h s, ite_self]; rfl
      · cases e
  | .add f g, t, e => by
    obtain ⟨s, hs', e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 e
    rw [Term.plus_value, ← under_value h hs', ← under_value h hu]; rfl
  | .mul f g, t, e => by
    show f.denote xs * g.denote xs = _
    unfold under at e
    split at e
    · rename_i z; cases e; rw [show f.denote xs = 0 from under_value h z, zero_mul]; rfl
    · rename_i z _; cases e; rw [show g.denote xs = 0 from under_value h z, mul_zero]; rfl
    · rename_i hs' hu; cases e; rw [Term.times_value, ← under_value h hs', ← under_value h hu]
    · cases e
#qsym_check_axioms Piece.under_value

/-! The same, where a certificate says which conditions decide the value. -/

/-- A condition holds, or it does not. If one part of it is enough for this, the list says whether it is the first one. The rest of the list is for other conditions. -/
def Cond.tells (hs : List Fact) : Cond → Bool → List Bool → Option (List Bool)
  | .truth b, v, c => bif b == v then some c else none
  | .le a b, true, c => bif (b.minus a).evident hs .least then some c else none
  | .le a b, false, c => bif (a.minus b).evident hs .above then some c else none
  | .lt a b, true, c => bif (b.minus a).evident hs .above then some c else none
  | .lt a b, false, c => bif (a.minus b).evident hs .least then some c else none
  | .not p, v, c => p.tells hs (!v) c
  | .and p q, true, c => (p.tells hs true c).bind (q.tells hs true)
  | .and p q, false, b :: c => bif b then p.tells hs false c else q.tells hs false c
  | .and _ _, false, [] => none
  | .or p q, false, c => (p.tells hs false c).bind (q.tells hs false)
  | .or p q, true, b :: c => bif b then p.tells hs true c else q.tells hs true c
  | .or _ _, true, [] => none

private theorem told_if {α : Type} {b : Bool} {c r : α} (e : (bif b then some c else none) = some r) : b = true := by
  cases b
  · cases e
  · rfl

theorem Cond.told {hs : List Fact} {xs : List ℝ} (h : ∀ f ∈ hs, Fact.holds xs f) : ∀ {p : Cond} {v : Bool} {c r : List Bool}, p.tells hs v c = some r → p.holds xs = v
  | .truth b, v, _, _, e => eq_of_beq (told_if (b := b == v) e)
  | .le a b, true, _, _, e => decide_eq_true (sub_nonneg.1 (Term.minus_value xs b a ▸ Term.evident_spec (g := .least) h (told_if e)))
  | .le a b, false, _, _, e => decide_eq_false (not_le.2 (sub_pos.1 (Term.minus_value xs a b ▸ Term.evident_spec (g := .above) h (told_if e))))
  | .lt a b, true, _, _, e => decide_eq_true (sub_pos.1 (Term.minus_value xs b a ▸ Term.evident_spec (g := .above) h (told_if e)))
  | .lt a b, false, _, _, e => decide_eq_false (not_lt.2 (sub_nonneg.1 (Term.minus_value xs a b ▸ Term.evident_spec (g := .least) h (told_if e))))
  | .not p, v, c, r, e => by
    have := told h (p := p) (v := !v) (c := c) e
    show (!p.holds xs) = v
    rw [this, Bool.not_not]
  | .and p q, true, c, r, e => by
    obtain ⟨d, a, b⟩ := Option.bind_eq_some_iff.1 e
    show (p.holds xs && q.holds xs) = true
    rw [told h a, told h b]; rfl
  | .and p q, false, true :: c, r, e => by
    show (p.holds xs && q.holds xs) = false
    rw [told h (p := p) (v := false) (c := c) e, Bool.false_and]
  | .and p q, false, false :: c, r, e => by
    show (p.holds xs && q.holds xs) = false
    rw [told h (p := q) (v := false) (c := c) e, Bool.and_false]
  | .or p q, false, c, r, e => by
    obtain ⟨d, a, b⟩ := Option.bind_eq_some_iff.1 e
    show (p.holds xs || q.holds xs) = false
    rw [told h a, told h b]; rfl
  | .or p q, true, true :: c, r, e => by
    show (p.holds xs || q.holds xs) = true
    rw [told h (p := p) (v := true) (c := c) e, Bool.true_or]
  | .or p q, true, false :: c, r, e => by
    show (p.holds xs || q.holds xs) = true
    rw [told h (p := q) (v := true) (c := c) e, Bool.or_true]

/-- What decides the value of a function. -/
inductive Way where
  /-- All conditions, one after the other. -/
  | all
  /-- The condition holds. -/
  | holds (c : List Bool) (y : Way)
  /-- The condition does not hold. -/
  | fails (c : List Bool)
  /-- The function is zero, whether the condition holds or not. -/
  | inside (y : Way)
  /-- The first or the second factor is zero. -/
  | first (y : Way)
  | second (y : Way)
  | both (y z : Way)

def Piece.along (hs : List Fact) : Piece → Way → Option Term
  | .mask p f, .holds c y => match p.tells hs true c with
    | some _ => f.along hs y
    | none => none
  | .mask p _, .fails c => match p.tells hs false c with
    | some _ => some .zero
    | none => none
  | .mask _ f, .inside y => match f.along hs y with
    | some .zero => some .zero
    | _ => none
  | .mul f _, .first y => match f.along hs y with
    | some .zero => some .zero
    | _ => none
  | .mul _ g, .second y => match g.along hs y with
    | some .zero => some .zero
    | _ => none
  | .mul f g, .both y z => (f.along hs y).bind fun s => (g.along hs z).map s.times
  | .add f g, .both y z => (f.along hs y).bind fun s => (g.along hs z).map s.plus
  | w, .all => w.under hs
  | _, _ => none

theorem Piece.along_value {hs : List Fact} {xs : List ℝ} (h : ∀ f ∈ hs, Fact.holds xs f) : ∀ {y : Way} {w : Piece} {t : Term}, w.along hs y = some t → w.denote xs = t.denote xs := by
  have guard : ∀ {p : Cond} {f : Piece}, (Piece.mask p f).denote xs = if p.holds xs = true then f.denote xs else 0 := rfl
  intro y
  induction y with
  | all => intro w t e; cases w <;> exact under_value h e
  | holds c y ih =>
    intro w t e
    cases w with
    | mask p f =>
      unfold along at e
      split at e
      · rename_i s; rw [guard, if_pos (Cond.told h s)]; exact ih e
      · cases e
    | _ => cases e
  | fails c =>
    intro w t e
    cases w with
    | mask p f =>
      unfold along at e
      split at e
      · rename_i s
        cases e
        rw [guard, if_neg (by rw [Cond.told h s]; exact Bool.false_ne_true)]; rfl
      · cases e
    | _ => cases e
  | inside y ih =>
    intro w t e
    cases w with
    | mask p f =>
      unfold along at e
      split at e
      · rename_i s
        cases e
        rw [guard, show f.denote xs = 0 from ih s, ite_self]; rfl
      · cases e
    | _ => cases e
  | first y ih =>
    intro w t e
    cases w with
    | mul f g =>
      unfold along at e
      split at e
      · rename_i s
        cases e
        show f.denote xs * g.denote xs = _
        rw [show f.denote xs = 0 from ih s, zero_mul]; rfl
      · cases e
    | _ => cases e
  | second y ih =>
    intro w t e
    cases w with
    | mul f g =>
      unfold along at e
      split at e
      · rename_i s
        cases e
        show f.denote xs * g.denote xs = _
        rw [show g.denote xs = 0 from ih s, mul_zero]; rfl
      · cases e
    | _ => cases e
  | both y z ihy ihz =>
    intro w t e
    cases w with
    | mul f g =>
      obtain ⟨s, hs', e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 e
      rw [Term.times_value, ← ihy hs', ← ihz hu]; rfl
    | add f g =>
      obtain ⟨s, hs', e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 e
      rw [Term.plus_value, ← ihy hs', ← ihz hu]; rfl
    | _ => cases e
#qsym_check_axioms Piece.along_value

end QSym.RealTerm

namespace QSym.Distribution.Cells
open MeasureTheory Set Filter Topology
open RealTerm
open Range (Between start stop Integral)
open Cylinder (over Good peel over_zero piece_measurable front_measurable)
variable [Values] [Knowledge] [Sound]

/-! Integrals over one variable after the other. -/

/-- What is known of a function: it is not negative, or its integral over the next variables exists. -/
def Fits (h : List ℝ → ℝ) (n : ℕ) (xs : List ℝ) : Prop := (∀ ys, 0 ≤ h ys) ∨ Good n h xs

/-- The variables in front of others, of which the last one is in a part of the line. -/
theorem gather {k : ℕ} {h : List ℝ → ℝ} {xs : List ℝ} {v : ℝ} (m : Measurable fun u : Fin (k + 1) → ℝ => h (List.ofFn u ++ xs)) (f : Fits h (k + 1) xs)
    (i : ∀ᵐ y, Good k h (y :: xs)) (j : Integral (fun y => over k h (y :: xs)) univ v) : Good (k + 1) h xs ∧ over (k + 1) h xs = v := by
  refine f.elim (fun pos => ?_) fun g => ⟨g, (peel g).2.2.trans (setIntegral_univ.symm.trans j.2)⟩
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) (Fin.last k)
  let g : ℝ × (Fin k → ℝ) → ℝ := fun p => h (List.ofFn p.2 ++ p.1 :: xs)
  have mp : MeasurePreserving e := volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) (Fin.last k)
  have same : (fun v : Fin (k + 1) → ℝ => h (List.ofFn v ++ xs)) = g ∘ e := by
    funext v
    show h _ = h (List.ofFn (fun j => v ((Fin.last k).succAbove j)) ++ v (Fin.last k) :: xs)
    rw [List.ofFn_succ', List.concat_eq_append, List.append_assoc]
    simp [Fin.succAbove_last]
  have mg : Measurable g := by
    have : g = (fun u : Fin (k + 1) → ℝ => h (List.ofFn u ++ xs)) ∘ e.symm := by rw [same]; funext p; simp
    rw [this]; exact m.comp e.symm.measurable
  have hg : Integrable g (volume.prod volume) := by
    refine (integrable_prod_iff mg.aestronglyMeasurable).2 ⟨i, ?_⟩
    have n : (fun y => ∫ u, ‖g (y, u)‖) = fun y => over k h (y :: xs) := funext fun y => integral_congr_ae (.of_forall fun u => Real.norm_of_nonneg (pos _))
    rw [n]; exact integrableOn_univ.1 j.1
  have good : Good (k + 1) h xs := by
    unfold Good; rw [same]; exact (mp.integrable_comp_emb e.measurableEmbedding).2 hg
  exact ⟨good, (peel good).2.2.trans (setIntegral_univ.symm.trans j.2)⟩

theorem piece_front_measurable (w : Piece) (k : ℕ) (xs : List ℝ) : Measurable fun u : Fin k → ℝ => w.denote (List.ofFn u ++ xs) :=
  piece_measurable (ρ := fun u : Fin k → ℝ => List.ofFn u ++ xs) (front_measurable k xs) w

/-- A denominator in an antiderivative that is zero at an end, and whether it is positive in the range. The functions are listed for the comparison with zero. -/
structure Pole where
  b : Term
  up : Bool
  N : Option Names

/-- How the integrals over some variables are found. -/
inductive Tree where
  /-- No variable is left. -/
  | leaf (y : Way)
  /-- The function is zero in this part. -/
  | void (ns : List Note) (y : Way)
  /-- More facts are used. -/
  | note (ns : List Note) (T : Tree)
  /-- The range of the variable is cut in two at a number. -/
  | cut (e : Term) (a b : Tree)
  /-- In all of its range the variable has this antiderivative. The functions in it are listed for the comparison of the derivative. -/
  | whole (ns : List Note) (F : Term) (N : Option Names) (T : Tree)
  /-- The same, where denominators are zero at the lower end or at the upper one. -/
  | sharp (ns : List Note) (F : Term) (N : Option Names) (T : Tree) (l r : List Pole)
  /-- The range is infinite in one direction, and what is integrated is a sum of a derivative and of functions whose integrals over it are known. -/
  | known (ns : List Note) (F : Term) (N : Option Names) (T : Tree) (l r : List Pole) (ds : List (Term × Definite))
  /-- The value is written in another way. -/
  | same (N : Option Names) (v : Term) (T : Tree)
  /-- Before all others, the variable `p` is replaced by a line in it, which is the last one to be integrated. See `Tree.result`. -/
  | line (p : ℕ) (r : Term) (T : Tree)

/-- What holds of a variable in its range. -/
def within (lo hi : Option Term) : List Fact :=
  (match lo with | some l => [(.above, (Term.atom 0).minus l.up)] | none => []) ++ (match hi with | some h => [(.above, h.up.minus (.atom 0))] | none => [])

/-- More variables in front. -/
def ups : ℕ → Fact → Fact
  | 0, f => f
  | k + 1, f => (ups k f).up

/-- The ends are in order. -/
def proper (hs : List Fact) : Option Term → Option Term → Bool
  | some l, some h => (h.minus l).evident hs .above
  | _, _ => true
def ordered (hs : List Fact) : Option Term → Option Term → Bool
  | some l, some h => (h.minus l).evident hs .least
  | _, _ => true

/-- The limits of an antiderivative at the ends. -/
def endAt (up : Bool) (hs : List Fact) (F : Term) : Option Term → Option Term
  | some e => bif F.breaks.all fun p => (p.at e).evident hs .apart then some (F.at e) else none
  | none => F.limit up hs

def Pole.right (ks hs : List Fact) (e : Term) (z : Pole) : Bool :=
  z.b.fine hs e && (z.b.at e).agrees hs z.N .zero && (bif z.up then z.b else z.b.negate).evident ks .above
/-- With denominators that are zero there. -/
def sharpAt (up : Bool) (ks hs : List Fact) (F : Term) (zs : List Pole) : Option Term → Option Term
  | some e => bif zs.all (Pole.right ks hs e) then F.near (zs.map fun z => (z.b, z.up)) hs e else none
  | none => F.limit up hs

/-- The value of an integral over `n` variables, of which the last one is in a range. -/
def Tree.value (w : Piece) : Tree → ℕ → List Fact → Option Term → Option Term → Option Term
  | .leaf y, 0, hs, _, _ => w.along hs y
  | .leaf _, _ + 1, _, _, _ => none
  | .void _ _, 0, _, _, _ => none
  | .void ns y, k + 1, hs, lo, hi => (noted ns (within lo hi ++ hs.map Fact.up)).bind fun ks => match w.along (ks.map (ups k)) y with
    | some .zero => some .zero
    | _ => none
  | .note ns T, n, hs, lo, hi => (noted ns hs).bind fun hs => T.value w n hs lo hi
  | .cut _ _ _, 0, _, _, _ => none
  | .cut e a b, k + 1, hs, lo, hi => bif ordered hs lo (some e) && ordered hs (some e) hi then
      (a.value w (k + 1) hs lo (some e)).bind fun u => (b.value w (k + 1) hs (some e) hi).map u.plus else none
  | .whole _ _ _ _, 0, _, _, _ => none
  | .whole ns F N T, k + 1, hs, lo, hi => bif ordered hs lo hi then
      (noted ns (within lo hi ++ hs.map Fact.up)).bind fun ks => (T.value w k ks none none).bind fun v =>
        bif (F.poles.all fun p => p.evident ks .apart) && F.diff.agrees ks N v then
          (endAt false hs F lo).bind fun A => (endAt true hs F hi).map fun B => B.minus A else none
    else none
  | .sharp _ _ _ _ _ _, 0, _, _, _ => none
  | .sharp ns F N T l r, k + 1, hs, lo, hi => bif proper hs lo hi then
      (noted ns (within lo hi ++ hs.map Fact.up)).bind fun ks => (T.value w k ks none none).bind fun v =>
        bif (F.poles.all fun p => p.evident ks .apart) && F.diff.agrees ks N v then
          (sharpAt false ks hs F l lo).bind fun A => (sharpAt true ks hs F r hi).map fun B => B.minus A else none
    else none
  | .known _ _ _ _ _ _ _, 0, _, _, _ => none
  | .known ns F N T l r ds, k + 1, hs, lo, hi => (distance lo hi).bind fun y => (noted ns (within lo hi ++ hs.map Fact.up)).bind fun ks => (T.value w k ks none none).bind fun v =>
      bif ((F.poles.all fun p => p.evident ks .apart) && ds.all fun d => d.2.valid hs) && (F.diff.plus (bodies y ds)).agrees ks N v then
        (sharpAt false ks hs F l lo).bind fun A => (sharpAt true ks hs F r hi).map fun B => (B.minus A).plus (totals ds) else none
  | .same N v T, n, hs, lo, hi => (T.value w n hs lo hi).bind fun u => bif u.agrees hs N v then some v else none
  | .line _ _ _, _, _, _, _ => none

/-- What this says. -/
def Worth (w : Piece) (us : List ℝ) (v : Term) (lo hi : Option Term) : ℕ → Prop
  | 0 => w.denote us = v.denote us
  | k + 1 => (∀ᵐ x, x ∈ Between (lo.map (Term.denote us)) (hi.map (Term.denote us)) → Good k w.denote (x :: us)) ∧
      Integral (fun x => over k w.denote (x :: us)) (Between (lo.map (Term.denote us)) (hi.map (Term.denote us))) (v.denote us)

theorem Worth.of_eq {w : Piece} {us : List ℝ} {u v : Term} (e : u.denote us = v.denote us) {lo hi : Option Term} : ∀ {n : ℕ}, Worth w us u lo hi n → Worth w us v lo hi n
  | 0, h => Eq.trans h e
  | _ + 1, h => ⟨h.1, e ▸ h.2⟩

theorem within_holds {lo hi : Option Term} {x : ℝ} {us : List ℝ} (h : x ∈ Between (lo.map (Term.denote us)) (hi.map (Term.denote us))) : ∀ f ∈ within lo hi, Fact.holds (x :: us) f := by
  intro f hf
  rcases List.mem_append.1 hf with hf | hf
  · cases lo with
    | none => cases hf
    | some l =>
      rw [List.mem_singleton.1 hf]
      show 0 < Term.denote (x :: us) _
      rw [Term.minus_value, Term.up_value]; exact sub_pos.2 (h.1 _ rfl)
  · cases hi with
    | none => cases hf
    | some l =>
      rw [List.mem_singleton.1 hf]
      show 0 < Term.denote (x :: us) _
      rw [Term.minus_value, Term.up_value]; exact sub_pos.2 (h.2 _ rfl)

theorem ups_holds {us : List ℝ} (f : Fact) : ∀ {k : ℕ} (u : Fin k → ℝ), Fact.holds us f → Fact.holds (List.ofFn u ++ us) (ups k f)
  | 0, u, h => by rw [List.ofFn_zero]; exact h
  | k + 1, u, h => by
    rw [List.ofFn_succ, List.cons_append]
    exact (Fact.up_holds _ _ _).2 (ups_holds f (fun i => u i.succ) h)

theorem inside_holds {hs : List Fact} {us : List ℝ} (h : ∀ f ∈ hs, Fact.holds us f) {lo hi : Option Term} {x : ℝ}
    (hx : x ∈ Between (lo.map (Term.denote us)) (hi.map (Term.denote us))) : ∀ f ∈ within lo hi ++ hs.map Fact.up, Fact.holds (x :: us) f := fun f hf => by
  rcases List.mem_append.1 hf with hf | hf
  · exact within_holds hx f hf
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
    exact (Fact.up_holds g x us).2 (h g hg)

/-- An antiderivative is continuous at an end. -/
theorem endAt_near {hs : List Fact} {us : List ℝ} (h : ∀ f ∈ hs, Fact.holds us f) {F V e : Term} {b : Bool} (k : endAt b hs F (some e) = some V) :
    Tendsto (fun x => F.denote (x :: us)) (𝓝 (e.denote us)) (𝓝 (V.denote us)) := by
  simp only [endAt, Bool.cond_eq_ite] at k
  split_ifs at k with s
  cases k
  have a := Term.breaks_value us (x := e.denote us) (t := F) fun p hp => by
    have := Term.evident_spec h (List.all_eq_true.1 s p hp)
    rw [show Bound.apart.says _ = (_ ≠ (0 : ℝ)) from rfl, Term.at_value] at this; exact this
  rw [Term.at_value]; exact a.tendsto

theorem endAt_value {hs : List Fact} {us : List ℝ} (h : ∀ f ∈ hs, Fact.holds us f) {F V : Term} : ∀ {e : Option Term},
    (endAt false hs F e = some V → Tendsto (fun x => F.denote (x :: us)) (start (e.map (Term.denote us))) (𝓝 (V.denote us))) ∧
    (endAt true hs F e = some V → Tendsto (fun x => F.denote (x :: us)) (stop (e.map (Term.denote us))) (𝓝 (V.denote us)))
  | none => ⟨fun k => Term.limit_value h k, fun k => Term.limit_value h k⟩
  | some _ => ⟨fun k => (endAt_near h k).mono_left nhdsWithin_le_nhds, fun k => (endAt_near h k).mono_left nhdsWithin_le_nhds⟩

theorem sharpAt_value {hs ks : List Fact} {us : List ℝ} (h : ∀ f ∈ hs, Fact.holds us f) {F V : Term} {lo hi : Option Term}
    (k : ∀ x ∈ Between (lo.map (Term.denote us)) (hi.map (Term.denote us)), ∀ f ∈ ks, Fact.holds (x :: us) f)
    (o : ∀ a b, lo.map (Term.denote us) = some a → hi.map (Term.denote us) = some b → a < b) {zs : List Pole} :
    (sharpAt false ks hs F zs lo = some V → Tendsto (fun x => F.denote (x :: us)) (start (lo.map (Term.denote us))) (𝓝 (V.denote us))) ∧
    (sharpAt true ks hs F zs hi = some V → Tendsto (fun x => F.denote (x :: us)) (stop (hi.map (Term.denote us))) (𝓝 (V.denote us))) := by
  have c : ∀ {b : Bool} {e : Term} {l : Filter ℝ}, l ≤ 𝓝 (e.denote us) → (∀ᶠ x in l, x ∈ Between (lo.map (Term.denote us)) (hi.map (Term.denote us))) → sharpAt b ks hs F zs (some e) = some V →
      Tendsto (fun x => F.denote (x :: us)) l (𝓝 (V.denote us)) := fun {b e l} hl near e' => by
    simp only [sharpAt, Bool.cond_eq_ite] at e'
    split_ifs at e' with s
    refine Term.near_value h hl (fun z hz => ?_) e'
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
    obtain ⟨s, t⟩ := Bool.and_eq_true_iff.1 (List.all_eq_true.1 s p hp)
    obtain ⟨f, z⟩ := Bool.and_eq_true_iff.1 s
    have lim := Term.fine_value h hl f
    rw [Term.agrees_value h z, show Term.zero.denote us = 0 from rfl] at lim
    dsimp only
    cases hu : p.up with
    | true =>
      rw [hu] at t
      exact tendsto_nhdsWithin_iff.2 ⟨lim, near.mono fun x hx => Term.evident_spec (g := .above) (k x hx) t⟩
    | false =>
      rw [hu] at t
      exact tendsto_nhdsWithin_iff.2 ⟨lim, near.mono fun x hx => by
        have := Term.evident_spec (g := .above) (k x hx) t
        rw [show Bound.above.says ((bif false then p.b else p.b.negate).denote (x :: us)) = (0 < p.b.negate.denote (x :: us)) from rfl, Term.negate_value] at this
        exact neg_pos.1 this⟩
  constructor
  · cases lo with
    | none => exact fun e => Term.limit_value h e
    | some e =>
      refine c nhdsWithin_le_nhds ?_
      cases hi with
      | none => exact eventually_mem_nhdsWithin.mono fun x hx => ⟨fun a ha => by cases ha; exact hx, fun b hb => by cases hb⟩
      | some d => exact Filter.mem_of_superset (Ioo_mem_nhdsGT (o _ _ rfl rfl)) fun x hx => ⟨fun a ha => by cases ha; exact hx.1, fun b hb => by cases hb; exact hx.2⟩
  · cases hi with
    | none => exact fun e => Term.limit_value h e
    | some e =>
      refine c nhdsWithin_le_nhds ?_
      cases lo with
      | none => exact eventually_mem_nhdsWithin.mono fun x hx => ⟨fun a ha => (by cases ha), fun b hb => by cases hb; exact hx⟩
      | some d => exact Filter.mem_of_superset (Ioo_mem_nhdsLT (o _ _ rfl rfl)) fun x hx => ⟨fun a ha => by cases ha; exact hx.1, fun b hb => by cases hb; exact hx.2⟩

private theorem unbounded (us : List ℝ) : Between ((none : Option Term).map (Term.denote us)) ((none : Option Term).map (Term.denote us)) = univ := Range.between_none

/-- The ends are in order. -/
theorem proper_value {hs : List Fact} {us : List ℝ} (h : ∀ f ∈ hs, Fact.holds us f) {lo hi : Option Term} (p : proper hs lo hi = true) (a b : ℝ)
    (ha : lo.map (Term.denote us) = some a) (hb : hi.map (Term.denote us) = some b) : a < b := by
  obtain ⟨l, rfl, rfl⟩ := Option.map_eq_some_iff.1 ha
  obtain ⟨l', rfl, rfl⟩ := Option.map_eq_some_iff.1 hb
  have := Term.evident_spec (g := .above) h p
  exact sub_pos.1 (Term.minus_value us l' l ▸ this)

/-- They are the same number, or in order. -/
theorem ordered_value {hs : List Fact} {us : List ℝ} (h : ∀ f ∈ hs, Fact.holds us f) {lo hi : Option Term} (o : ordered hs lo hi = true) :
    (∃ l r, lo = some l ∧ hi = some r ∧ l.denote us = r.denote us) ∨ ∀ a b, lo.map (Term.denote us) = some a → hi.map (Term.denote us) = some b → a < b := by
  cases lo with
  | none => exact .inr fun a b ha => by cases ha
  | some l => cases hi with
    | none => exact .inr fun a b _ hb => by cases hb
    | some r =>
      have := Term.evident_spec (g := .least) h o
      have le : l.denote us ≤ r.denote us := sub_nonneg.1 (Term.minus_value us r l ▸ this)
      rcases le.eq_or_lt with e | e
      · exact .inl ⟨l, r, rfl, rfl, e⟩
      · exact .inr fun a b ha hb => by cases ha; cases hb; exact e

/-- An integral over nothing. -/
theorem Worth.empty {w : Piece} {us : List ℝ} {v l r : Term} (e : l.denote us = r.denote us) (z : v.denote us = 0) (k : ℕ) : Worth w us v (some l) (some r) (k + 1) := by
  have b : Between ((some l).map (Term.denote us)) ((some r).map (Term.denote us)) = ∅ :=
    eq_empty_of_forall_not_mem fun x hx => absurd ((hx.1 _ rfl).trans (hx.2 _ rfl)) (e ▸ lt_irrefl _)
  unfold Worth
  rw [b, z]
  exact ⟨.of_forall fun _ hx => absurd hx (not_mem_empty _), integrableOn_empty, by simp⟩

/-- What an integral over the other variables gives at a number of the first one. -/
theorem inner_value {w : Piece} {k : ℕ} {us : List ℝ} {g : Term} {x : ℝ} (f : Fits w.denote k (x :: us)) (i : Worth w (x :: us) g none none k) :
    Good k w.denote (x :: us) ∧ over k w.denote (x :: us) = g.denote (x :: us) := by
  cases k with
  | zero =>
    refine ⟨?_, (over_zero _ _).trans i⟩
    unfold Good; exact Integrable.of_finite
  | succ j =>
    obtain ⟨i1, i2⟩ := i
    rw [unbounded] at i1 i2
    exact gather (piece_front_measurable w (j + 1) _) f (i1.mono fun y hy => hy trivial) i2

/-- The integral by an antiderivative and its limits. -/
theorem limits_value {w : Piece} {k : ℕ} {lo hi : Option Term} {us : List ℝ} {g : Term} {S : ℝ → ℝ} {A B : ℝ} (f : Fits w.denote (k + 1) us)
    (o : ∀ a b, lo.map (Term.denote us) = some a → hi.map (Term.denote us) = some b → a < b)
    (inner : ∀ x ∈ Between (lo.map (Term.denote us)) (hi.map (Term.denote us)), Fits w.denote k (x :: us) → Good k w.denote (x :: us) ∧ over k w.denote (x :: us) = g.denote (x :: us))
    (d : ∀ x ∈ Between (lo.map (Term.denote us)) (hi.map (Term.denote us)), HasDerivAt S (g.denote (x :: us)) x)
    (hA : Tendsto S (start (lo.map (Term.denote us))) (𝓝 A)) (hB : Tendsto S (stop (hi.map (Term.denote us))) (𝓝 B)) :
    (∀ᵐ x, x ∈ Between (lo.map (Term.denote us)) (hi.map (Term.denote us)) → Good k w.denote (x :: us)) ∧
      Integral (fun x => over k w.denote (x :: us)) (Between (lo.map (Term.denote us)) (hi.map (Term.denote us))) (B - A) := by
  have almost : ∀ᵐ x, Fits w.denote k (x :: us) := f.elim (fun p => .of_forall fun _ => .inl p) fun i => (peel i).1.mono fun _ => .inr
  have same : (fun x => over k w.denote (x :: us)) =ᵐ[volume.restrict (Between (lo.map (Term.denote us)) (hi.map (Term.denote us)))] fun x => g.denote (x :: us) :=
    (ae_restrict_iff' (Range.between_measurable _ _)).2 (almost.mono fun x a hx => (inner x hx a).2)
  have fit : Range.Fit (fun x => g.denote (x :: us)) (Between (lo.map (Term.denote us)) (hi.map (Term.denote us))) :=
    f.imp (fun p x hx => (integral_nonneg fun u => p _).trans_eq (inner x hx (.inl p)).2) fun i => (peel i).2.1.integrableOn.congr_fun_ae same
  have i := Range.antiderivative o d fit hA hB
  exact ⟨almost.mono fun x a hx => (inner x hx a).1, i.1.congr_fun_ae same.symm, (integral_congr_ae same).trans i.2⟩

theorem whole_value {w : Piece} {k : ℕ} {ks : List Fact} {lo hi : Option Term} {us : List ℝ} {F g A B : Term} {N : Option Names} (f : Fits w.denote (k + 1) us)
    (o : ∀ a b, lo.map (Term.denote us) = some a → hi.map (Term.denote us) = some b → a < b)
    (facts : ∀ x ∈ Between (lo.map (Term.denote us)) (hi.map (Term.denote us)), ∀ f ∈ ks, Fact.holds (x :: us) f)
    (inner : ∀ x ∈ Between (lo.map (Term.denote us)) (hi.map (Term.denote us)), Fits w.denote k (x :: us) → Good k w.denote (x :: us) ∧ over k w.denote (x :: us) = g.denote (x :: us))
    (a : ((F.poles.all fun p => p.evident ks .apart) && F.diff.agrees ks N g) = true)
    (hA : Tendsto (fun x => F.denote (x :: us)) (start (lo.map (Term.denote us))) (𝓝 (A.denote us)))
    (hB : Tendsto (fun x => F.denote (x :: us)) (stop (hi.map (Term.denote us))) (𝓝 (B.denote us))) : Worth w us (B.minus A) lo hi (k + 1) := by
  obtain ⟨a1, a2⟩ := Bool.and_eq_true_iff.1 a
  have d : ∀ x ∈ Between (lo.map (Term.denote us)) (hi.map (Term.denote us)), HasDerivAt (fun x => F.denote (x :: us)) (g.denote (x :: us)) x := fun x hx => by
    have fs := facts x hx
    rw [← Term.agrees_value fs a2]
    exact Term.diff_value us fun p hp => Term.evident_spec fs (List.all_eq_true.1 a1 p hp)
  obtain ⟨i, j⟩ := limits_value f o inner d hA hB
  exact ⟨i, by rw [Term.minus_value]; exact j⟩

private theorem half_line {lo hi : Option Term} {y : Term} (e : distance lo hi = some y) {us : List ℝ} (a b : ℝ) (ha : lo.map (Term.denote us) = some a) (hb : hi.map (Term.denote us) = some b) : a < b := by
  cases lo with
  | none => cases ha
  | some => cases hi with
    | none => cases hb
    | some => cases e

/-- The same beside sums with a known integral. -/
theorem known_value {w : Piece} {k : ℕ} {hs ks : List Fact} {lo hi : Option Term} {us : List ℝ} {y F g A B : Term} {ds : List (Term × Definite)} {N : Option Names} (f : Fits w.denote (k + 1) us)
    (h : ∀ f ∈ hs, Fact.holds us f) (e : distance lo hi = some y)
    (facts : ∀ x ∈ Between (lo.map (Term.denote us)) (hi.map (Term.denote us)), ∀ f ∈ ks, Fact.holds (x :: us) f)
    (inner : ∀ x ∈ Between (lo.map (Term.denote us)) (hi.map (Term.denote us)), Fits w.denote k (x :: us) → Good k w.denote (x :: us) ∧ over k w.denote (x :: us) = g.denote (x :: us))
    (a : (((F.poles.all fun p => p.evident ks .apart) && ds.all fun d => d.2.valid hs) && (F.diff.plus (bodies y ds)).agrees ks N g) = true)
    (hA : Tendsto (fun x => F.denote (x :: us)) (start (lo.map (Term.denote us))) (𝓝 (A.denote us)))
    (hB : Tendsto (fun x => F.denote (x :: us)) (stop (hi.map (Term.denote us))) (𝓝 (B.denote us))) : Worth w us ((B.minus A).plus (totals ds)) lo hi (k + 1) := by
  obtain ⟨a, a3⟩ := Bool.and_eq_true_iff.1 a
  obtain ⟨a1, a2⟩ := Bool.and_eq_true_iff.1 a
  obtain ⟨S, A', B', t, d, hA', hB'⟩ := totals_value h e a2
  have d' : ∀ x ∈ Between (lo.map (Term.denote us)) (hi.map (Term.denote us)), HasDerivAt (fun x => F.denote (x :: us) + S x) (g.denote (x :: us)) x := fun x hx => by
    have fs := facts x hx
    rw [← Term.agrees_value fs a3, Term.plus_value]
    exact (Term.diff_value us fun p hp => Term.evident_spec fs (List.all_eq_true.1 a1 p hp)).add (d x hx)
  obtain ⟨i, j⟩ := limits_value f (half_line e) inner d' (hA.add hA') (hB.add hB')
  exact ⟨i, by rw [Term.plus_value, Term.minus_value, ← t, ← add_sub_add_comm]; exact j⟩

theorem Tree.value_spec {w : Piece} : ∀ {T : Tree} {n : ℕ} {hs : List Fact} {lo hi : Option Term} {v : Term},
    T.value w n hs lo hi = some v → ∀ {us : List ℝ}, Fits w.denote n us → (∀ f ∈ hs, Fact.holds us f) → Worth w us v lo hi n := by
  intro T
  induction T with
  | leaf y =>
    intro n hs lo hi v e us f h
    cases n with
    | zero => exact Piece.along_value h e
    | succ => cases e
  | void ns y =>
    intro n hs lo hi v e us f h
    cases n with
    | zero => cases e
    | succ k =>
      obtain ⟨ks, hk, e⟩ := Option.bind_eq_some_iff.1 e
      split at e
      swap
      · cases e
      rename_i z
      cases e
      have dead : ∀ x ∈ Between (lo.map (Term.denote us)) (hi.map (Term.denote us)), ∀ u : Fin k → ℝ, w.denote (List.ofFn u ++ x :: us) = 0 := fun x hx u =>
        Piece.along_value (t := .zero) (fun f hf => by
          obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
          exact ups_holds g u (noted_spec hk (inside_holds h hx) g hg)) z
      refine ⟨.of_forall fun x hx => ?_, ?_, ?_⟩
      · unfold Good; simp only [dead x hx]; exact integrable_zero _ _ _
      · refine (integrableOn_zero (s := Between _ _)).congr_fun (fun x hx => ?_) (Range.between_measurable _ _)
        unfold over; simp only [dead x hx, integral_zero]
      · rw [setIntegral_congr_fun (g := fun _ => 0) (Range.between_measurable _ _) (fun x hx => by dsimp only; unfold over; simp only [dead x hx, integral_zero]), integral_zero]; rfl
  | note ns T ih =>
    intro n hs lo hi v e us f h
    obtain ⟨ks, hk, e⟩ := Option.bind_eq_some_iff.1 e
    exact ih e f (noted_spec hk h)
  | cut c a b iha ihb =>
    intro n hs lo hi v e us f h
    cases n with
    | zero => cases e
    | succ k =>
      unfold value at e
      rw [Bool.cond_eq_ite] at e
      split_ifs at e with o
      obtain ⟨o1, o2⟩ := Bool.and_eq_true_iff.1 o
      obtain ⟨u, hu, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨u', hu', rfl⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨g1, i1⟩ := iha hu f h
      obtain ⟨g2, i2⟩ := ihb hu' f h
      refine ⟨?_, ?_⟩
      · have n : ∀ᵐ x : ℝ, x ≠ c.denote us := by simp [ae_iff, measure_singleton]
        filter_upwards [g1, g2, n] with x h1 h2 hx hm
        rcases lt_or_gt_of_ne hx with l | l
        · exact h1 ⟨hm.1, fun b hb => by cases hb; exact l⟩
        · exact h2 ⟨fun a ha => by cases ha; exact l, hm.2⟩
      · rw [Term.plus_value]
        refine Integral.cut (fun a ha => ?_) (fun b hb => ?_) i1 i2
        · obtain ⟨l, rfl, rfl⟩ := Option.map_eq_some_iff.1 ha
          have := Term.evident_spec (g := .least) h o1
          exact sub_nonneg.1 (Term.minus_value us c l ▸ this)
        · obtain ⟨l, rfl, rfl⟩ := Option.map_eq_some_iff.1 hb
          have := Term.evident_spec (g := .least) h o2
          exact sub_nonneg.1 (Term.minus_value us l c ▸ this)
  | whole ns F N T ih =>
    intro n hs lo hi v e us f h
    cases n with
    | zero => cases e
    | succ k =>
      unfold value at e
      rw [Bool.cond_eq_ite] at e
      split_ifs at e with p
      obtain ⟨ks, hk, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨g, hg, e⟩ := Option.bind_eq_some_iff.1 e
      rw [Bool.cond_eq_ite] at e
      split_ifs at e with a
      obtain ⟨A, hA, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨B, hB, rfl⟩ := Option.map_eq_some_iff.1 e
      rcases ordered_value h p with ⟨l, r, rfl, rfl, z⟩ | o
      · have eA := endAt_near h hA
        rw [z] at eA
        exact .empty z (by rw [Term.minus_value, tendsto_nhds_unique (endAt_near h hB) eA, sub_self]) k
      · exact whole_value f o (fun x hx => noted_spec hk (inside_holds h hx)) (fun x hx f => inner_value f (ih hg f (noted_spec hk (inside_holds h hx)))) a
          ((endAt_value h).1 hA) ((endAt_value h).2 hB)
  | sharp ns F N T l r ih =>
    intro n hs lo hi v e us f h
    cases n with
    | zero => cases e
    | succ k =>
      unfold value at e
      rw [Bool.cond_eq_ite] at e
      split_ifs at e with p
      obtain ⟨ks, hk, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨g, hg, e⟩ := Option.bind_eq_some_iff.1 e
      rw [Bool.cond_eq_ite] at e
      split_ifs at e with a
      obtain ⟨A, hA, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨B, hB, rfl⟩ := Option.map_eq_some_iff.1 e
      have facts := fun x hx => noted_spec hk (inside_holds h (x := x) hx)
      exact whole_value f (proper_value h p) facts (fun x hx f => inner_value f (ih hg f (facts x hx))) a
        ((sharpAt_value h facts (proper_value h p)).1 hA) ((sharpAt_value h facts (proper_value h p)).2 hB)
  | known ns F N T l r ds ih =>
    intro n hs lo hi v e us f h
    cases n with
    | zero => cases e
    | succ k =>
      obtain ⟨y, hy, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨ks, hk, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨g, hg, e⟩ := Option.bind_eq_some_iff.1 e
      rw [Bool.cond_eq_ite] at e
      split_ifs at e with a
      obtain ⟨A, hA, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨B, hB, rfl⟩ := Option.map_eq_some_iff.1 e
      have facts := fun x hx => noted_spec hk (inside_holds h (x := x) hx)
      exact known_value f h hy facts (fun x hx f => inner_value f (ih hg f (facts x hx))) a
        ((sharpAt_value h facts (half_line hy)).1 hA) ((sharpAt_value h facts (half_line hy)).2 hB)
  | same N u T ih =>
    intro n hs lo hi v e us f h
    unfold value at e
    obtain ⟨u', hu, e⟩ := Option.bind_eq_some_iff.1 e
    rw [Bool.cond_eq_ite] at e
    split_ifs at e with a
    cases e
    exact (ih hu f h).of_eq (Term.agrees_value h a)
  | line p r T => exact fun e => by cases e
#qsym_check_axioms Tree.value_spec

/-- The integral over some variables, where nothing is assumed of the others. -/
theorem Tree.total {w : Piece} {T : Tree} {n : ℕ} {hs : List Fact} {v : Term} (e : T.value w n hs none none = some v) {us : List ℝ} (f : Fits w.denote n us) (h : ∀ f ∈ hs, Fact.holds us f) :
    Good n w.denote us ∧ over n w.denote us = v.denote us := by
  have i := Tree.value_spec e f h
  cases n with
  | zero =>
    refine ⟨?_, (over_zero _ _).trans i⟩
    unfold Good; exact Integrable.of_finite
  | succ j =>
    obtain ⟨i1, i2⟩ := i
    rw [unbounded] at i1 i2
    exact gather (piece_front_measurable w (j + 1) _) f (i1.mono fun y hy => hy trivial) i2
#qsym_check_axioms Tree.total

/-! Integrals that are positive. -/

/-- The function is positive in a part of the range, and the rest of it is not negative. So the integral is positive. -/
def Tree.live (w : Piece) : Tree → ℕ → List Fact → Option Term → Option Term → Bool
  | .leaf y, 0, hs, _, _ => match w.along hs y with
    | some v => v.evident hs .above
    | none => false
  | .note ns T, n, hs, lo, hi => match noted ns hs with
    | some hs => T.live w n hs lo hi
    | none => false
  | .cut e a b, k + 1, hs, lo, hi => a.live w (k + 1) hs lo (some e) || b.live w (k + 1) hs (some e) hi
  | .same _ _ T, n, hs, lo, hi => T.live w n hs lo hi
  | .whole ns _ _ T, k + 1, hs, lo, hi | .sharp ns _ _ T _ _, k + 1, hs, lo, hi | .known ns _ _ T _ _ _, k + 1, hs, lo, hi => proper hs lo hi && match noted ns (within lo hi ++ hs.map Fact.up) with
    | some ks => T.live w k ks none none
    | none => false
  | _, _, _, _, _ => false

/-- What this says. -/
def Lives (w : Piece) (us : List ℝ) (lo hi : Option Term) : ℕ → Prop
  | 0 => 0 < w.denote us
  | k + 1 => 0 < ∫ x in Between (lo.map (Term.denote us)) (hi.map (Term.denote us)), over k w.denote (x :: us)

/-- An integral of a function that is positive in the range. -/
theorem whole_live {w : Piece} (pos : ∀ xs, 0 ≤ w.denote xs) {k : ℕ} {lo hi : Option Term} {us : List ℝ}
    (o : ∀ a b, lo.map (Term.denote us) = some a → hi.map (Term.denote us) = some b → a < b)
    (i : IntegrableOn (fun x => over k w.denote (x :: us)) (Between (lo.map (Term.denote us)) (hi.map (Term.denote us))))
    (inner : ∀ x ∈ Between (lo.map (Term.denote us)) (hi.map (Term.denote us)), Lives w (x :: us) none none k ∧ Good k w.denote (x :: us)) : Lives w us lo hi (k + 1) := by
  have inner : ∀ x ∈ Between (lo.map (Term.denote us)) (hi.map (Term.denote us)), 0 < over k w.denote (x :: us) := fun x hx => by
    obtain ⟨j, t⟩ := inner x hx
    cases k with
    | zero => rw [over_zero]; exact j
    | succ j' =>
      unfold Lives at j
      rwa [(peel t).2.2, ← setIntegral_univ, ← unbounded (x :: us)]
  exact (setIntegral_pos_iff_support_of_nonneg_ae (f := fun x => over k w.denote (x :: us)) (.of_forall fun x => integral_nonneg fun v => pos _) i).2
    (((Range.between_open _ _).measure_pos volume (Range.between_nonempty o)).trans_le (measure_mono fun x hx => ⟨(inner x hx).ne', hx⟩))

theorem Tree.live_spec {w : Piece} (pos : ∀ xs, 0 ≤ w.denote xs) : ∀ {T : Tree} {n : ℕ} {hs : List Fact} {lo hi : Option Term} {v : Term},
    T.value w n hs lo hi = some v → T.live w n hs lo hi = true → ∀ {us : List ℝ}, (∀ f ∈ hs, Fact.holds us f) → Lives w us lo hi n := by
  intro T
  induction T with
  | leaf y =>
    intro n hs lo hi v e l us h
    cases n with
    | succ => cases l
    | zero =>
      unfold live at l
      split at l
      · rename_i v' hv
        show 0 < w.denote us
        rw [Piece.along_value h hv]; exact Term.evident_spec (g := .above) h l
      · cases l
  | void ns y =>
    intro n hs lo hi v e l
    cases n <;> cases l
  | note ns T ih =>
    intro n hs lo hi v e l us h
    obtain ⟨ks, hk, e⟩ := Option.bind_eq_some_iff.1 e
    unfold live at l
    rw [hk] at l
    exact ih e l (noted_spec hk h)
  | cut c a b iha ihb =>
    intro n hs lo hi v e l us h
    cases n with
    | zero => cases l
    | succ k =>
      have whole := (Tree.value_spec e (.inl pos) h).2
      unfold value at e
      rw [Bool.cond_eq_ite] at e
      split_ifs at e with o
      obtain ⟨u, hu, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨u', hu', rfl⟩ := Option.map_eq_some_iff.1 e
      have i1 := (Tree.value_spec hu (.inl pos) h).2
      have i2 := (Tree.value_spec hu' (.inl pos) h).2
      have n1 : 0 ≤ u.denote us := i1.2 ▸ integral_nonneg fun x => integral_nonneg fun v => pos _
      have n2 : 0 ≤ u'.denote us := i2.2 ▸ integral_nonneg fun x => integral_nonneg fun v => pos _
      show 0 < ∫ x in _, _
      rw [whole.2, Term.plus_value]
      rcases Bool.or_eq_true_iff.1 l with l | l
      · exact add_pos_of_pos_of_nonneg (i1.2 ▸ iha hu l h) n2
      · exact add_pos_of_nonneg_of_pos n1 (i2.2 ▸ ihb hu' l h)
  | whole ns F N T ih =>
    intro n hs lo hi v e l us h
    cases n with
    | zero => cases l
    | succ k =>
      have i := (Tree.value_spec e (.inl pos) h).2.1
      unfold value at e
      rw [Bool.cond_eq_ite] at e
      split_ifs at e
      obtain ⟨ks, hk, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨g, hg, -⟩ := Option.bind_eq_some_iff.1 e
      unfold live at l
      obtain ⟨p, l⟩ := Bool.and_eq_true_iff.1 l
      rw [hk] at l
      refine whole_live pos (proper_value h p) i fun x hx => ?_
      have fs := noted_spec hk (inside_holds h hx)
      exact ⟨ih hg l fs, (Tree.total hg (.inl pos) fs).1⟩
  | sharp ns F N T _ _ ih =>
    intro n hs lo hi v e l us h
    cases n with
    | zero => cases l
    | succ k =>
      have i := (Tree.value_spec e (.inl pos) h).2.1
      unfold value at e
      rw [Bool.cond_eq_ite] at e
      split_ifs at e
      obtain ⟨ks, hk, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨g, hg, -⟩ := Option.bind_eq_some_iff.1 e
      unfold live at l
      obtain ⟨p, l⟩ := Bool.and_eq_true_iff.1 l
      rw [hk] at l
      refine whole_live pos (proper_value h p) i fun x hx => ?_
      have fs := noted_spec hk (inside_holds h hx)
      exact ⟨ih hg l fs, (Tree.total hg (.inl pos) fs).1⟩
  | known ns F N T _ _ ds ih =>
    intro n hs lo hi v e l us h
    cases n with
    | zero => cases l
    | succ k =>
      have i := (Tree.value_spec e (.inl pos) h).2.1
      obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨ks, hk, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨g, hg, -⟩ := Option.bind_eq_some_iff.1 e
      unfold live at l
      obtain ⟨p, l⟩ := Bool.and_eq_true_iff.1 l
      rw [hk] at l
      refine whole_live pos (proper_value h p) i fun x hx => ?_
      have fs := noted_spec hk (inside_holds h hx)
      exact ⟨ih hg l fs, (Tree.total hg (.inl pos) fs).1⟩
  | same N u T ih =>
    intro n hs lo hi v e l us h
    unfold value at e
    obtain ⟨u', hu, -⟩ := Option.bind_eq_some_iff.1 e
    unfold live at l
    exact ih hu l h
  | line p r T => exact fun e => by cases e
#qsym_check_axioms Tree.live_spec

theorem Tree.alive {w : Piece} (pos : ∀ xs, 0 ≤ w.denote xs) {T : Tree} {n : ℕ} {hs : List Fact} {v : Term} (e : T.value w n hs none none = some v) (l : T.live w n hs none none = true)
    {us : List ℝ} (h : ∀ f ∈ hs, Fact.holds us f) : 0 < over n w.denote us := by
  have i := Tree.live_spec pos e l h
  cases n with
  | zero => rw [over_zero]; exact i
  | succ j =>
    unfold Lives at i
    rwa [(peel (Tree.total e (.inl pos) h).1).2.2, ← setIntegral_univ, ← unbounded us]

end QSym.Distribution.Cells
