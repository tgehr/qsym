import QSym.CellChoice

/-!
Programs with parameters. A condition on the parameters holds or it does not. In
each case it is a fact for everything that follows, and the parts of the program
that are not reached are left out. A case can have no mass. Then the law is the
empty one.
-/
set_option linter.unusedSectionVars false
noncomputable section
namespace QSym.RealTerm

/-- A condition without variables. -/
def Cond.closed : Cond → Bool
  | .truth _ => true
  | .le a b | .lt a b => a.reads (fun _ => false) && b.reads fun _ => false
  | .not p => p.closed
  | .and p q | .or p q => p.closed && q.closed

theorem Cond.closed_value [Values] {xs ys : List ℝ} : ∀ {c : Cond}, c.closed = true → c.holds xs = c.holds ys
  | .truth _, _ => rfl
  | .le a b, h | .lt a b, h => by
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 h
    have never : ∀ i, (fun _ : ℕ => false) i = true → atomAt xs i = atomAt ys i := fun _ h => absurd h Bool.false_ne_true
    simp only [holds, Term.reads_value never a ha, Term.reads_value never b hb]
  | .not p, h => congrArg (! ·) (closed_value (c := p) h)
  | .and p q, h => congrArg₂ (· && ·) (closed_value (Bool.and_eq_true_iff.1 h).1) (closed_value (Bool.and_eq_true_iff.1 h).2)
  | .or p q, h => congrArg₂ (· || ·) (closed_value (Bool.and_eq_true_iff.1 h).1) (closed_value (Bool.and_eq_true_iff.1 h).2)

/-- Parameters with these values. -/
@[reducible] def Values.of (xs : List ℝ) : Values := ⟨atomAt xs⟩

/-- What a condition says, without a difference to zero. -/
def Cond.gives (c : Cond) (b : Bool) : List Fact := (c.facts b).map fun f => match f with
  | (g, .sub a b) => (g, a.minus b)
  | f => f

theorem Cond.gives_spec [Values] {xs : List ℝ} {c : Cond} {b : Bool} (h : c.holds xs = b) (f : Fact) (hf : f ∈ c.gives b) : Fact.holds xs f := by
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
  have k := Cond.facts_spec h g hg
  split
  · rename_i g' a a'
    unfold Fact.holds at k ⊢
    dsimp only at k ⊢
    rw [Term.minus_value]; exact k
  · exact k

/-- A condition on them holds, or it does not. -/
@[reducible] def Knowledge.given (K : Knowledge) (c : Cond) (b : Bool) : Knowledge := ⟨(c, b) :: K.cases, c.gives b ++ K.facts⟩

theorem Sound.given [Values] {K : Knowledge} (S : Sound) {c : Cond} {b : Bool} (closed : c.closed = true) (h : c.holds [] = b) : @Sound _ (K.given c b) :=
  @Sound.mk _ (K.given c b)
    (fun d hd xs => (List.mem_cons.1 hd).elim (fun e => e ▸ (Cond.closed_value closed).trans h) fun hd => S.settled d hd xs)
    fun f hf xs => (List.mem_append.1 hf).elim (Cond.gives_spec ((Cond.closed_value closed).trans h) f) fun hf => S.known f hf xs

/-! A parameter with a known value is replaced by it. -/

def Term.fixed (i : ℕ) (u : Term) : Term → Term
  | .fn (.par j) a => if j = i then u else .fn (.par j) a
  | .fn f a => .fn f (fixed i u a)
  | .neg a => .neg (fixed i u a)
  | .inv a => .inv (fixed i u a)
  | .add a b => .add (fixed i u a) (fixed i u b)
  | .sub a b => .sub (fixed i u a) (fixed i u b)
  | .mul a b => .mul (fixed i u a) (fixed i u b)
  | .div a b => .div (fixed i u a) (fixed i u b)
  | .pow a n => .pow (fixed i u a) n
  | t => t

def Cond.fixed (i : ℕ) (u : Term) : Cond → Cond
  | .truth b => .truth b
  | .le a b => .le (Term.fixed i u a) (Term.fixed i u b)
  | .lt a b => .lt (Term.fixed i u a) (Term.fixed i u b)
  | .not p => .not (p.fixed i u)
  | .and p q => .and (p.fixed i u) (q.fixed i u)
  | .or p q => .or (p.fixed i u) (q.fixed i u)

def Piece.fixed (i : ℕ) (u : Term) : Piece → Piece
  | .term t => .term (Term.fixed i u t)
  | .mask p f => .mask (p.fixed i u) (f.fixed i u)
  | .add f g => .add (f.fixed i u) (g.fixed i u)
  | .mul f g => .mul (f.fixed i u) (g.fixed i u)

section
variable [Values] {i : ℕ} {u : Term} (h : ∀ xs, Values.value i = u.denote xs)
include h

theorem Term.fixed_value (xs : List ℝ) : ∀ t : Term, (Term.fixed i u t).denote xs = t.denote xs
  | .zero | .one | .nat _ | .int _ | .rat _ | .atom _ => rfl
  | .neg a => congrArg (- ·) (fixed_value xs a)
  | .inv a => congrArg (·⁻¹) (fixed_value xs a)
  | .add a b => congrArg₂ (· + ·) (fixed_value xs a) (fixed_value xs b)
  | .sub a b => congrArg₂ (· - ·) (fixed_value xs a) (fixed_value xs b)
  | .mul a b => congrArg₂ (· * ·) (fixed_value xs a) (fixed_value xs b)
  | .div a b => congrArg₂ (· / ·) (fixed_value xs a) (fixed_value xs b)
  | .pow a n => congrArg (· ^ n) (fixed_value xs a)
  | .fn f a => by
    unfold fixed
    split
    · rename_i j b _ e
      cases e
      split_ifs with k
      · rw [← h xs, ← k]; rfl
      · rfl
    · rename_i e; cases e; exact congrArg f.at (fixed_value xs a)
    all_goals simp_all

theorem Cond.fixed_value (xs : List ℝ) : ∀ c : Cond, (c.fixed i u).holds xs = c.holds xs
  | .truth _ => rfl
  | .le a b | .lt a b => by simp only [fixed, holds, Term.fixed_value h xs]
  | .not p => congrArg (! ·) (fixed_value xs p)
  | .and p q => congrArg₂ (· && ·) (fixed_value xs p) (fixed_value xs q)
  | .or p q => congrArg₂ (· || ·) (fixed_value xs p) (fixed_value xs q)

theorem Piece.fixed_value (xs : List ℝ) : ∀ f : Piece, (f.fixed i u).denote xs = f.denote xs
  | .term t => Term.fixed_value h xs t
  | .mask p f => by
    show (if (p.fixed i u).holds xs then (f.fixed i u).denote xs else 0) = if p.holds xs then f.denote xs else 0
    rw [Cond.fixed_value h, fixed_value xs f]
  | .add f g => congrArg₂ (· + ·) (fixed_value xs f) (fixed_value xs g)
  | .mul f g => congrArg₂ (· * ·) (fixed_value xs f) (fixed_value xs g)
end

@[reducible] def Knowledge.fixed (K : Knowledge) (i : ℕ) (u : Term) : Knowledge :=
  ⟨K.cases.map fun c => (c.1.fixed i u, c.2), K.facts.map fun f => (f.1, Term.fixed i u f.2)⟩

theorem Sound.fixed [Values] {K : Knowledge} (S : Sound) {i : ℕ} {u : Term} (h : ∀ xs, Values.value i = u.denote xs) : @Sound _ (K.fixed i u) :=
  @Sound.mk _ (K.fixed i u)
    (fun d hd xs => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hd
      exact (Cond.fixed_value h xs c.1).trans (S.settled c hc xs))
    fun f hf xs => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
      have := S.known g hg xs
      unfold Fact.holds at this ⊢
      dsimp only
      rw [Term.fixed_value h]; exact this

variable [Values] [Knowledge] [Sound]

/-- Whether a parameter is this number, by what is known and what follows from it. -/
def Term.pins (u : Term) (i : ℕ) (ns : List Note) : Bool := u.reads (fun _ => false) && match noted ns [] with
  | some hs => ((Term.fn (.par i) .zero).minus u).evident hs .least && (u.minus (.fn (.par i) .zero)).evident hs .least
  | none => false

theorem Term.pinned {u : Term} {i : ℕ} {ns : List Note} (h : u.pins i ns = true) (xs : List ℝ) : Values.value i = u.denote xs := by
  obtain ⟨-, h⟩ := Bool.and_eq_true_iff.1 h
  split at h
  · rename_i hs hn
    have k := noted_spec (xs := xs) hn fun _ h => absurd h List.not_mem_nil
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 h
    have a := Term.evident_spec (g := .least) k a
    have b := Term.evident_spec (g := .least) k b
    rw [Term.minus_value] at a b
    exact le_antisymm (sub_nonneg.1 b) (sub_nonneg.1 a)
  · cases h

/-- Whether a condition holds, by what is known and what follows from it. -/
def Cond.follows (c : Cond) (ns : List Note) : Option Bool := match noted ns [] with
  | some hs => c.decided hs
  | none => none

theorem Cond.derived {c : Cond} {b : Bool} {ns : List Note} (h : c.follows ns = some b) : c.holds [] = b := by
  unfold follows at h
  split at h
  · rename_i hs hn
    exact Cond.decided_spec (noted_spec hn fun _ h => absurd h List.not_mem_nil) h
  · cases h

/-- A case that is not considered. -/
theorem Cond.excluded {c : Cond} {P : Prop} (h : c.holds [] = true) (h' : c.holds [] = false) : P := absurd (h.symm.trans h') Bool.false_ne_true.symm

/-- Whether a condition that was considered before would be wrong with this one. -/
def Cond.clashes (c : Cond) (b : Bool) : Bool := Knowledge.cases.any fun d => decide (d.1.decided (c.gives b) = some !d.2)

theorem Cond.refuted {c : Cond} {b : Bool} (h : c.clashes b = true) : c.holds [] = !b := by
  by_contra k
  have k : c.holds [] = b := by cases b <;> cases e : c.holds [] <;> simp_all
  obtain ⟨d, hd, e⟩ := List.any_eq_true.1 h
  exact (Bool.not_eq_self d.2).1 ((Cond.decided_spec (Cond.gives_spec k) (of_decide_eq_true e)).symm.trans (Sound.settled d hd []))

/-- Whether a condition holds, by what is known of the parameters. -/
def Cond.case (c : Cond) : Option Bool := match Knowledge.cases.find? fun d => decide (d.1 = c) with
  | some d => some d.2
  | none => bif c.closed then c.decided [] else none

theorem Cond.case_spec {c : Cond} {b : Bool} (h : c.case = some b) (xs : List ℝ) : c.holds xs = b := by
  unfold case at h
  split at h
  · rename_i d hd
    cases h
    have := of_decide_eq_true (List.find?_some (p := fun d : Cond × Bool => decide (d.1 = c)) hd)
    exact this ▸ Sound.settled d (List.mem_of_find?_eq_some hd) xs
  · rw [Bool.cond_eq_ite] at h
    split_ifs at h
    exact Cond.decided_spec (fun _ h => absurd h List.not_mem_nil) h

/-- It is zero by its form. -/
def Term.vanishes : Term → Bool
  | .zero => true
  | .neg a | .inv a => a.vanishes
  | .add a b | .sub a b => a.vanishes && b.vanishes
  | .mul a b | .div a b => a.vanishes || b.vanishes
  | _ => false

theorem Term.vanishes_value (xs : List ℝ) : ∀ t : Term, t.vanishes = true → t.denote xs = 0
  | .zero, _ => rfl
  | .neg a, h => (congrArg _ (vanishes_value xs a h)).trans neg_zero
  | .inv a, h => (congrArg _ (vanishes_value xs a h)).trans inv_zero
  | .add a b, h => have h := Bool.and_eq_true_iff.1 h; (congrArg₂ (· + ·) (vanishes_value xs a h.1) (vanishes_value xs b h.2)).trans (add_zero 0)
  | .sub a b, h => have h := Bool.and_eq_true_iff.1 h; (congrArg₂ (· - ·) (vanishes_value xs a h.1) (vanishes_value xs b h.2)).trans (sub_zero 0)
  | .mul a b, h => (Bool.or_eq_true_iff.1 h).elim (fun h => mul_eq_zero_of_left (vanishes_value xs a h) _) fun h => mul_eq_zero_of_right _ (vanishes_value xs b h)
  | .div a b, h => (Bool.or_eq_true_iff.1 h).elim (fun h => div_eq_zero_iff.2 (.inl (vanishes_value xs a h))) fun h => div_eq_zero_iff.2 (.inr (vanishes_value xs b h))

/-- Zero, or the second one if this does not vanish. -/
def Piece.unless : Piece → Piece → Piece
  | .term t, g => bif t.vanishes then .term .zero else g
  | _, g => g
/-- The sum with another one if that does not vanish. -/
def Piece.plus (g : Piece) : Piece → Piece
  | .term t => bif t.vanishes then g else .add g (.term t)
  | f => .add g f

theorem Piece.unless_value {xs : List ℝ} : ∀ {f g : Piece}, (f.denote xs = 0 → g.denote xs = 0) → (f.unless g).denote xs = g.denote xs
  | .term t, g, h => by
    show (bif t.vanishes then Piece.term .zero else g).denote xs = _
    cases c : t.vanishes with
    | true => exact (h (t.vanishes_value xs c)).symm
    | false => rfl
  | .mask _ _, _, _ | .add _ _, _, _ | .mul _ _, _, _ => rfl
theorem Piece.plus_value (xs : List ℝ) (g : Piece) : ∀ f : Piece, (g.plus f).denote xs = g.denote xs + f.denote xs
  | .term t => by
    show (bif t.vanishes then g else .add g (.term t)).denote xs = _
    cases c : t.vanishes with
    | true => exact ((congrArg _ (t.vanishes_value xs c)).trans (add_zero _)).symm
    | false => rfl
  | .mask _ _ | .add _ _ | .mul _ _ => rfl

/-- Without the conditions that are decided, and without parts that vanish. -/
def Piece.pruned : Piece → Piece
  | .term t => .unless (.term t) (.term t)
  | .mask c f => match c.case with
    | some true => f.pruned
    | some false => .term .zero
    | none => .unless f.pruned (.mask c f.pruned)
  | .add f g => .plus f.pruned g.pruned
  | .mul f g => .unless f.pruned (.unless g.pruned (.mul f.pruned g.pruned))

theorem Piece.pruned_value (xs : List ℝ) : ∀ f : Piece, f.pruned.denote xs = f.denote xs
  | .term _ => unless_value id
  | .mask c f => by
    unfold pruned
    split
    · rename_i h; rw [pruned_value xs f]; exact (if_pos (Cond.case_spec h xs)).symm
    · rename_i h; exact (if_neg (by rw [Cond.case_spec h xs]; exact Bool.false_ne_true)).symm
    · refine (unless_value fun z => ?_).trans ?_ <;> show (if c.holds xs = true then f.pruned.denote xs else 0) = _
      · rw [z, ite_self]
      · rw [pruned_value xs f]; rfl
  | .add f g => (plus_value xs _ _).trans (congrArg₂ (· + ·) (pruned_value xs f) (pruned_value xs g))
  | .mul f g => by
    have inner : (Piece.unless g.pruned (.mul f.pruned g.pruned)).denote xs = f.pruned.denote xs * g.pruned.denote xs :=
      unless_value fun z => show f.pruned.denote xs * g.pruned.denote xs = 0 by rw [z, mul_zero]
    refine (unless_value fun z => ?_).trans (inner.trans (congrArg₂ (· * ·) (pruned_value xs f) (pruned_value xs g)))
    rw [inner, z, zero_mul]

end QSym.RealTerm

namespace QSym.Distribution.Cylinder
open MeasureTheory RealTerm
variable [Values] [Knowledge] [Sound]

/-! Operations on programs that leave out what does nothing. -/

def Program.scaled (w : Piece) : Program → Program
  | .void => .void
  | e => .scale w e
def Program.drawn (w : Piece) : Program → Program
  | .void => .void
  | e => .draw w e
def Program.chosen (c : Cond) : Program → Program → Program
  | .void, .void => .void
  | a, b => .choose c a b
def Program.plus : Program → Program → Program
  | .void, b => b
  | a, .void => a
  | a, b => .add a b

section
variable {f : Label → (ℕ → ℝ) → ℝ}

theorem Program.scaled_test (w : Piece) (e : Program) (xs : List ℝ) : (e.scaled w).test f xs = (Program.scale w e).test f xs := by
  cases e with
  | void => exact (congrArg some (mul_zero (w.denote xs))).symm
  | _ => rfl
theorem Program.drawn_test (w : Piece) (e : Program) (xs : List ℝ) : (e.drawn w).test f xs = (Program.draw w e).test f xs := by
  cases e with
  | void =>
    have zero : ∀ x, Value.mul (some (w.denote (x :: xs))) (some 0) = some (0 : ℝ) := fun x => congrArg some (mul_zero _)
    exact ((congrArg (partialIntegral volume) (funext zero)).trans
      ((Convolution.partial_of_integrable (integrable_zero ℝ ℝ volume)).trans (congrArg some (integral_zero ℝ ℝ)))).symm
  | _ => rfl
theorem Program.chosen_test (c : Cond) (a b : Program) (xs : List ℝ) : (chosen c a b).test f xs = (Program.choose c a b).test f xs := by
  cases a <;> cases b <;> first | rfl | exact (ite_self (some (0 : ℝ))).symm
theorem Program.plus_test (a b : Program) (xs : List ℝ) : (plus a b).test f xs = Value.add (a.test f xs) (b.test f xs) := by
  have left : ∀ y : Option ℝ, y = Value.add (some 0) y := fun y => by
    cases y with
    | none => rfl
    | some y => exact congrArg some (zero_add y).symm
  have right : ∀ y : Option ℝ, y = Value.add y (some 0) := fun y => by
    cases y with
    | none => rfl
    | some y => exact congrArg some (add_zero y).symm
  cases a <;> cases b <;> first | rfl | exact left _ | exact right _
end

/-- The same program without the parts that are not reached. -/
def Program.pruned : Program → Program
  | .point v rs => .point v rs
  | .void => .void
  | .scale w e => e.pruned.scaled w.pruned
  | .choose c a b => match c.case with
    | some true => a.pruned
    | some false => b.pruned
    | none => chosen c a.pruned b.pruned
  | .add a b => plus a.pruned b.pruned
  | .draw w e => e.pruned.drawn w.pruned
  | .undefined => .undefined

theorem Program.pruned_test {f : Label → (ℕ → ℝ) → ℝ} : ∀ (e : Program) (xs : List ℝ), e.pruned.test f xs = e.test f xs
  | .point _ _, _ | .void, _ => rfl
  | .scale w e, xs => (scaled_test _ _ xs).trans (by
    show Value.mul (some (w.pruned.denote xs)) (e.pruned.test f xs) = Value.mul (some (w.denote xs)) (e.test f xs)
    rw [Piece.pruned_value, pruned_test e xs])
  | .choose c a b, xs => by
    show (pruned (.choose c a b)).test f xs = if c.holds xs = true then a.test f xs else b.test f xs
    unfold pruned
    split
    · rename_i h; rw [if_pos (Cond.case_spec h xs)]; exact pruned_test a xs
    · rename_i h; rw [if_neg (by rw [Cond.case_spec h xs]; exact Bool.false_ne_true)]; exact pruned_test b xs
    · refine (chosen_test c _ _ xs).trans ?_
      show (if c.holds xs = true then a.pruned.test f xs else b.pruned.test f xs) = _
      rw [pruned_test a xs, pruned_test b xs]
  | .add a b, xs => (plus_test _ _ xs).trans (congrArg₂ Value.add (pruned_test a xs) (pruned_test b xs))
  | .draw w e, xs => (drawn_test _ _ xs).trans (congrArg (partialIntegral volume) (funext fun x => by rw [Piece.pruned_value, pruned_test e (x :: xs)]))
  | .undefined, _ => rfl

variable {α : Type} {make : Label → (ℕ → ℝ) → α} {d : Option (D α)} {e : Program} {cs : List ℝ}

/-- With the value of a parameter in its place. -/
def Program.fixed (i : ℕ) (u : Term) : Program → Program
  | .point v rs => .point v (rs.map (Term.fixed i u))
  | .void => .void
  | .scale w e => .scale (w.fixed i u) (e.fixed i u)
  | .choose c a b => .choose (c.fixed i u) (a.fixed i u) (b.fixed i u)
  | .add a b => .add (a.fixed i u) (b.fixed i u)
  | .draw w e => .draw (w.fixed i u) (e.fixed i u)
  | .undefined => .undefined

theorem Program.fixed_test {i : ℕ} {u : Term} (h : ∀ xs, Values.value i = u.denote xs) {f : Label → (ℕ → ℝ) → ℝ} : ∀ (e : Program) (xs : List ℝ), (e.fixed i u).test f xs = e.test f xs
  | .point v rs, xs => by
    have : numbers (rs.map (Term.fixed i u)) xs = numbers rs xs := funext fun j => by
      show ((rs.map (Term.fixed i u)).getD j .zero).denote xs = (rs.getD j .zero).denote xs
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases rs[j]? with
      | none => rfl
      | some t => exact Term.fixed_value h xs t
    show some (f v (numbers _ xs)) = some (f v (numbers rs xs))
    rw [this]
  | .void, _ => rfl
  | .scale w e, xs => by
    show Value.mul (some ((w.fixed i u).denote xs)) ((e.fixed i u).test f xs) = Value.mul (some (w.denote xs)) (e.test f xs)
    rw [Piece.fixed_value h, fixed_test h e xs]
  | .choose c a b, xs => by
    show (if (c.fixed i u).holds xs = true then (a.fixed i u).test f xs else (b.fixed i u).test f xs) = if c.holds xs = true then a.test f xs else b.test f xs
    rw [Cond.fixed_value h, fixed_test h a xs, fixed_test h b xs]
  | .add a b, xs => congrArg₂ Value.add (fixed_test h a xs) (fixed_test h b xs)
  | .draw w e, xs => congrArg (partialIntegral volume) (funext fun x => by rw [Piece.fixed_value h, fixed_test h e (x :: xs)])
  | .undefined, _ => rfl

theorem Reads.fixed (h : Reads make d e cs) {i : ℕ} {u : Term} (p : ∀ xs, Values.value i = u.denote xs) : Reads make d (e.fixed i u) cs :=
  fun t f hf ht => (Program.fixed_test p e cs).symm ▸ h t f hf ht
theorem _root_.QSym.Distribution.Cells.Meets.fixed (h : Cells.Meets make d e cs) {i : ℕ} {u : Term} (p : ∀ xs, Values.value i = u.denote xs) : Cells.Meets make d (e.fixed i u) cs :=
  fun t f defined hf ht => (Program.fixed_test p e cs).symm ▸ h t f defined hf ht

theorem Reads.within (h : Reads make d e cs) {e' : Program} (p : e.pruned = e') : Reads make d e' cs :=
  fun t f hf ht => p ▸ (Program.pruned_test e cs).symm ▸ h t f hf ht
theorem _root_.QSym.Distribution.Cells.Meets.within (h : Cells.Meets make d e cs) {e' : Program} (p : e.pruned = e') : Cells.Meets make d e' cs :=
  fun t f defined hf ht => p ▸ (Program.pruned_test e cs).symm ▸ h t f defined hf ht

/-- All tests are zero where there is no mass. -/
theorem idle {ls : List Leaf} (pos : ∀ l ∈ ls, ∀ vs, 0 ≤ weigh l.ws vs) (good : ∀ l ∈ ls, Good l.k (l.value one) []) (z : total one ls [] = 0) (f : Label → (ℕ → ℝ) → ℝ) :
    total f ls [] = 0 := by
  have least : ∀ l ∈ ls, 0 ≤ over l.k (l.value one) [] := fun l hl => integral_nonneg fun v => mul_nonneg (pos l hl _) zero_le_one
  have none_ : ∀ l ∈ ls, over l.k (l.value one) [] = 0 := fun l hl => le_antisymm
    ((List.single_le_sum (l := ls.map fun m => over m.k (m.value one) []) (fun r hr => by obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hr; exact least m hm) _ (List.mem_map_of_mem hl)).trans z.le) (least l hl)
  refine List.sum_eq_zero fun r hr => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hr
  have zero := (integral_eq_zero_iff_of_nonneg (fun v => mul_nonneg (pos l hl _) zero_le_one) (good l hl)).1 (none_ l hl)
  refine integral_eq_zero_of_ae (zero.mono fun v h => ?_)
  have h : weigh l.ws _ * 1 = 0 := h
  show weigh l.ws _ * f l.v _ = 0
  rw [mul_one] at h; rw [h, zero_mul]

end QSym.Distribution.Cylinder

namespace QSym.Distribution

/-! What a case says. After conditioning a law is normalized. Where there is no
mass, it is the empty one, everything has failed, and the mean is zero. Where the
mass has no value, there is none for these, either. -/

def Conditioned {α : Type} (d law : Option (D α)) : Prop := Normalized d law ∨ TotalEq d zeroValue ∧ law = zeroValue ∨ massValue d = none ∧ law = none
def BoundedConditioned (d law : Option (D ℝ)) : Prop := BoundedNormalized d law ∨ BoundedEq d zeroValue ∧ law = zeroValue ∨ massValue d = none ∧ law = none
def MarkedConditioned {α : Type} (d : Option (D (D α))) (law : Option (D α)) (p : ℝ) : Prop :=
  Normalized d (withFailure law p) ∨ TotalEq d zeroValue ∧ law = zeroValue ∧ p = 1
def MarkedBoundedConditioned (d : Option (D (D ℝ))) (law : Option (D ℝ)) (p : ℝ) : Prop :=
  MarkedBoundedNormalized d (withFailure law p) ∨ MarkedBoundedEq d zeroValue ∧ law = zeroValue ∧ p = 1
def ConditionedMean {α : Type} (d : Option (D α)) (score : α → ℝ) (v : ℝ) : Prop := ConditionalMean d score v ∨ massValue d = some 0 ∧ v = 0

/-- What is said of a number that can have no value. -/
def Partly {α β : Type} (d : Option (D α)) (P : β → Prop) : Option β → Prop
  | some v => P v
  | none => massValue d = none
/-- The same for a law with the share of the failures. -/
def MarkedPartly {α β : Type} (d : Option (D α)) (P : Option (D β) → ℝ → Prop) (law : Option (D β)) : Option ℝ → Prop
  | some p => P law p
  | none => massValue d = none ∧ law = none

theorem ConditionedMean.all {α : Type} {n : ℕ} {d : Option (D α)} {scores : α → Fin n → ℝ} {m : Fin n → ℝ}
    (h : ∀ i, ConditionalMean d (fun x => scores x i) (m i)) : ∀ i, ConditionedMean d (fun x => scores x i) (m i) := fun i => .inl (h i)

namespace Cells
open MeasureTheory RealTerm Cylinder
variable [Values] [Knowledge] [Sound]

/-- A statement holds if it does so in both cases of a condition on the parameters. -/
theorem split {β : Type} {P : β → Prop} (c : Cond) {a b : β} (yes : c.holds [] = true → P a) (no : c.holds [] = false → P b) :
    P (@ite β (c.statement []) (c.decidable []) a b) := by
  cases h : c.holds [] with
  | true => rw [@if_pos _ (c.decidable []) ((Cond.holds_statement [] c).1 h)]; exact yes h
  | false => rw [@if_neg _ (c.decidable []) fun s => Bool.false_ne_true (h.symm.trans ((Cond.holds_statement [] c).2 s))]; exact no h

/-- The same in both cases. -/
theorem both {β : Type} {P : β → Prop} (c : Cond) {a : β} (yes : c.holds [] = true → P a) (no : c.holds [] = false → P a) : P a := by
  cases h : c.holds [] with
  | true => exact yes h
  | false => exact no h
theorem both₂ {β γ : Type} {P : β → γ → Prop} (c : Cond) {a : β} {p : γ} (yes : c.holds [] = true → P a p) (no : c.holds [] = false → P a p) : P a p := by
  cases h : c.holds [] with
  | true => exact yes h
  | false => exact no h

theorem split₂ {β γ : Type} {P : β → γ → Prop} (c : Cond) {a b : β} {p q : γ} (yes : c.holds [] = true → P a p) (no : c.holds [] = false → P b q) :
    P (@ite β (c.statement []) (c.decidable []) a b) (@ite γ (c.statement []) (c.decidable []) p q) := by
  cases h : c.holds [] with
  | true =>
    have s := (Cond.holds_statement [] c).1 h
    rw [@if_pos _ (c.decidable []) s, @if_pos _ (c.decidable []) s]; exact yes h
  | false =>
    have s : ¬c.statement [] := fun s => Bool.false_ne_true (h.symm.trans ((Cond.holds_statement [] c).2 s))
    rw [@if_neg _ (c.decidable []) s, @if_neg _ (c.decidable []) s]; exact no h

section
variable {α : Type} {make : Label → (ℕ → ℝ) → α} {e : Program} {M c p : Term} {hs : List Fact} {Ts : List Tree} {N N' : Option Names}

/-- A mass is not positive. -/
def none_ (hs : List Fact) (M : Term) : Bool := M.is .zero || (Term.zero.minus M).evident hs .least

private theorem nothing_spec (k : ∀ f ∈ hs, Fact.holds [] f) (z : none_ hs M = true) : M.denote [] ≤ 0 :=
  (Bool.or_eq_true_iff.1 z).elim (fun z => (congrArg (Term.denote []) (Term.is_spec z)).le) fun z => by
    have := Term.evident_spec (g := .least) k z
    rw [Term.minus_value] at this
    exact sub_nonneg.1 (this : 0 ≤ (0 : ℝ) - M.denote [])

private theorem vanished {d : Option (D α)} (m : Massive d M hs) (hd : massValue d = e.test one []) (pos : e.nonneg = true) (z : none_ hs M = true) :
    massValue d = some 0 ∧ ∀ f, total f e.leaves [] = 0 := by
  have mass := hd.symm.trans m.1
  have least : M.denote [] ≤ 0 := nothing_spec m.2 z
  obtain ⟨v, g⟩ := Program.settled (Program.positive pos) mass mild_one
  have sum := Option.some.inj (mass.symm.trans v)
  have zero : total one e.leaves [] = 0 := le_antisymm (sum ▸ least) <| List.sum_nonneg fun r hr => by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hr
    exact integral_nonneg fun v => mul_nonneg (weigh_nonneg (Program.positive pos) l hl _) zero_le_one
  exact ⟨m.1.trans (congrArg some (sum.trans zero)), idle (weigh_nonneg (Program.positive pos)) g zero⟩

private theorem read_mass {d : Option (D α)} (hd : Reads make d e []) : massValue d = e.test one [] := hd (fun _ => some 1) one mild_one.tame fun _ _ => rfl

theorem no_mass {d : Option (D α)} (m : Massive d M hs) (hd : Reads make d e []) (pos : e.nonneg = true) (z : none_ hs M = true) : massValue d = some 0 := (vanished m (read_mass hd) pos z).1

theorem no_mass_met {d : Option (D α)} (m : Massive d M hs) (hd : Meets make d e []) (pos : e.nonneg = true) (z : none_ hs M = true) : massValue d = some 0 :=
  (vanished m (hd (fun _ => some 1) one (fun _ => ⟨_, rfl⟩) mild_one.tame fun _ _ => rfl) pos z).1

theorem no_law {d : Option (D ℝ)} (m : Massive d M hs) (hd : Reads number d e []) (pos : e.nonneg = true) (z : none_ hs M = true) : BoundedEq d zeroValue := fun f hf hb => by
  have t : Mild fun v x => f (number v x) := ⟨fun _ => hf.comp (measurable_pi_apply 0), hb.imp fun _ h _ x => h (x 0)⟩
  obtain ⟨v, -⟩ := Program.settled (Program.positive pos) ((read_mass hd).symm.trans m.1) t
  refine ((hd (fun x => some (f x)) _ t.tame fun _ _ => rfl).trans v).trans ?_
  rw [(vanished m (read_mass hd) pos z).2]; rfl

theorem marked_no_law {d : Option (D (D ℝ))} (m : Massive d M hs) (hd : Reads (flagged number) d e []) (pos : e.nonneg = true) (z : none_ hs M = true) : MarkedBoundedEq d zeroValue := fun f hf hb => by
  have t : Mild fun v x => f (flagged number v x) := by
    refine ⟨fun v => ?_, ?_⟩
    · cases v with
      | nil => exact (measurable_const : Measurable fun _ : ℕ → ℝ => f .zero)
      | cons a v => exact hf.comp (measurable_pi_apply 0)
    · obtain ⟨C, hC⟩ := hb
      refine ⟨max C |f .zero|, fun v x => ?_⟩
      cases v with
      | nil => exact le_max_right _ _
      | cons a v => exact (hC (x 0)).trans (le_max_left _ _)
  obtain ⟨v, -⟩ := Program.settled (Program.positive pos) ((read_mass hd).symm.trans m.1) t
  refine ((hd (fun x => some (f x)) _ t.tame fun _ _ => rfl).trans v).trans ?_
  rw [(vanished m (read_mass hd) pos z).2]; rfl

/-! A program without a value. -/

theorem no_value {d : Option (D α)} (hd : Reads make d e []) (h : e.fails = true) : massValue d = none := (read_mass hd).trans (Program.missing h [])
theorem no_value_met {d : Option (D α)} (hd : Meets make d e []) (h : e.fails = true) : massValue d = none :=
  (hd (fun _ => some 1) one (fun _ => ⟨_, rfl⟩) mild_one.tame fun _ _ => rfl).trans (Program.missing h [])
theorem undefined_law {d : Option (D ℝ)} (hd : Reads number d e []) (h : e.fails = true) : BoundedEq d none := fun f hf hb =>
  (hd (fun x => some (f x)) (fun v x => f (number v x)) (Mild.tame ⟨fun _ => hf.comp (measurable_pi_apply 0), hb.imp fun _ h _ x => h (x 0)⟩) fun _ _ => rfl).trans (Program.missing h [])

private theorem label_tame (g : Label → ℝ) : Tame fun v _ => g v := ⟨fun _ => measurable_const, fun v _ => ⟨|g v|, fun _ _ => le_rfl⟩⟩

theorem no_choice {make : Label → α} {d : Option (D α)} (m : Massive d M hs) (hd : Meets (fun v _ => make v) d e []) (pos : e.nonneg = true) (z : none_ hs M = true) : TotalEq d zeroValue := fun t => by
  have mass : massValue d = e.test one [] := hd (fun _ => some 1) one (fun _ => ⟨_, rfl⟩) mild_one.tame fun _ _ => rfl
  refine ((hd (fun x => some (t x)) (fun v _ => t (make v)) (fun _ => ⟨_, rfl⟩) (label_tame fun v => t (make v)) fun _ _ => rfl).trans (label_test pos (mass.symm.trans m.1) fun v => t (make v))).trans ?_
  rw [(vanished m mass pos z).2]; rfl

theorem marked_no_choice {make : Label → α} {d : Option (D (D α))} (m : Massive d M hs) (hd : Reads (flagged fun v _ => make v) d e []) (pos : e.nonneg = true) (z : none_ hs M = true) : TotalEq d zeroValue := fun t => by
  refine ((hd (fun x => some (t x)) (fun v _ => t (flagged (fun v _ => make v) v fun _ => 0)) (label_tame _) fun v x => congrArg some (by cases v <;> rfl)).trans
    (label_test pos ((read_mass hd).symm.trans m.1) fun v => t (flagged (fun v _ => make v) v fun _ => 0))).trans ?_
  rw [(vanished m (read_mass hd) pos z).2]; rfl

theorem undefined_choice {make : Label → α} {d : Option (D α)} (hd : Meets (fun v _ => make v) d e []) (h : e.fails = true) : TotalEq d none := fun t =>
  (hd (fun x => some (t x)) (fun v _ => t (make v)) (fun _ => ⟨_, rfl⟩) (label_tame fun v => t (make v)) fun _ _ => rfl).trans (Program.missing h [])

/-! The share of the failures. -/

def fails (v : Label) : Bool := v.isEmpty

private theorem success_mass (d : Option (D (D α))) : massValue (bindValue d (some some)) = d.bind fun a => integrate a fun b => integrate b fun _ => some 1 := MixtureObservation.bind_test d some _

private theorem kept_mild (keep : Label → Bool) : Mild (kept keep none) := ⟨(kept_tame keep none).measurable, 1, fun v x => by
  show |if keep v = true then (1 : ℝ) else 0| ≤ 1
  split <;> simp⟩

/-- The mass of the successes is what the failures leave. -/
private theorem passed {d : Option (D (D α))} (m : Massive d M hs) (hd : Reads (flagged make) d e []) (pos : e.nonneg = true) :
    ∃ s, massValue (bindValue d (some some)) = some s ∧ 0 ≤ s ∧ M.denote [] = s + summed (remaining fails e.leaves) [] ∧ 0 ≤ summed (remaining fails e.leaves) [] := by
  have mass := (read_mass hd).symm.trans m.1
  obtain ⟨v, g⟩ := Program.settled (Program.positive pos) mass mild_one
  obtain ⟨v1, g1⟩ := Program.settled (Program.positive pos) mass (kept_mild succeeds)
  obtain ⟨-, g2⟩ := Program.settled (Program.positive pos) mass (kept_mild fails)
  have least : ∀ keep : Label → Bool, 0 ≤ total (kept keep none) e.leaves [] := fun keep => List.sum_nonneg fun r hr => by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hr
    refine integral_nonneg fun u => mul_nonneg (weigh_nonneg (Program.positive pos) l hl _) ?_
    show 0 ≤ if keep l.v = true then (1 : ℝ) else 0
    split
    · exact zero_le_one
    · exact le_rfl
  refine ⟨_, ((success_mass d).trans (hd _ (kept succeeds none) (kept_tame _ _) fun v x => by cases v <;> rfl)).trans v1, least _, ?_, remaining_total fails _ ▸ least fails⟩
  rw [Option.some.inj (mass.symm.trans v), ← remaining_total]
  have sum : ∀ {ls : List Leaf}, (∀ l ∈ ls, Good l.k (l.value (kept succeeds none)) []) → (∀ l ∈ ls, Good l.k (l.value (kept fails none)) []) →
      total one ls [] = total (kept succeeds none) ls [] + total (kept fails none) ls [] := fun {ls} => by
    induction ls with
    | nil => exact fun _ _ => (add_zero _).symm
    | cons l ls ih =>
      intro h1 h2
      have here : over l.k (l.value one) [] = over l.k (l.value (kept succeeds none)) [] + over l.k (l.value (kept fails none)) [] := by
        refine Eq.trans ?_ (integral_add (h1 l (List.mem_cons_self ..)) (h2 l (List.mem_cons_self ..)))
        refine integral_congr_ae (.of_forall fun u => ?_)
        show weigh l.ws _ * 1 = weigh l.ws _ * kept succeeds none l.v _ + weigh l.ws _ * kept fails none l.v _
        rw [← mul_add]
        refine congrArg (weigh l.ws _ * ·) ?_
        cases l.v with
        | nil => exact (zero_add (1 : ℝ)).symm
        | cons => exact (add_zero (1 : ℝ)).symm
      show over l.k _ [] + total one ls [] = (over l.k _ [] + total _ ls []) + (over l.k _ [] + total _ ls [])
      rw [here, ih (fun m hm => h1 m (List.mem_cons_of_mem _ hm)) fun m hm => h2 m (List.mem_cons_of_mem _ hm)]; ring
  exact sum g1 g2

theorem failure_share {d : Option (D (D α))} (m : Massive d M hs) (hd : Reads (flagged make) d e []) (pos : e.nonneg = true)
    (hp : weighs hs c (remaining fails e.leaves) Ts N p = true) (hc : (c.times M).agrees hs N' .one = true) : FailureShare d (bindValue d (some some)) (p.denote []) := by
  obtain ⟨s, h, s0, sum, f0⟩ := passed m hd pos
  have unit : c.denote [] * M.denote [] = 1 := by rw [← Term.times_value]; exact Term.agrees_value m.2 hc
  have w := (weighs_spec m.2 hp).1
  have nz : M.denote [] ≠ 0 := fun z => by rw [z, mul_zero] at unit; exact zero_ne_one unit
  refine ⟨_, s, m.1, h, s0, by linarith, ?_⟩
  rw [if_neg nz, ← w, eq_sub_iff_add_eq, eq_inv_of_mul_eq_one_left unit, div_eq_inv_mul, ← mul_add, add_comm, ← sum, inv_mul_cancel₀ nz]

theorem failure_mass {d : Option (D (D α))} (m : Massive d M hs) (hd : Reads (flagged make) d e []) (pos : e.nonneg = true)
    (hp : weighs hs .one (remaining fails e.leaves) Ts N p = true) : FailureMass d (bindValue d (some some)) (p.denote []) := by
  obtain ⟨s, h, s0, sum, f0⟩ := passed m hd pos
  have w := (weighs_spec m.2 hp).1
  rw [show Term.denote [] .one = 1 from rfl, one_mul] at w
  exact ⟨_, s, m.1, h, s0, by linarith, by linarith⟩

/-- Everything has failed. -/
theorem no_success {d : Option (D (D α))} (m : Massive d M hs) (hd : Reads (flagged make) d e []) (pos : e.nonneg = true) (h : (remaining succeeds e.leaves).isEmpty = true) :
    massValue (bindValue d (some some)) = some 0 := by
  have mass := (read_mass hd).symm.trans m.1
  obtain ⟨v, -⟩ := Program.settled (Program.positive pos) mass (kept_mild succeeds)
  refine ((success_mass d).trans (hd _ (kept succeeds none) (kept_tame _ _) fun v x => by cases v <;> rfl)).trans (v.trans (congrArg some ?_))
  rw [remaining_total, List.isEmpty_iff.1 h]; rfl

/-- The share of the successes is not positive. -/
theorem no_success_share {K : Term} {d : Option (D (D α))} (m : Massive d M hs) (hd : Reads (flagged make) d e []) (pos : e.nonneg = true)
    (hK : weighs hs c (remaining succeeds e.leaves) Ts N K = true) (hc : (c.times M).agrees hs N' .one = true) (z : none_ hs K = true) :
    massValue (bindValue d (some some)) = some 0 := by
  have mass := (read_mass hd).symm.trans m.1
  obtain ⟨v, -⟩ := Program.settled (Program.positive pos) mass (kept_mild succeeds)
  have h := ((success_mass d).trans (hd _ (kept succeeds none) (kept_tame _ _) fun v x => by cases v <;> rfl)).trans v
  obtain ⟨s, h', s0, sum, f0⟩ := passed m hd pos
  have same := Option.some.inj (h'.symm.trans h)
  rw [remaining_total] at same
  have unit : c.denote [] * M.denote [] = 1 := by rw [← Term.times_value]; exact Term.agrees_value m.2 hc
  have least : K.denote [] ≤ 0 := nothing_spec m.2 z
  rw [← (weighs_spec m.2 hK).1, ← same] at least
  have M0 : 0 ≤ M.denote [] := by linarith
  have c0 : 0 < c.denote [] := by
    rcases lt_or_ge 0 (c.denote []) with h | h
    · exact h
    · linarith [mul_nonpos_of_nonpos_of_nonneg h M0]
  exact h'.trans (congrArg some (le_antisymm (nonpos_of_mul_nonpos_right least c0) s0))

theorem no_success_of_none {d : Option (D (D α))} (m : Massive d M hs) (hd : Reads (flagged make) d e []) (pos : e.nonneg = true) (z : none_ hs M = true) :
    massValue (bindValue d (some some)) = some 0 := by
  obtain ⟨s, h, s0, sum, f0⟩ := passed m hd pos
  have M0 := Option.some.inj (m.1.symm.trans (no_mass m hd pos z))
  exact h.trans (congrArg some (by linarith))

theorem failure_none {d : Option (D (D α))} (m : Massive d M hs) (hd : Reads (flagged make) d e []) (pos : e.nonneg = true) (z : none_ hs M = true) :
    FailureShare d (bindValue d (some some)) 1 := by
  obtain ⟨s, h, s0, sum, f0⟩ := passed m hd pos
  have zero := no_mass m hd pos z
  have M0 := Option.some.inj (m.1.symm.trans zero)
  exact ⟨0, s, zero, h, s0, by linarith, (if_pos rfl).symm⟩
end
#qsym_check_axioms split
#qsym_check_axioms split₂
#qsym_check_axioms no_law
#qsym_check_axioms marked_no_law
#qsym_check_axioms no_choice
#qsym_check_axioms marked_no_choice
#qsym_check_axioms failure_share
#qsym_check_axioms failure_mass
#qsym_check_axioms failure_none
#qsym_check_axioms no_success
#qsym_check_axioms no_success_share
#qsym_check_axioms no_success_of_none
#qsym_check_axioms Cond.derived
#qsym_check_axioms Cond.refuted
#qsym_check_axioms Term.pinned
#qsym_check_axioms Sound.fixed
#qsym_check_axioms Reads.fixed
#qsym_check_axioms Meets.fixed
end Cells
end QSym.Distribution
