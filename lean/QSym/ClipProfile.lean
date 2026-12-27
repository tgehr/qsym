import QSym.CellGrid

/-! A clipped endpoint under an arbitrary elementary function. The cell
checker sees signed comparisons and masks. The result keeps the ordinary
min/max expression, including decisions on the output alone. -/
namespace QSym.Distribution.Cells.Profile
open RealTerm
noncomputable section

inductive Cases where
  | leaf (t : Term)
  | pick (p : Cond) (a b : Cases)

def Cases.atValue (x : ℝ) : Cases → ℝ
  | .leaf t => t.denote [x]
  | .pick p a b => if p.holds [x] then a.atValue x else b.atValue x

def Cases.chain (f : Term → Cases) : Cases → Cases
  | .leaf t => f t
  | .pick p a b => .pick p (a.chain f) (b.chain f)

private theorem chain_spec (x : ℝ) (f : Term → Cases) (g : ℝ → ℝ)
    (h : ∀ t, (f t).atValue x = g (t.denote [x])) (a : Cases) :
    (a.chain f).atValue x = g (a.atValue x) := by
  induction a with
  | leaf t => exact h t
  | pick p a b i j =>
    simp only [Cases.chain, Cases.atValue, i, j]
    split <;> rfl

inductive Edge where
  | plain (t : Term)
  | choose (p : Cond) (a b : Edge)
  | lower (a b : Edge)
  | upper (a b : Edge)

def Edge.atValue (x : ℝ) : Edge → ℝ
  | .plain t => t.denote [x]
  | .choose p a b => @ite _ (p.statement [x]) (p.decidable [x]) (a.atValue x) (b.atValue x)
  | .lower a b => max (a.atValue x) (b.atValue x)
  | .upper a b => min (a.atValue x) (b.atValue x)

def Edge.cases : Edge → Cases
  | .plain t => .leaf t
  | .choose p a b => .pick p a.cases b.cases
  | .lower a b => a.cases.chain fun u => b.cases.chain fun v => .pick (.le u v) (.leaf v) (.leaf u)
  | .upper a b => a.cases.chain fun u => b.cases.chain fun v => .pick (.le u v) (.leaf u) (.leaf v)

private theorem cases_spec (x : ℝ) (e : Edge) : e.cases.atValue x = e.atValue x := by
  induction e with
  | plain _ => rfl
  | choose p a b i j =>
    simp only [Edge.cases, Cases.atValue, Edge.atValue, i, j]
    split <;> rename_i h
    · exact (if_pos ((Cond.holds_statement [x] p).mp h)).symm
    · exact (if_neg (fun q => h ((Cond.holds_statement [x] p).mpr q))).symm
  | lower a b i j =>
    rw [Edge.cases, Edge.atValue, ← i, ← j]
    refine chain_spec x _ (fun v => max v (b.cases.atValue x)) ?_ _
    intro u
    refine chain_spec x _ (fun w => max (u.denote [x]) w) ?_ _
    intro v
    simp [Cases.atValue, Cond.holds, max_def]
  | upper a b i j =>
    rw [Edge.cases, Edge.atValue, ← i, ← j]
    refine chain_spec x _ (fun v => min v (b.cases.atValue x)) ?_ _
    intro u
    refine chain_spec x _ (fun w => min (u.denote [x]) w) ?_ _
    intro v
    simp [Cases.atValue, Cond.holds, min_def]

def Cases.piece (body : Term) : Cases → Piece
  | .leaf t => .term (body.put fun i => match i with | 0 => .atom 0 | 1 => t | _ => .zero)
  | .pick p a b => .add (.mask p (a.piece body)) (.mask (.not p) (b.piece body))

private theorem piece_spec (x : ℝ) (body : Term) (t : Cases) :
    (t.piece body).denote [x] = body.denote [x, t.atValue x] := by
  induction t with
  | leaf t =>
    refine Term.put_value (us := [x]) (vs := [x, t.denote [x]])
      (σ := fun i => match i with | 0 => .atom 0 | 1 => t | _ => .zero) ?_ body
    rintro (_ | _ | i) <;> rfl
  | pick p a b i j =>
    cases hp : p.holds [x] <;>
      simp [Cases.piece, Piece.denote, Cases.atValue, hp, Cond.holds, i, j]

def pieces : List (Term × Edge) → Piece
  | [] => .term .zero
  | (t, e) :: a => .add (e.cases.piece t) (pieces a)

def value (x : ℝ) : List (Term × Edge) → ℝ
  | [] => 0
  | (t, e) :: a => t.denote [x, e.atValue x] + value x a

private theorem sum_spec (x : ℝ) (s : List (Term × Edge)) :
    (pieces s).denote [x] = value x s := by
  induction s with
  | nil => rfl
  | cons u s h =>
    rcases u with ⟨t,e⟩
    simp only [pieces, value, Piece.denote, piece_spec, cases_spec, h]

theorem transport (xs : List (Term × Edge)) {y : Piece} (h : y = pieces xs)
    (P : Option (D ℝ) → Prop) (p : P (some (Uniform.Sweep.law (some y) []))) :
    P (some (.density (fun x => some (value x xs)) some)) := by
  subst y
  have e : (fun x => some ((pieces xs).shown [x])) = fun x => some (value x xs) :=
    funext fun x => congrArg some ((Piece.shown_eq [x] _).trans (sum_spec x xs))
  rwa [← e]

theorem norm (xs : List (Term × Edge)) {y : Piece} {d : Option (D ℝ)} (h : y = pieces xs)
    (p : BoundedNormalized d (some (Uniform.Sweep.law (some y) []))) :
    BoundedNormalized d (some (.density (fun x => some (value x xs)) some)) :=
  transport xs h (BoundedNormalized d) p

theorem raw (xs : List (Term × Edge)) {y : Piece} {d : Option (D ℝ)} (h : y = pieces xs)
    (p : BoundedEq d (some (Uniform.Sweep.law (some y) []))) :
    BoundedEq d (some (.density (fun x => some (value x xs)) some)) :=
  transport xs h (BoundedEq d) p

#qsym_check_axioms norm
#qsym_check_axioms raw
#qsym_check_axioms transport
end
end QSym.Distribution.Cells.Profile
