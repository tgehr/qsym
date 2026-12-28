import QSym.CellGrid

/-! Collect the point masses of a discrete cell report. The locations can
be identified using the facts of the branch. This is separate from sorting
the leaves and computing their weights. -/
noncomputable section
namespace QSym.Distribution.Cells.Atoms
open RealTerm Uniform
variable [Values]
local notation "Points" => List (Term × Term)

def amount (g : ℝ → ℝ) : Points → ℝ
  | [] => 0
  | (w, x) :: xs => w.denote [] * g (x.denote []) + amount g xs

private theorem value (g : ℝ → ℝ) : ∀ xs : Points,
    integrate (Sweep.atoms xs) (fun x => some (g x)) = some (amount g xs)
  | [] => rfl
  | [(_, _)] => by rw [amount, amount, add_zero]; rfl
  | (_, _) :: b :: bs => by rw [Sweep.atoms, integrate, value g (b :: bs)]; rfl

def insert (w x : Term) : Points → Points
  | [] => [(w, x)]
  | (v, y) :: ys => if x = y then (.add w v, x) :: ys else (v, y) :: insert w x ys

private theorem inserted (g : ℝ → ℝ) (w x : Term) : ∀ ys : Points,
    amount g (insert w x ys) = w.denote [] * g (x.denote []) + amount g ys
  | [] => rfl
  | (v, y) :: ys => by
    rw [insert]
    split
    · subst y
      simp only [amount, Term.denote, add_mul, add_assoc]
    · rw [amount, inserted g w x ys, amount, add_left_comm]

variable [Knowledge] [Sound]

/-- Propose an equivalent location for each atom, then collect equal locations. -/
def collect (hs : List Fact) : Points → List (Term × Option Names) → Option Points
  | [], [] => some []
  | (w, x) :: xs, (y, n) :: ns =>
    if x.agrees hs n y then (collect hs xs ns).map (insert w y) else none
  | _, _ => none

variable {hs : List Fact}
private theorem collected (k : ∀ h ∈ hs, Fact.holds [] h) (g : ℝ → ℝ) :
    ∀ {xs ys ns}, collect hs xs ns = some ys → amount g xs = amount g ys
  | [], _, [], h => by cases h; rfl
  | [], _, _ :: _, h => by cases h
  | _ :: _, _, [], h => by cases h
  | (w, x) :: xs, _, (y, n) :: ns, h => by
    rw [collect] at h
    split at h
    · rename_i e
      obtain ⟨zs, hz, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [amount, inserted, Term.agrees_value k e, collected k g hz]
    · cases h

/-- Check the simplifications of the sums of the weights. -/
def weighs (hs : List Fact) : Points → Points → List (Option Names) → Bool
  | [], [], [] => true
  | (w, x) :: xs, (v, y) :: ys, n :: ns =>
    decide (x = y) && w.agrees hs n v && weighs hs xs ys ns
  | _, _, _ => false

private theorem weighed (k : ∀ h ∈ hs, Fact.holds [] h) (g : ℝ → ℝ) :
    ∀ {xs ys ns}, weighs hs xs ys ns = true → amount g xs = amount g ys
  | [], [], [], _ => rfl
  | (w, x) :: xs, (v, y) :: ys, n :: ns, h => by
    simp only [weighs, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [amount, amount, h.1.1, Term.agrees_value k h.1.2, weighed k g h.2]
  | [], [], _ :: _, h | [], _ :: _, _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by cases h

variable {d : Option (D ℝ)} {M : Term} {xs ys zs : Points}
  {ns : List (Term × Option Names)} {ks : List (Option Names)}

theorem raw (m : Massive d M hs) (xc : collect hs xs ns = some zs)
    (yc : weighs hs zs ys ks = true) {a : Option (D ℝ)}
    (h : BoundedEq a (some (Sweep.atoms xs))) : BoundedEq a (some (Sweep.atoms ys)) :=
  fun g f b => (h g f b).trans ((value g xs).trans ((congrArg some
    ((collected m.2 g xc).trans (weighed m.2 g yc))).trans (value g ys).symm))
#qsym_check_axioms raw

theorem norm (m : Massive d M hs) (xc : collect hs xs ns = some zs)
    (yc : weighs hs zs ys ks = true)
    (h : BoundedNormalized d (some (Sweep.atoms xs))) : BoundedNormalized d (some (Sweep.atoms ys)) :=
  h.elim fun z hz => ⟨z, hz.1, hz.2.1, raw m xc yc hz.2.2⟩
#qsym_check_axioms norm
end QSym.Distribution.Cells.Atoms
