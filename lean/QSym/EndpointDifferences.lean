import QSym.CellGrid
import QSym.PieceTerm
import QSym.CountedSpline

/-! Repeated endpoint differences of an arbitrary real term. The checker
    can expand the endpoints while the statement keeps a finite sum. -/
noncomputable section
namespace QSym.Distribution.Cells.Differences
open RealTerm

def cube {n : ℕ} (width : Fin n → ℝ) (z : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ b : Fin n → Bool, (-1 : ℝ)^(∑ i, (b i).toNat) *
    f (z - ∑ i, if b i then width i else 0)

def vertices (ws : List Term) (x z : ℝ) (f : ℝ → ℝ) : ℝ :=
  cube (fun i => (ws.get i).denote [x]) z f

private theorem cube_succ {n : ℕ} (a : Fin (n+1) → ℝ) (z : ℝ) (f : ℝ → ℝ) :
    cube a z f = cube (fun i => a i.succ) z f -
      cube (fun i => a i.succ) (z - a 0) f := by
  unfold cube
  rw [← (Fin.consEquiv (n := n) (fun _ => Bool)).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Bool.toNat_true, Bool.toNat_false, if_true, Bool.false_eq_true, if_false, zero_add,
    pow_add, pow_one, neg_one_mul, neg_mul, Finset.sum_neg_distrib, ← sub_sub]
  rw [add_comm]
  simp only [sub_eq_add_neg, one_mul]

theorem vertices_cons (w : Term) (ws : List Term) (x z : ℝ) (f : ℝ → ℝ) :
    vertices (w :: ws) x z f =
      vertices ws x z f - vertices ws x (z - w.denote [x]) f :=
  cube_succ (n := ws.length) (fun i => ((w :: ws).get i).denote [x]) z f

def expand (f : Term) : List Term → Term → Term
  | [], z => f.put (fun i => match i with | 0 => z | _ => .zero)
  | w :: ws, z => .sub (expand f ws z) (expand f ws (.sub z w))

theorem expand_eq (f : Term) (ws : List Term) (x : ℝ) (z : Term) :
    (expand f ws z).denote [x] =
      vertices ws x (z.denote [x]) (fun t => f.denote [t]) := by
  induction ws generalizing z with
  | nil =>
    simp only [expand, vertices, cube, List.length_nil, Fintype.sum_unique,
      Finset.univ_eq_empty, Finset.sum_empty, pow_zero, one_mul, sub_zero]
    refine Term.put_value (vs := [z.denote [x]]) ?_ f
    rintro (_ | i) <;> rfl
  | cons w ws ih => rw [expand, Term.denote, ih, ih, vertices_cons, Term.denote]

theorem grouped (n : ℕ) (w : Term) (x z : ℝ) (f : ℝ → ℝ) :
    vertices (List.replicate n w) x z f =
      Uniform.Spline.alternating n (fun k => f (z - w.denote [x] * k)) := by
  induction n generalizing z with
  | zero => simp [vertices, cube, Uniform.Spline.alternating]
  | succ n ih =>
    rw [List.replicate_succ, vertices_cons, ih, ih, Uniform.Spline.alternating_succ]
    congr 1
    apply congrArg (Uniform.Spline.alternating n)
    funext k
    simp only [Nat.cast_add, Nat.cast_one, mul_add, mul_one, sub_sub]
    rw [add_comm]


inductive Steps where
  | box (ws : List Term)
  | equal (count : ℕ) (w : Term)

def Steps.widths : Steps → List Term
  | .box ws => ws
  | .equal n w => List.replicate n w

structure Formula where
  scale : Term
  start : Term
  body : Term
  steps : Steps

def Formula.piece (a : Formula) : Piece :=
  .term (.mul a.scale (expand a.body a.steps.widths a.start))

def Formula.value (a : Formula) (x : ℝ) : ℝ :=
  let z := a.start.denote [x]
  let f (t : ℝ) := a.body.denote [t]
  a.scale.denote [x] * match a.steps with
    | .box ws => vertices ws x z f
    | .equal n w => Uniform.Spline.alternating n (fun k => f (z - w.denote [x] * k))

theorem eq_value (a : Formula) (x : ℝ) : a.piece.denote [x] = a.value x := by
  rcases a with ⟨s,z,f,steps⟩
  cases steps <;> simp only [Formula.value, Formula.piece, Piece.denote, Term.denote,
    Steps.widths, expand_eq]
  rw [grouped]

def law (a : Formula) : Option (D ℝ) :=
  some (.density (fun x => some (a.value x)) some)

theorem law_eq (a : Formula) {y : Piece} (h : y = a.piece) :
    some (Uniform.Sweep.law (some y) []) = law a := by
  subst y
  have e : (fun x => some (a.piece.shown [x])) = fun x => some (a.value x) :=
    funext fun x => congrArg some ((Piece.shown_eq [x] _).trans (eq_value a x))
  exact congrArg (fun f => (some (.density f some) : Option (D ℝ))) e

theorem norm (a : Formula) {y : Piece} {d : Option (D ℝ)} (h : y = a.piece)
    (p : BoundedNormalized d (some (Uniform.Sweep.law (some y) []))) :
    BoundedNormalized d (law a) :=
  (law_eq a h) ▸ p

theorem raw (a : Formula) {y : Piece} {d : Option (D ℝ)} (h : y = a.piece)
    (p : BoundedEq d (some (Uniform.Sweep.law (some y) []))) :
    BoundedEq d (law a) :=
  (law_eq a h) ▸ p

#qsym_check_axioms vertices_cons
#qsym_check_axioms expand_eq
#qsym_check_axioms grouped
#qsym_check_axioms eq_value
#qsym_check_axioms law_eq
#qsym_check_axioms norm
#qsym_check_axioms raw
end QSym.Distribution.Cells.Differences
