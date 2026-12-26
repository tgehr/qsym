import QSym.RandomSearch
import QSym.ConsumingRow

/-! A checked window of two independently sampled rows. Read checks can
    float across conjunctions during normalization. Justify them on every
    row of the given length, separately from the matching probability. -/
noncomputable section
namespace QSym.Distribution.Automaton.Window
open IndependentProduct

variable {m n : ℕ}

abbrev Test := Row → Row → Option Bool

structure Valid (m n : ℕ) where
  read : Test
  sound : ∀ w x : List Bool, w.length = m → x.length = n → read (row w) (row x) = some true

structure Suffix (m n i : ℕ) where
  read : Test
  sound : ∀ w x : List Bool, w.length = m → x.length = n →
    read (row w) (row x) = some (equalAt (w.drop i) x i)

def member (i : ℕ) (h : i < n) : Valid m n where
  read := fun _ x => Binding.memberValue (Binding.inputDomain (some (x.2 0))) (some i)
  sound _ x _ hx := indexDomain x i (hx.symm ▸ h)

def starts (h : 0 < m) : Valid m n where
  read := fun w _ => Functions.nonzeroN.apply (some w.1)
  sound := by
    intro w x hw _
    simp [row, hw, Functions.nonzeroN, Function1.apply, h.ne']

def bound (i : ℕ) (h : i < m) : Valid m n where
  read := fun w _ => Functions.ltN.apply (some i) (some w.1)
  sound := by
    intro w x hw _
    simp only [row, lessNat, hw, decide_eq_true h]

def both (a b : Valid m n) : Valid m n where
  read := fun w x => Value.and (a.read w x) (b.read w x)
  sound w x hw hx := by rw [a.sound w x hw hx,b.sound w x hw hx]; rfl

def require {i : ℕ} (a : Valid m n) (b : Suffix m n i) : Suffix m n i where
  read := fun w x => Value.and (a.read w x) (b.read w x)
  sound w x hw hx := by
    rw [a.sound w x hw hx,b.sound w x hw hx,paired]; rfl

def guard {i : ℕ} (a : Valid m n) (b : Suffix m n i) : Suffix m n i where
  read := fun w x => Binding.guardValue (a.read w x) (b.read w x)
  sound w x hw hx := by rw [a.sound w x hw hx,b.sound w x hw hx]; rfl

def done : Suffix m n m where
  read := fun w _ => Value.not (Functions.nonzeroZ.apply
    (Functions.addZ.apply (Functions.castNZ.apply (some w.1)) (some (-(m : ℤ)))))
  sound := by
    intro w x hw _
    subst m
    simp [row, Functions.castNZ, Functions.nonzeroZ, Functions.addZ,
      Function1.apply, Function2.apply, Value.not,equalAt]

def cell (i : ℕ) (hi : i < m) (hj : i < n) (b : Suffix m n (i+1)) : Suffix m n i where
  read := fun w x => Value.and (Functions.eqB.apply (x.2 0 i) (w.2 0 i)) (b.read w x)
  sound := by
    intro w x hw hx
    have h : i < w.length := hw.symm ▸ hi
    have h' : i < x.length := hx.symm ▸ hj
    rw [b.sound w x hw hx,List.drop_eq_getElem_cons h]
    change Value.and (Functions.eqB.apply x[i]? w[i]?) _ = _
    rw [equalAt, List.getElem?_eq_getElem h, List.getElem?_eq_getElem h',boolEq,paired]
    simp

-- The same comparison may be returned directly or feed a branch
-- whose two exits return the tested Boolean. Keep this distinction
-- outside both the cell checks and the calculation of the weights.
def finish (branch : Bool) (d : Option (D (D Bool))) :=
  if branch then
    bindValue d (some fun μ => StagedRow.check μ fun t =>
      diracValue (Binding.conditionalValue (some t) (some (.dirac true)) (some (.dirac false))))
  else d

def compare (branch : Bool) (test : Valid m n) (bits : Suffix m n 0) (w x : Row) : Option (D (D Bool)) :=
  Binding.conditionalValue (Functions.leN.apply (some m) (some x.1))
    (finish branch (Binding.guardValue (test.read w x) (diracValue (diracValue (bits.read w x)))))
    (some (.dirac .zero))

theorem compared (branch : Bool) (test : Valid m n) (bits : Suffix m n 0) (w x : List Bool)
    (hw : w.length = m) (hx : x.length = n) (bound : m ≤ n) :
    compare branch test bits (row w) (row x) = some (.dirac (.dirac (equalAt w x 0))) := by
  unfold compare
  rw [test.sound w x hw hx,bits.sound w x hw hx,List.drop_zero]
  have hi : Functions.leN.apply (some m) (some (row x).1) = some true := by
    simp [Function2.apply, Functions.leN, row, hx, bound]
  rw [hi]
  cases branch <;> cases equalAt w x 0 <;>
    simp [finish, Binding.guardValue, Binding.conditionalValue, diracValue, StagedRow.check,
      BinaryWalk.point_bind, Value.not, Value.nonzero, massValue, integrate]

#qsym_check_axioms compared

/-- Projection through an arbitrary marked measure is not implied by
    equality on total tests. Discharge the partial inner integrals at
    point markers first, then transport this property through each row. -/
private def Projects (d : Option (D (D Bool))) : Prop :=
  ∀ t : Bool → ℝ, (d.bind fun μ => integrate μ (fun x => integrate x (fun b => some (t b)))) =
    (d.bind fun μ => integrate μ (fun x => some ((integrate x (fun b => some (t b))).getD 0)))

private theorem projects_row {u v : ℝ} {p : Option (D (D Row))}
    {k : D Row → Option (D (D Bool))} (draw : p = sampled m u v row)
    (ok : ∀ w, w.length = m → Projects (k (.dirac (row w)))) :
    Projects (bindValue p (some k)) := by
  suffices goal : ∀ r : ℕ, ∀ w : List Bool, w.length + r = m →
      Projects (bind (tree u v false true (fun ys => Presentation.dirac (row ys)) r w) k) by
    rw [draw]
    exact goal m [] (by simp)
  intro r
  induction r with
  | zero => intro w h; exact ok w h
  | succ r ih =>
    intro w h t
    simp only [tree, bind, integrate_addValue, integrate_scaleValue,
      ih (w ++ [false]) (by simp; omega) t, ih (w ++ [true]) (by simp; omega) t]

private theorem marked {a b : ℝ} {d : Option (D (D Bool))} (project : Projects d) (sum : a + b = 1)
    (raw : TotalEq d (withFailure (some (two a b false true)) 0)) :
    Marked 0 d (some (two a b false true)) := by
  have eq : TotalEq (bindValue d (some some)) (some (two a b false true)) := by
    intro t
    have hb : (bindValue d (some some)).bind (fun μ => integrate μ (fun b => some (t b))) =
        (d.bind fun μ => integrate μ (fun x => integrate x (fun b => some (t b)))) := by
      cases d with
      | none => rfl
      | some μ => exact integrate_bind μ some (fun b => some (t b))
    rw [hb,project t,raw (fun x => (integrate x (fun b => some (t b))).getD 0)]
    change some ((a * t false + b * t true) + 0 * 0) = some (a * t false + b * t true)
    simp
  refine ⟨normalize_two sum raw,eq,1,1,?_,?_,one_pos.le,le_rfl,by norm_num⟩
  · rw [raw.mass]
    change some ((a * 1 + b * 1) + 0 * 1) = _
    simp [sum]
  · rw [eq.mass]
    change some (a * 1 + b * 1) = _
    simp [sum]

def program (branch : Bool) (l r : Option (D (D Row))) (test : Valid m n) (bits : Suffix m n 0) :=
  bindValue l (some fun u => StagedRow.check u fun w =>
    bindValue r (some fun v => StagedRow.check v (compare branch test bits w)))

theorem law (branch : Bool) {l r : Option (D (D Row))} {u v q p a b : ℝ}
    (test : Valid m n) (bits : Suffix m n 0) (mn : m ≤ n)
    (left : l = sampled m u v row) (right : r = sampled n q p row)
    (uv : u + v = 1) (qp : q + p = 1)
    (hit : (u*q + v*p)^m = b) (miss : 1 - b = a) :
    Marked 0 (program branch l r test bits) (some (two a b false true)) ∧
    TotalEq (program branch l r test bits) (withFailure (some (two a b false true)) 0) := by
  have raw : TotalEq (program branch l r test bits) (withFailure (some (two a b false true)) 0) := by
    refine condition_row m u v
      (fun w => withFailure (product n q p false true (fun x => equalAt w x 0)) 0) left ?_
      (matching_words m n u v q p mn uv qp (by rw [hit,miss]) hit.symm)
    intro w hw
    simp only [StagedRow.check,checked_point]
    refine image_rows_raw n q p _ right ?_
    intro x hx
    rw [checked_point]
    exact compared branch test bits w x hw hx mn

  refine ⟨marked ?_ (by rw [← miss]; ring) raw, raw⟩
  apply projects_row left
  intro w hw
  simp only [StagedRow.check,checked_point]
  apply projects_row right
  intro x hx
  simp only [StagedRow.check,checked_point,compared branch test bits w x hw hx mn]
  intro t
  rfl

theorem rational (m n : ℕ) (u v q p a b : ℚ)
    {l r : Option (D (D Row))} (test : Valid m n) (bits : Suffix m n 0) (mn : m ≤ n)
    (left : l = sampled m u v row) (right : r = sampled n q p row)
    (uv : u + v = 1) (qp : q + p = 1)
    (hit : (u*q + v*p)^m = b) (miss : 1 - b = a) (branch : Bool := true) :
    Marked 0 (program branch l r test bits) (some (two a b false true)) ∧
    TotalEq (program branch l r test bits) (withFailure (some (two a b false true)) 0) :=
  law branch test bits mn left right (by exact_mod_cast uv) (by exact_mod_cast qp)
    (by exact_mod_cast hit) (by exact_mod_cast miss)

#qsym_check_axioms law
#qsym_check_axioms rational
end QSym.Distribution.Automaton.Window
