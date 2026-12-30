import QSym.AxiomCheck
import QSym.DistributionRankedInspection
import QSym.Binding

/-! A single backward edge under a probability query need not preserve
continuity. Prove its action on finite, total rows first. Rank then
determines which row is read, independently of the state representation. -/
noncomputable section
namespace QSym.RankedRows
open Distribution
variable {α β σ : Type}

abbrev Law (α : Type) := D (D α)
abbrev C (α : Type) := Option (Law α)

def point (a : α) : C α := some (.dirac (.dirac a))
def fault : C α := some (.dirac .zero)
def bad (m : D α) := Value.not (Value.nonzero (massValue (some m)))
def seqC (d : C α) (k : α → C β) : C β :=
  bindValue d (some fun m => Binding.conditionalValue (bad m) fault (bindValue (some m) (some k)))

theorem seq_point (x : α) (k : α → C β) : seqC (point x) k = k x := by
  simp [seqC, point, bindValue, Distribution.bind, bad, massValue, integrate,
    Value.nonzero, Value.not, Binding.conditionalValue]

theorem seq_fault (k : α → C β) : seqC fault k = fault := by
  simp [seqC, bindValue, Distribution.bind, fault, bad, massValue, integrate, Value.nonzero,
    Value.not, Binding.conditionalValue]

def failure (m : D α) := Value.mask (bad m) (some ((1 : ℤ) : ℝ))
def errorMass (d : Law α) := massValue (weight failure d)

theorem point_error {c : C α} {x : α} (h : c = point x) :
    c.bind errorMass = some 0 := by
  simp [h, point, errorMass, failure, weight, bad, massValue, integrate, Value.mask,
    Value.mul, Value.nonzero, Value.not]

def inferC (c : C α) : C (Law α) :=
  c.bind fun d => (massValue (some d)).bind fun z =>
    Binding.conditionalValue (Value.nonzero (some z))
      (diracValue (diracValue (scaleValue
        (Value.mul (some ((1 : ℤ) : ℝ)) (Value.inv (some z))) (some d)))) fault

def inspect (c : C α) : C ℝ :=
  seqC (inferC c) fun d => diracValue (diracValue (errorMass d))

/-- Totality matters here. An empty measure and an empty marker have different semantics. -/
def Stats (c : C α) (b : Bool) : Prop :=
  ∃ d r, c = some d ∧ massValue (some d) = some 1 ∧ errorMass d = some r ∧
    0 ≤ r ∧ (r = 0 ↔ b = false)

theorem inspect_stats {c : C α} {b : Bool} (h : Stats c b) :
    ∃ r, inspect c = point r ∧ (r = 0 ↔ b = false) := by
  obtain ⟨d,r,rfl,hm,he,_,hz⟩ := h
  have hi : inferC (some d) = point (.scale 1 d) := by
    simp [inferC, hm, Value.nonzero, Value.inv, Value.mul, Binding.conditionalValue, point,
      diracValue, scaleValue]
  have hs : errorMass (.scale 1 d) = some r := by
    unfold errorMass massValue at he ⊢
    simp only [weight]
    cases hw : weight failure d <;> simp_all [scaleValue, Option.some_bind, Option.none_bind,
      integrate, Value.mul, one_mul, reduceCtorEq]
  exact ⟨r, by rw [inspect, hi, seq_point, hs]; rfl, hz⟩

def probability (q : ℚ) : ℝ := if q.den = 1 then (q.num : ℝ) else (q : ℝ)
def toss (p : ℝ) (y n : C α) : C α :=
  let coin := Presentation.add (.scale (((1 : ℤ) : ℝ) + ((-1 : ℤ) : ℝ) * p) (.dirac false))
    (.scale p (.dirac true))
  seqC (bindValue (some coin) (some point))
    fun b => Binding.conditionalValue (some b) y n

theorem toss_stats {p : ℝ} (hp : 0 < p) (hq : p < 1) {y n : C α} {a b : Bool}
    (hy : Stats y a) (hn : Stats n b) : Stats (toss p y n) (a || b) := by
  obtain ⟨u,x,rfl,mu,eu,hx,zx⟩ := hy
  obtain ⟨v,z,rfl,mv,ev,hz,zz⟩ := hn
  let d := Presentation.add (.scale (1-p) v) (.scale p u)
  have eq : toss p (some u) (some v) = some d := by
    simp [toss, seqC, bindValue, Distribution.bind, point, addValue, scaleValue, bad,
      massValue, integrate, Value.nonzero, Value.not, Binding.conditionalValue, d, sub_eq_add_neg]
  refine ⟨d, (1-p)*z+p*x, eq, ?_, ?_, ?_, ?_⟩
  · simp only [massValue, Option.some_bind] at mu mv ⊢
    simp [d, integrate, mu, mv, Value.mul, Value.add]
  · unfold errorMass massValue at eu ev ⊢
    simp only [d, weight]
    cases hu : weight failure u <;> cases hv : weight failure v <;>
      simp_all [addValue, scaleValue, Option.some_bind, Option.none_bind, integrate,
        Value.mul, Value.add, reduceCtorEq, d, weight, Option.some.injEq]
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hq.le) hz) (mul_nonneg hp.le hx)
  · rw [add_eq_zero_iff_of_nonneg (mul_nonneg (sub_nonneg.mpr hq.le) hz) (mul_nonneg hp.le hx)]
    simp [mul_eq_zero, hp.ne', (sub_pos.mpr hq).ne', zx, zz, and_comm]

def natReal (n : ℕ) := Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply (some n)))

/-- Retain the original partial expression. A proof of definedness is
enough to classify its marker, without normalizing its value. -/
abbrev Atom (α : Type) := { x : Option α // ∃ y, x = some y }

def value (x : α) : Atom α := ⟨some x, x, rfl⟩
def natural (n : ℕ) : Atom ℝ :=
  ⟨natReal n, n, by simp [natReal, Functions.castQR, Functions.castZQ, Functions.castNZ, Function1.apply]⟩

/-- The observer can discard the payload. Keep it in the actual
result, including when the initial and recurrent values differ. -/
def row : Option (Atom α) → C α
  | none => fault
  | some x => diracValue (diracValue x.val)

theorem row_stats (x : Option (Atom α)) : Stats (row x) x.isNone := by
  cases x with
  | none =>
    refine ⟨_,1,rfl,rfl,?_,zero_le_one,by simp⟩
    simp [errorMass, failure, weight, bad, massValue, integrate, Value.mask, Value.mul,
      Value.nonzero, Value.not]
  | some a =>
    obtain ⟨y,hy⟩ := a.property
    rw [row, hy]
    simp only [Option.isNone_some]
    refine ⟨_,0,rfl,rfl,?_,le_rfl,by simp⟩
    simp [errorMass, failure, weight, bad, massValue, integrate, Value.mask, Value.mul,
      Value.nonzero, Value.not]

inductive Tree (α : Type) where
  | leaf (x : Atom α)
  | fail
  | read
  | coin (q : ℚ) (valid : 0 < q ∧ q < 1) (yes no : Tree α)

def Tree.run (r : C α) : Tree α → C α
  | .leaf x => row (some x)
  | .fail => fault
  | .read => r
  | .coin q _ y n => toss (probability q) (y.run r) (n.run r)

def Tree.error (b : Bool) : Tree α → Bool
  | .leaf _ => false
  | .fail => true
  | .read => b
  | .coin _ _ y n => y.error b || n.error b

theorem Tree.stats (t : Tree α) {r : C α} {b : Bool} (h : Stats r b) :
    Stats (t.run r) (t.error b) := by
  induction t with
  | read => exact h
  | leaf x => exact row_stats (some x)
  | fail => exact row_stats (none : Option (Atom α))
  | coin q valid y n iy in' =>
    have eq : probability q = (q : ℝ) := by
      unfold probability
      split
      · rw [Rat.cast_def]; simp_all
      · rfl
    rw [run, error, eq]
    exact toss_stats (by exact_mod_cast valid.1) (by exact_mod_cast valid.2) iy in'

structure Test (α : Type) where
  tree : Tree α
  equal : Bool
  yes : Option (Atom α)
  no : Option (Atom α)

def Test.run (t : Test α) (read : C α) : C α :=
  seqC (inspect (t.tree.run read)) fun p =>
    let nz := Value.nonzero (Value.add (some p) (Value.mul (some ((-1 : ℤ) : ℝ)) (natReal 0)))
    (if t.equal then Value.not nz else nz).bind fun b =>
      Binding.conditionalValue (some b) (row t.yes) (row t.no)

def Test.next (t : Test α) (x : Option (Atom α)) :=
  if t.tree.error x.isNone == t.equal then t.no else t.yes

theorem Test.step (t : Test α) (x : Option (Atom α)) : t.run (row x) = row (t.next x) := by
  obtain ⟨r,h,hz⟩ := inspect_stats (t.tree.stats (row_stats x))
  rw [run, h, seq_point]
  cases he : t.tree.error x.isNone <;> cases hq : t.equal <;>
    simp [next, he, hq, natReal, Functions.castQR, Functions.castZQ, Functions.castNZ,
      Function1.apply, Value.mul, Value.add, Value.nonzero, Value.not, Binding.conditionalValue, hz]

def eqN (n m : Option ℕ) :=
  Value.not (Functions.nonzeroZ.apply (Functions.addZ.apply (Functions.castNZ.apply n)
    (Functions.mulZ.apply (some (-1)) (Functions.castNZ.apply m))))

def even (n : ℕ) :=
  eqN (Functions.mulN.apply (some 2) (Functions.divN.apply (some n) (some 2))) (some n)

theorem eqN_eq (m n : ℕ) : eqN (some m) (some n) = some (decide (m = n)) := by
  simp [eqN, Functions.castNZ, Functions.nonzeroZ, Functions.addZ, Functions.mulZ,
    Function1.apply, Function2.apply, Value.not, ← sub_eq_add_neg, sub_eq_zero]

theorem even_eq (n : ℕ) : even n = some (decide (n % 2 = 0)) := by
  have e : even n = eqN (some (2 * (n / 2))) (some n) := by
    simp [even, Functions.mulN, Functions.divN, Function2.apply]
    rfl
  rw [e, eqN_eq]
  simp [show 2 * (n / 2) = n ↔ n % 2 = 0 by omega]

/-- A finite proposal. The certificate checks all edges including the
back edge, rather than inferring periodicity by sampling a prefix. -/
structure Orbit (α : Type) where
  base : Option (Atom α)
  odd : Option (Atom α)
  positiveEven : Option (Atom α)
  skipBase : Bool
  flat : Bool

def Orbit.atRank (o : Orbit α) (n : ℕ) :=
  if n = 0 then o.base else if n % 2 = 0 then o.positiveEven else o.odd

def marker : Option (Atom α) → Option (D α)
  | none => zeroValue
  | some x => diracValue x.val

theorem marker_row (v : Option (Atom α)) : diracValue (marker v) = row v := by
  cases v <;> rfl

def atZero (n : ℕ) := Value.not (Functions.nonzeroZ.apply (Functions.castNZ.apply (some n)))

theorem atZero_eq (n : ℕ) : atZero n = some (decide (n = 0)) := by
  simp [atZero, Functions.nonzeroZ, Functions.castNZ, Function1.apply, Value.not]

def Orbit.term (o : Orbit α) (n : ℕ) : C α :=
  if o.skipBase then
    if o.flat then row o.odd else
      Binding.conditionalValue (even n) (row o.positiveEven) (row o.odd)
  else
    let tail := if o.flat then marker o.odd else
      Binding.conditionalValue (even n) (marker o.positiveEven) (marker o.odd)
    diracValue (Binding.conditionalValue (atZero n) (marker o.base) tail)

structure Valid (t : Test α) (o : Orbit α) : Prop where
  first : t.next o.base = o.odd
  second : t.next o.odd = o.positiveEven
  back : t.next o.positiveEven = o.odd
  initial : o.skipBase = true → o.base = o.positiveEven
  steady : o.flat = true → o.odd = o.positiveEven

theorem Valid.step {t : Test α} {o : Orbit α} (h : Valid t o) (n : ℕ) :
    t.next (o.atRank n) = o.atRank (n+1) := by
  unfold Orbit.atRank
  simp only [Nat.succ_ne_zero, ↓reduceIte]
  split_ifs <;> first | omega | exact h.first | exact h.second | exact h.back

theorem Valid.term {t : Test α} {o : Orbit α} (h : Valid t o) (n : ℕ) :
    o.term n = row (o.atRank n) := by
  have hi := h.initial
  have hs := h.steady
  simp only [Orbit.term, even_eq, atZero_eq, Binding.conditionalValue, Option.some_bind,
    decide_eq_true_eq, Orbit.atRank]
  split_ifs <;> simp_all [marker_row]

structure Descent (σ α : Type) where
  rank : σ → ℕ
  branch : σ → C α → C α → C α
  read : σ → (σ → C α) → C α
  zero : ∀ x a b, branch x a b = if rank x = 0 then a else b
  lower : ∀ x, 0 < rank x → ∃ y, rank x = rank y + 1 ∧ ∀ f, read x f = f y

def body (d : Descent σ α) (t : Test α) (o : Orbit α) (f : σ → C α) (x : σ) :=
  d.branch x (row o.base) (t.run (d.read x f))

theorem solve (d : Descent σ α) (t : Test α) (o : Orbit α) (h : Valid t o) (x : σ) :
    (Atomic.functionValue (some fun f => some (body d t o f))).bind (· x) = o.term (d.rank x) := by
  have lower : Atomic.ReadsLower d.rank (body d t o) := by
    intro s f g agree
    simp only [body, d.zero]
    split
    · rfl
    · obtain ⟨y,hy,read⟩ := d.lower s (by omega)
      rw [read, read, agree y (by omega)]
  let f := fun s => row (o.atRank (d.rank s))
  have fixed : body d t o f = f := by
    funext s
    rw [body, d.zero]
    split
    · simp [f, Orbit.atRank, *]
    · obtain ⟨y,hy,read⟩ := d.lower s (by omega)
      rw [read]
      simp only [f, hy, t.step, h.step]
  rw [Atomic.ranked_functionValue lower, ← Atomic.rankedValue_unique lower fixed, h.term]
  rfl

def counter (α : Type) : Descent ℕ α where
  rank n := n
  branch n a b := (eqN (some n) (some 0)).bind fun test => Binding.conditionalValue (some test) a b
  read n f := seqC (Binding.conditionalValue (Functions.leN.apply (some 1) (some n))
    (diracValue (diracValue (Functions.subN.apply (some n) (some 1)))) fault) f
  zero n a b := by simp [eqN_eq, Binding.conditionalValue]
  lower n h := by
    refine ⟨n-1, by omega, ?_⟩
    intro f
    have hn : 1 ≤ n := h
    simp [Functions.leN, Functions.subN, Function2.apply, hn, Binding.conditionalValue]
    exact seq_point (n-1) f

/-- The slice payload may have arbitrary representation and need not be
total. The rank proof uses only the bounds check and computed length. -/
def suffix (α : Type) (payload : (ℕ × β) → Option ℕ → Option ℕ → β) : Descent (ℕ × β) α where
  rank := Prod.fst
  branch x a b := seqC (diracValue (diracValue (eqN (some x.1) (some 0))))
    (fun test => Binding.conditionalValue (some test) a b)
  read x f :=
    let hi := Functions.castNZ.apply (some x.1)
    let lo := some (1 : ℤ)
    let nonneg := Functions.leZ.apply (some 0) lo
    let ord := Functions.leZ.apply lo hi
    let bounded := Functions.leZ.apply hi hi
    let pos := fun z => Functions.floorN.apply (Functions.castQR.apply (Functions.castZQ.apply z))
    let size := Functions.subN.apply (pos hi) (pos lo)
    seqC (Binding.conditionalValue (Value.and (Value.and nonneg ord) bounded)
      (diracValue (diracValue (size.bind fun n => some (n, payload x (pos lo) size)))) fault) f
  zero x a b := by
    rw [eqN_eq]
    change seqC (point _) _ = _
    rw [seq_point]
    simp [Binding.conditionalValue]
  lower x h := by
    have hx : (1 : ℤ) ≤ x.1 := by omega
    have hn : 1 ≤ x.1 := h
    simp [Functions.castNZ, Functions.castZQ, Functions.castQR, Functions.leZ,
      Functions.floorN, Functions.subN, Function1.apply, Function2.apply, hx, hn,
      Value.and, Binding.conditionalValue]
    refine ⟨_, (by omega : x.1 = x.1 - 1 + 1), payload x (some 1) (some (x.1-1)), ?_⟩
    intro f
    exact seq_point (x.1-1, payload x (some 1) (some (x.1-1))) f

#qsym_check_axioms solve

/-- A callback parameter need not have a total law. Keep the two
partial scalar integrals independent. In particular an unknown mass is
not a failed assertion, and zero mass short-circuits the error query. -/
def failures (r : C α) := massValue (weightValue (some failure) r)

private theorem failure_scale (p : ℝ) (x : C α) :
    failures (scaleValue (some p) x) = Value.mul (some p) (failures x) := by
  cases x with
  | none => rfl
  | some d =>
    change massValue (scaleValue (some p) (weight failure d)) = _
    exact mass_scaleValue _ _

private theorem failure_add (x y : C α) :
    failures (addValue x y) = Value.add (failures x) (failures y) := by
  cases x with
  | none => rfl
  | some d =>
    cases y with
    | none =>
      change none = Value.add (failures (some d)) none
      cases failures (some d) <;> rfl
    | some e => exact mass_addValue (weight failure d) (weight failure e)

private theorem toss_eq (p : ℝ) (y n : C α) :
    toss p y n = addValue (scaleValue (some (1-p)) n) (scaleValue (some p) y) := by
  simp [toss, seqC, bindValue, Distribution.bind, point, addValue, scaleValue, bad,
    massValue, integrate, Value.nonzero, Value.not, Binding.conditionalValue, sub_eq_add_neg]

def Tree.fold (r a b : Option ℝ) : Tree α → Option ℝ
  | .leaf _ => a
  | .fail => b
  | .read => r
  | .coin q _ y n =>
    let p := probability q
    Value.add (Value.mul (some (((1 : ℤ) : ℝ) + ((-1 : ℤ) : ℝ) * p)) (n.fold r a b))
      (Value.mul (some p) (y.fold r a b))

def one := some ((1 : ℤ) : ℝ)
def zero := some ((0 : ℤ) : ℝ)

private theorem Tree.total (t : Tree α) (x : C α) :
    massValue (t.run x) = t.fold (massValue x) one one := by
  induction t with
  | read => rfl
  | leaf x =>
    obtain ⟨y,hy⟩ := x.property
    simp [run, fold, one, row, hy, diracValue, massValue, integrate]
  | fail => simp [run, fold, one, fault, massValue, integrate]
  | coin q _ y n iy ih =>
    simp only [run, toss_eq, mass_addValue, mass_scaleValue, iy, ih, fold]
    simp [sub_eq_add_neg]

private theorem Tree.failed (t : Tree α) (x : C α) :
    failures (t.run x) = t.fold (failures x) zero one := by
  induction t with
  | read => rfl
  | leaf x =>
    obtain ⟨y,hy⟩ := x.property
    simp [run, fold, one, zero, failures, row, hy, diracValue, weightValue, weight, failure, bad,
      massValue, integrate, Value.mask, Value.mul, Value.nonzero, Value.not]
  | fail =>
    simp [run, fold, one, zero, failures, fault, weightValue, weight, failure, bad,
      massValue, integrate, Value.mask, Value.mul, Value.nonzero, Value.not]
  | coin q _ y n iy ih =>
    simp only [run, toss_eq, failure_add, failure_scale, iy, ih, fold]
    simp [sub_eq_add_neg]

def Test.choose (t : Test α) (m e : Option ℝ) : C α :=
  diracValue (Binding.conditionalValue (Value.nonzero m)
    (Binding.conditionalValue (Value.nonzero e)
      (marker (if t.equal then t.no else t.yes))
      (marker (if t.equal then t.yes else t.no)))
    zeroValue)

private theorem Test.observe (t : Test α) (x : C α) :
    seqC (inspect x) (fun p =>
      let nz := Value.nonzero (Value.add (some p) (Value.mul (some ((-1 : ℤ) : ℝ)) (natReal 0)))
      (if t.equal then Value.not nz else nz).bind fun b =>
        Binding.conditionalValue (some b) (row t.yes) (row t.no)) =
    t.choose (massValue x) (failures x) := by
  cases x with
  | none => rfl
  | some d =>
    cases eq : massValue (some d) with
    | none => simp [inspect, inferC, eq, choose, seqC, bindValue, Value.nonzero, Binding.conditionalValue, diracValue]
    | some z =>
      by_cases hz : z = 0
      · subst z
        have h : inferC (some d) = fault := by
          simp [inferC, eq, Value.nonzero, Binding.conditionalValue]
        rw [inspect, h, seq_fault, seq_fault]
        simp [choose, Value.nonzero, Binding.conditionalValue, fault, zeroValue, diracValue]
      have hi : inferC (some d) = point (.scale z⁻¹ d) := by
        simp [inferC, eq, hz, Value.nonzero, Value.inv, Value.mul,
          Binding.conditionalValue, point, diracValue, scaleValue]
      have he : errorMass (.scale z⁻¹ d) = Value.mul (some z⁻¹) (failures (some d)) :=
        failure_scale _ (some d)
      rw [inspect, hi, seq_point, he]
      cases hr : failures (some d) with
      | none =>
        simp [Value.mul, seqC, bindValue, diracValue, choose, Value.nonzero, Binding.conditionalValue, hz]
      | some r =>
        change seqC (point (z⁻¹*r)) _ = _
        rw [seq_point]
        cases ht : t.equal <;> by_cases h : r = 0 <;>
          simp [choose, natReal, Functions.castQR, Functions.castZQ, Functions.castNZ,
            Function1.apply, Value.mul, Value.add, Value.nonzero, Value.not, Binding.conditionalValue, hz, ht, h, marker_row]

theorem Test.openRow (t : Test α) (r : C α) :
    t.run r = t.choose (t.tree.fold (massValue r) one one) (t.tree.fold (failures r) zero one) := by
  rw [run, t.observe, Tree.total, Tree.failed]

#qsym_check_axioms Test.openRow
end QSym.RankedRows
