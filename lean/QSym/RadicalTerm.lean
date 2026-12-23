import QSym.FiniteLaw

/-! Products of roots, powers of π and exponentials. The atoms of real
expressions are written with others whose squares are numbers, or which are
only known to be different from zero. A polynomial is then reduced by these
relations, so that `√2 * √3 = √6` or `exp (-1) * exp 1 = 1` is one
computation. -/
noncomputable section
namespace QSym.RealTerm
open AlgebraCertificate (Monomial)

/-- The term at an index. -/
def termAt : List Term → ℕ → Term
  | [], _ => .zero
  | t :: _, 0 => t
  | _ :: ts, i+1 => termAt ts i

/-- Atoms replaced by expressions, and the others behind them moved to `n`. -/
def Term.write (ts : List Term) (n : ℕ) : Term → Term
  | atom i => if i < ts.length then termAt ts i else .atom (i - ts.length + n)
  | neg a => .neg (a.write ts n)
  | inv a => .inv (a.write ts n)
  | add a b => .add (a.write ts n) (b.write ts n)
  | sub a b => .sub (a.write ts n) (b.write ts n)
  | mul a b => .mul (a.write ts n) (b.write ts n)
  | div a b => .div (a.write ts n) (b.write ts n)
  | pow a k => .pow (a.write ts n) k
  | t => t

/-- What is known of an atom: nothing, that it is not zero, or its square. -/
inductive Relation where
  | free
  | unit
  | square (c : ℚ)

def Relation.holds : Relation → ℝ → Prop
  | free, _ => True
  | unit, y => y ≠ 0
  | square c, y => y * y = c ∧ y ≠ 0

def Relations : List Relation → List ℝ → Prop
  | r :: rs, y :: ys => r.holds y ∧ Relations rs ys
  | _, _ => True

def relationAt : List Relation → ℕ → Relation
  | [], _ => .free
  | r :: _, 0 => r
  | _ :: rs, i+1 => relationAt rs i

private theorem relation_holds : ∀ (rs : List Relation) (ys zs : List ℝ), Relations rs ys → rs.length ≤ ys.length →
    ∀ i, (relationAt rs i).holds (atomAt (ys ++ zs) i)
  | [], _, _, _, _, _ => trivial
  | _ :: _, _ :: _, _, h, _, 0 => h.1
  | _ :: rs, _ :: ys, zs, h, n, i+1 => relation_holds rs ys zs h.2 (by simpa using n) i
  | _ :: _, [], _, _, n, _ => by simp at n

/-- The even power `2m` of an atom with the square `c`, and what is left. -/
def squares (c : ℚ) (x k : ℕ) (q : ℚ) (m : Monomial) : ℚ × Monomial :=
  if k % 2 = 0 then (q * c ^ (k / 2), m) else (q * c ^ (k / 2), (x, 1) :: m)

/-- The coefficient where a power of the inverse is written as one of the atom. -/
def turned (c : ℚ) (x k : ℕ) (q : ℚ) : ℚ := if x % 2 = 0 then q else q * (c⁻¹) ^ k

/-- One more power in front of a reduced monomial with its coefficient. -/
def push (rs : List Relation) (x k : ℕ) (q : ℚ) (m : Monomial) : ℚ × Monomial :=
  match relationAt rs (x / 2) with
  | .free => (q, (x, k) :: m)
  | .unit =>
    match m with
    | (y, j) :: m' =>
      if y = flip x then (if k = j then (q, m') else if j < k then (q, (x, k - j) :: m') else (q, (y, j - k) :: m'))
      else (q, (x, k) :: m)
    | [] => (q, [(x, k)])
  | .square c =>
    match m with
    | (y, j) :: m' =>
      if y = x / 2 * 2 then squares c (x / 2 * 2) (k + j) (turned c x k q) m' else squares c (x / 2 * 2) k (turned c x k q) m
    | [] => squares c (x / 2 * 2) k (turned c x k q) []

def reduced (rs : List Relation) : Monomial → ℚ × Monomial
  | [] => (1, [])
  | (x, k) :: m => push rs x k (reduced rs m).1 (reduced rs m).2

private theorem even_variable (ys : List ℝ) (x : ℕ) : variableAt ys (x / 2 * 2) = atomAt ys (x / 2) := by
  unfold variableAt
  rw [if_pos (by omega), show x / 2 * 2 / 2 = x / 2 by omega]

private theorem squares_value (ys : List ℝ) (c : ℚ) (x k : ℕ) (q : ℚ) (m : Monomial)
    (h : variableAt ys x * variableAt ys x = c) :
    ((squares c x k q m).1 : ℝ) * monomialValue (variableAt ys) (squares c x k q m).2 =
      q * (variableAt ys x ^ k * monomialValue (variableAt ys) m) := by
  have p : variableAt ys x ^ (2 * (k / 2)) = (c : ℝ) ^ (k / 2) := by rw [pow_mul, sq, h]
  unfold squares
  split_ifs with e
  · rw [show k = 2 * (k / 2) by omega, p, show 2 * (k / 2) / 2 = k / 2 by omega]
    push_cast; ring
  · conv_rhs => rw [show k = 2 * (k / 2) + 1 by omega, pow_succ, p]
    simp only [monomialValue, pow_one]
    push_cast; ring

private theorem push_value (rs : List Relation) (ys : List ℝ) (hr : ∀ i, (relationAt rs i).holds (atomAt ys i))
    (x k : ℕ) (q : ℚ) (m : Monomial) :
    ((push rs x k q m).1 : ℝ) * monomialValue (variableAt ys) (push rs x k q m).2 =
      q * (variableAt ys x ^ k * monomialValue (variableAt ys) m) := by
  have holds := hr (x / 2)
  unfold push
  cases hs : relationAt rs (x / 2) with
  | free => rfl
  | unit =>
    rw [hs] at holds
    have nz : variableAt ys x ≠ 0 := by
      unfold variableAt; split_ifs
      · exact holds
      · exact inv_ne_zero holds
    cases m with
    | nil => rfl
    | cons z m =>
      obtain ⟨y, j⟩ := z
      simp only
      split_ifs with hy hk hj
      · subst hy hk
        have e : variableAt ys x ^ k * (variableAt ys x)⁻¹ ^ k = 1 := by rw [← mul_pow, mul_inv_cancel₀ nz, one_pow]
        simp only [monomialValue, flip_value]
        rw [← mul_assoc (variableAt ys x ^ k), e, one_mul]
      · subst hy
        have e : variableAt ys x ^ k * (variableAt ys x)⁻¹ ^ j = variableAt ys x ^ (k - j) := by
          rw [pow_sub₀ _ nz hj.le, inv_pow]
        simp only [monomialValue, flip_value]
        rw [← mul_assoc (variableAt ys x ^ k), e]
      · subst hy
        have e : variableAt ys x ^ k * (variableAt ys x)⁻¹ ^ j = (variableAt ys x)⁻¹ ^ (j - k) := by
          rw [pow_sub₀ _ (inv_ne_zero nz) (by omega), inv_pow, inv_pow, inv_inv, mul_comm]
        simp only [monomialValue, flip_value]
        rw [← mul_assoc (variableAt ys x ^ k), e]
      · rfl
  | square c =>
    rw [hs] at holds
    obtain ⟨sq, nz⟩ := holds
    have hc : (c : ℝ) ≠ 0 := by rw [← sq]; exact mul_ne_zero nz nz
    have he : variableAt ys (x / 2 * 2) * variableAt ys (x / 2 * 2) = c := by rw [even_variable]; exact sq
    -- The inverse is the atom over its square.
    have hx : (turned c x k q : ℝ) * variableAt ys (x / 2 * 2) ^ k = q * variableAt ys x ^ k := by
      rw [even_variable]
      unfold turned variableAt
      split_ifs with e
      · rfl
      · push_cast
        rw [mul_assoc, ← mul_pow]
        congr 2
        rw [← sq, mul_inv, mul_assoc, inv_mul_cancel₀ nz, mul_one]
    cases m with
    | nil =>
      refine (squares_value ys c _ _ _ _ he).trans ?_
      rw [← mul_assoc, hx, mul_assoc]
    | cons z m =>
      obtain ⟨y, j⟩ := z
      simp only
      split_ifs with hy
      · subst hy
        refine (squares_value ys c _ _ _ _ he).trans ?_
        rw [pow_add, mul_assoc, ← mul_assoc, hx, mul_assoc]; rfl
      · refine (squares_value ys c _ _ _ _ he).trans ?_
        rw [← mul_assoc, hx, mul_assoc]

private theorem reduced_value (rs : List Relation) (ys : List ℝ) (hr : ∀ i, (relationAt rs i).holds (atomAt ys i)) (m : Monomial) :
    ((reduced rs m).1 : ℝ) * monomialValue (variableAt ys) (reduced rs m).2 = monomialValue (variableAt ys) m := by
  induction m with
  | nil => simp [reduced, monomialValue]
  | cons z m ih =>
    obtain ⟨x, k⟩ := z
    rw [reduced, push_value rs ys hr, monomialValue, ← ih]; ring

/-- A polynomial reduced by the relations. -/
def reducePoly (rs : List Relation) : Poly → Poly
  | [] => []
  | (m, c) :: p => insert (reduced rs m).2 (c * (reduced rs m).1) (reducePoly rs p)

private theorem reducePoly_value (rs : List Relation) (ys : List ℝ) (hr : ∀ i, (relationAt rs i).holds (atomAt ys i)) (p : Poly) :
    value (variableAt ys) (reducePoly rs p) = value (variableAt ys) p := by
  induction p with
  | nil => rfl
  | cons z p ih =>
    obtain ⟨m, c⟩ := z
    rw [reducePoly, insert_value, ih, value]
    push_cast
    rw [mul_assoc, reduced_value rs ys hr]

/-- Equal modulo the relations. -/
def Term.sameBy (rs : List Relation) (s t : Term) : Bool :=
  match s.poly, t.poly with
  | some p, some q => decide (reducePoly rs p = reducePoly rs q)
  | _, _ => false

theorem equal_by (ys zs : List ℝ) (rs : List Relation) (hr : Relations rs ys) (s t : Term)
    (h : (decide (rs.length ≤ ys.length) && s.sameBy rs t) = true) : s.denote (ys ++ zs) = t.denote (ys ++ zs) := by
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨size, h⟩ := h
  have hr := relation_holds rs ys zs hr size
  unfold Term.sameBy at h
  cases hs : s.poly with
  | none => simp [hs] at h
  | some p =>
    cases ht : t.poly with
    | none => simp [hs, ht] at h
    | some q =>
      simp only [hs, ht, decide_eq_true_eq] at h
      rw [poly_value _ s hs, poly_value _ t ht, ← reducePoly_value rs _ hr p, ← reducePoly_value rs _ hr q, h]

/-! Atoms written with others. -/

private theorem term_value (ys zs : List ℝ) : ∀ (ts : List Term) (i : ℕ), i < ts.length →
    ts.all (fun t => t.within ys.length) = true →
    (termAt ts i).denote (ys ++ zs) = atomAt (ts.map (Term.denote ys)) i
  | [], _, h, _ => by simp at h
  | t :: ts, 0, _, hw => by
    rw [List.all_cons, Bool.and_eq_true] at hw
    exact Distribution.FiniteLaw.denote_append ys zs t hw.1
  | _ :: ts, i+1, h, hw => by
    rw [List.all_cons, Bool.and_eq_true] at hw
    exact term_value ys zs ts i (by simpa using h) hw.2

private theorem atomAt_behind (xs zs : List ℝ) (i : ℕ) : ¬i < xs.length → atomAt (xs ++ zs) i = atomAt zs (i - xs.length) := by
  induction xs generalizing i with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro h
    cases i with
    | zero => simp at h
    | succ i => simpa [atomAt] using ih i (by simpa using h)

private theorem atomAt_front (xs zs : List ℝ) (i : ℕ) : i < xs.length → atomAt (xs ++ zs) i = atomAt xs i := by
  induction xs generalizing i with
  | nil => intro h; simp at h
  | cons x xs ih =>
    intro h
    cases i with
    | zero => rfl
    | succ i => simpa [atomAt] using ih i (by simpa using h)

theorem write_value (xs ys zs : List ℝ) (ts : List Term) (hw : xs = ts.map (Term.denote ys))
    (inside : ts.all (fun t => t.within ys.length) = true) (t : Term) :
    t.denote (xs ++ zs) = (t.write ts ys.length).denote (ys ++ zs) := by
  have size : xs.length = ts.length := by rw [hw, List.length_map]
  induction t with
  | atom i =>
    simp only [Term.write]
    split_ifs with h
    · rw [term_value ys zs ts i h inside, ← hw]
      exact atomAt_front xs zs i (size ▸ h)
    · show atomAt _ i = atomAt _ _
      rw [atomAt_behind xs zs i (size ▸ h), atomAt_behind ys zs _ (by omega), size, Nat.add_sub_cancel]
  | neg a ih => exact congrArg Neg.neg ih
  | inv a ih => exact congrArg Inv.inv ih
  | add a b iha ihb => exact congrArg₂ (· + ·) iha ihb
  | sub a b iha ihb => exact congrArg₂ (· - ·) iha ihb
  | mul a b iha ihb => exact congrArg₂ (· * ·) iha ihb
  | div a b iha ihb => exact congrArg₂ (· / ·) iha ihb
  | pow a n ih => exact congrArg (· ^ n) ih
  | _ => rfl

/-- Expressions over atoms `xs`, which are written with `ys`, and over others
without relations. -/
def Term.sameWritten (ts : List Term) (rs : List Relation) (n : ℕ) (s t : Term) : Bool :=
  decide (rs.length ≤ n) && ts.all (fun t => t.within n) && (s.write ts n).sameBy rs (t.write ts n)

theorem equal_written (xs ys zs : List ℝ) (ts : List Term) (rs : List Relation) (hw : xs = ts.map (Term.denote ys))
    (hr : Relations rs ys) (s t : Term) (h : s.sameWritten ts rs ys.length t = true) :
    s.denote (xs ++ zs) = t.denote (xs ++ zs) := by
  simp only [Term.sameWritten, Bool.and_eq_true] at h
  rw [write_value xs ys zs ts hw h.1.2, write_value xs ys zs ts hw h.1.2]
  exact equal_by ys zs rs hr _ _ (by rw [Bool.and_eq_true]; exact ⟨h.1.1, h.2⟩)

/-- For expressions without other atoms. -/
theorem equal_radical (xs ys : List ℝ) (ts : List Term) (rs : List Relation) (hw : xs = ts.map (Term.denote ys))
    (hr : Relations rs ys) (s t : Term) (h : s.sameWritten ts rs ys.length t = true) : s.denote xs = t.denote xs := by
  have e := equal_written xs ys [] ts rs hw hr s t h
  rwa [List.append_nil] at e

/-! The equations of the atoms. -/

theorem exp_up (t u : Term) (n : ℕ) (h : t.same (.mul (.nat n) u) = true) : Real.exp (t.denote []) = Real.exp (u.denote []) ^ n := by
  rw [equal [] _ _ h]; exact Real.exp_nat_mul _ _
theorem exp_down (t u : Term) (n : ℕ) (h : t.same (.neg (.mul (.nat n) u)) = true) :
    Real.exp (t.denote []) = (Real.exp (u.denote []) ^ n)⁻¹ := by
  rw [equal [] _ _ h, ← Real.exp_nat_mul]; exact Real.exp_neg _
theorem pi_square : Real.pi = Real.sqrt Real.pi * Real.sqrt Real.pi := (Real.mul_self_sqrt Real.pi_pos.le).symm

/-- A root of an expression over atoms `zs` that are written with `ys`. -/
theorem root_written (ys zs : List ℝ) (us : List Term) (rs : List Relation) (hz : zs = us.map (Term.denote ys))
    (hr : Relations rs ys) (r s : Term) (nonnegative : 0 ≤ s.denote ys)
    (h : (decide (rs.length ≤ ys.length) && us.all (fun t => t.within ys.length) &&
      (Term.mul s s).sameBy rs (r.write us ys.length)) = true) : Real.sqrt (r.denote zs) = s.denote ys := by
  simp only [Bool.and_eq_true] at h
  have e := equal_by ys [] rs hr (.mul s s) (r.write us ys.length) (by rw [Bool.and_eq_true]; exact ⟨h.1.1, h.2⟩)
  have w := write_value zs ys [] us hz h.1.2 r
  rw [← w, List.append_nil, List.append_nil] at e
  rw [← e]; exact Real.sqrt_mul_self nonnegative

theorem square_root (n : ℕ) (h : (0 : ℚ) < n) : (Relation.square n).holds (Real.sqrt (n : ℝ)) := by
  have p : (0 : ℝ) < n := by exact_mod_cast h
  exact ⟨by rw [Real.mul_self_sqrt p.le]; norm_cast, (Real.sqrt_pos.2 p).ne'⟩
theorem unit_of_pos {y : ℝ} (h : 0 < y) : Relation.unit.holds y := h.ne'

#qsym_check_axioms equal_by
#qsym_check_axioms equal_written
#qsym_check_axioms root_written
end QSym.RealTerm

/-! Laws whose weights are such products, normalized by their sum. -/
namespace QSym.Distribution.FiniteLaw
open RealTerm (Term Relation Relations)
variable {α : Type}

deriving instance DecidableEq for RealTerm.Term

/-- The weights without the common factor `z⁻¹`. -/
def numerators (z : Term) : FiniteLaw → Option FiniteLaw
  | scale (.mul (.inv y) w) d => if y = z then some (.scale w d) else none
  | scale .zero d => some (.scale .zero d)
  | add d e => (d.numerators z).bind fun a => (e.numerators z).map (FiniteLaw.add a)
  | _ => none

private theorem numerators_value (z : Term) (v : ℕ → Term) (xs : List ℝ) : ∀ {e a : FiniteLaw}, e.numerators z = some a →
    (e.integral v).denote xs = (z.denote xs)⁻¹ * (a.integral v).denote xs := by
  intro e
  induction e with
  | zero => intro a h; simp [numerators] at h
  | point i => intro a h; simp [numerators] at h
  | add d e ihd ihe =>
    intro a h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
    simp only [integral, RealTerm.Term.denote, ihd hp, ihe hq]; ring
  | scale w d _ =>
    intro a h
    unfold numerators at h
    split at h
    · rename_i heq
      injection heq with h1 h2
      split_ifs at h with hy
      subst hy h1 h2
      cases h
      simp only [integral, RealTerm.Term.denote]; ring
    · rename_i heq
      injection heq with h1 h2
      subst h1 h2
      cases h
      simp only [integral, RealTerm.Term.denote]; ring
    · simp_all
    · simp at h

section
variable (xs ys : List ℝ) (ts : List Term) (rs : List Relation) (hw : xs = ts.map (Term.denote ys)) (hr : Relations rs ys)
  (ps qs : List α) (points : ps = qs) (d e : FiniteLaw)
include hw hr points

/-- Equal integrals up to a factor, with the relations between the atoms. -/
theorem normalized_radical (z : Term) (positive : 0 < z.denote xs)
    (h : (z.within xs.length && d.within xs.length ps.length && e.within xs.length ps.length &&
      d.mass.sameWritten ts rs ys.length z &&
      (d.integral fun i => .atom (xs.length + i)).sameWritten ts rs ys.length
        (.mul z (e.integral fun i => .atom (xs.length + i)))) = true) :
    Normalized (some (d.denote xs ps)) (some (e.denote xs qs)) := by
  subst points
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hz, hd⟩, he⟩, hm⟩, ht⟩ := h
  refine ⟨z.denote xs, positive, ?_, fun f => ?_⟩
  · rw [mass_denote xs ps d hd, RealTerm.equal_radical xs ys ts rs hw hr _ _ hm]
  · show Value.mul (some (z.denote xs)⁻¹) (integrate _ _) = integrate _ _
    rw [integrate_denote f xs ps d hd, integrate_denote f xs ps e he]
    refine congrArg some ?_
    have hs := RealTerm.equal_written xs ys (ps.map f) ts rs hw hr _ _ ht
    simp only [RealTerm.Term.denote] at hs
    rw [hs, denote_append xs _ z hz, inv_mul_cancel_left₀ positive.ne']

/-- The shown weights are quotients by the sum `z` of their numerators, and
those of the law the same numerators times `c`. -/
theorem normalized_ratio (c z : Term) (hc : 0 < c.denote xs) (hz : 0 < z.denote xs)
    (h : (match e.numerators z with
      | some a => z.within xs.length && d.within xs.length ps.length && e.within xs.length ps.length &&
          d.mass.sameWritten ts rs ys.length (.mul c z) &&
          (d.integral fun i => .atom (xs.length + i)).sameWritten ts rs ys.length
            (.mul c (a.integral fun i => .atom (xs.length + i))) && c.within xs.length
      | none => false) = true) :
    Normalized (some (d.denote xs ps)) (some (e.denote xs qs)) := by
  subst points
  cases hn : e.numerators z with
  | none => simp [hn] at h
  | some a =>
    simp only [hn, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨hzw, hd⟩, he⟩, hm⟩, ht⟩, hcw⟩ := h
    have positive : 0 < c.denote xs * z.denote xs := mul_pos hc hz
    refine ⟨_, positive, ?_, fun f => ?_⟩
    · rw [mass_denote xs ps d hd, RealTerm.equal_radical xs ys ts rs hw hr _ _ hm]; rfl
    · show Value.mul (some (c.denote xs * z.denote xs)⁻¹) (integrate _ _) = integrate _ _
      rw [integrate_denote f xs ps d hd, integrate_denote f xs ps e he]
      refine congrArg some ?_
      have hs := RealTerm.equal_written xs ys (ps.map f) ts rs hw hr _ _ ht
      simp only [RealTerm.Term.denote] at hs
      rw [hs, numerators_value z _ _ hn, denote_append xs _ z hzw, denote_append xs _ c hcw,
        mul_inv, mul_comm (c.denote xs)⁻¹, mul_assoc, inv_mul_cancel_left₀ hc.ne']

end

section
variable (xs ys : List ℝ) (ts : List Term) (rs : List Relation) (hw : xs = ts.map (Term.denote ys)) (hr : Relations rs ys)
  (qs : List α) (score : α → ℝ) (vs : List Term) (values : qs.map score = vs.map (Term.denote xs)) (d : FiniteLaw)
include hw hr values

/-- The mean, where the mass is `z` by these relations. -/
theorem conditionalMean_radical (z m : Term) (positive : 0 < z.denote xs)
    (h : (d.within xs.length qs.length && d.mass.sameWritten ts rs ys.length z &&
      (d.integral (valueAt vs)).sameWritten ts rs ys.length (.mul z m)) = true) :
    ConditionalMean (some (d.denote xs qs)) score (m.denote xs) := by
  simp only [Bool.and_eq_true] at h
  refine ⟨z.denote xs, positive, ?_, ?_⟩
  · rw [mass_denote xs qs d h.1.1, RealTerm.equal_radical xs ys ts rs hw hr _ _ h.1.2]
  · show integrate _ _ = _
    rw [integrate_known score xs qs _ (score_at score xs qs vs values) d h.1.1, RealTerm.equal_radical xs ys ts rs hw hr _ _ h.2]
    rfl

/-- The mean as a quotient by the sum `z`, where the mass is `c * z`. -/
theorem conditionalMean_ratio (c z m : Term) (hc : 0 < c.denote xs) (hz : 0 < z.denote xs)
    (h : (d.within xs.length qs.length && d.mass.sameWritten ts rs ys.length (.mul c z) &&
      (d.integral (valueAt vs)).sameWritten ts rs ys.length (.mul c m)) = true) :
    ConditionalMean (some (d.denote xs qs)) score ((Term.mul (.inv z) m).denote xs) := by
  simp only [Bool.and_eq_true] at h
  refine ⟨c.denote xs * z.denote xs, mul_pos hc hz, ?_, ?_⟩
  · rw [mass_denote xs qs d h.1.1, RealTerm.equal_radical xs ys ts rs hw hr _ _ h.1.2]; rfl
  · show integrate _ _ = _
    rw [integrate_known score xs qs _ (score_at score xs qs vs values) d h.1.1, RealTerm.equal_radical xs ys ts rs hw hr _ _ h.2]
    refine congrArg some ?_
    show c.denote xs * m.denote xs = c.denote xs * z.denote xs * ((z.denote xs)⁻¹ * m.denote xs)
    rw [mul_assoc, mul_inv_cancel_left₀ hz.ne']

theorem conditionalMean_radical_live (z m : Term) (positive : 0 < z.denote xs)
    (h : (d.within xs.length (qs.length + 1) && ((d.live qs.length).within xs.length qs.length &&
      (d.live qs.length).mass.sameWritten ts rs ys.length z &&
      ((d.live qs.length).integral (valueAt vs)).sameWritten ts rs ys.length (.mul z m))) = true) :
    ConditionalMean (bindValue (some (d.denote xs (markers qs))) (some some)) score (m.denote xs) := by
  rw [Bool.and_eq_true] at h
  rw [markers, live_denote xs qs _ d h.1]
  exact conditionalMean_radical xs ys ts rs hw hr qs score vs values _ z m positive h.2

theorem conditionalMean_ratio_live (c z m : Term) (hc : 0 < c.denote xs) (hz : 0 < z.denote xs)
    (h : (d.within xs.length (qs.length + 1) && ((d.live qs.length).within xs.length qs.length &&
      (d.live qs.length).mass.sameWritten ts rs ys.length (.mul c z) &&
      ((d.live qs.length).integral (valueAt vs)).sameWritten ts rs ys.length (.mul c m))) = true) :
    ConditionalMean (bindValue (some (d.denote xs (markers qs))) (some some)) score ((Term.mul (.inv z) m).denote xs) := by
  rw [Bool.and_eq_true] at h
  rw [markers, live_denote xs qs _ d h.1]
  exact conditionalMean_ratio xs ys ts rs hw hr qs score vs values _ c z m hc hz h.2
end

#qsym_check_axioms conditionalMean_radical_live
#qsym_check_axioms conditionalMean_ratio_live
#qsym_check_axioms normalized_radical
#qsym_check_axioms normalized_ratio
end QSym.Distribution.FiniteLaw
