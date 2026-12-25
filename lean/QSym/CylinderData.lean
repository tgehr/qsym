import QSym.Convolution
import QSym.DistributionSequentialModel
import QSym.PolyVariables

/-! Programs that draw real numbers with piecewise polynomial weights, as
data. Such a program tests its draws, multiplies by weights, fails or returns
a result with numbers that are affine in the draws. Its law is a sum over the
results, of integrals over the draws. They are computed on cylinders, where
every draw is between two affine expressions in the draws before it, and all
tests are decided. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace QSym.Distribution.Cylinder
open MeasureTheory Set
open AlgebraCertificate (Monomial)
open RealTerm
variable [Values]

/-! Integrals over the first variables of an environment. -/

/-- The integral over the first `k` variables, which stand in front of `xs`. -/
def over (k : ℕ) (h : List ℝ → ℝ) (xs : List ℝ) : ℝ := ∫ v : Fin k → ℝ, h (List.ofFn v ++ xs)
def Good (k : ℕ) (h : List ℝ → ℝ) (xs : List ℝ) : Prop := Integrable fun v : Fin k → ℝ => h (List.ofFn v ++ xs)

theorem over_zero (h : List ℝ → ℝ) (xs : List ℝ) : over 0 h xs = h xs := by
  unfold over
  rw [integral_unique, List.ofFn_zero, List.nil_append]
  simp [volume_pi, Measure.real]

/-- The last of these variables is the first one to be integrated. -/
theorem peel {k : ℕ} {h : List ℝ → ℝ} {xs : List ℝ} (hi : Good (k + 1) h xs) :
    (∀ᵐ y, Good k h (y :: xs)) ∧ Integrable (fun y => over k h (y :: xs)) ∧ over (k + 1) h xs = ∫ y, over k h (y :: xs) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) (Fin.last k)
  let g : ℝ × (Fin k → ℝ) → ℝ := fun p => h (List.ofFn p.2 ++ p.1 :: xs)
  have mp : MeasurePreserving e := volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) (Fin.last k)
  have same : (fun v : Fin (k + 1) → ℝ => h (List.ofFn v ++ xs)) = g ∘ e := by
    funext v
    show h _ = h (List.ofFn (fun j => v ((Fin.last k).succAbove j)) ++ v (Fin.last k) :: xs)
    rw [List.ofFn_succ', List.concat_eq_append, List.append_assoc]
    simp [Fin.succAbove_last]
  have hg : Integrable g (volume.prod volume) := by
    have := hi
    unfold Good at this
    rw [same] at this
    exact (mp.integrable_comp_emb e.measurableEmbedding).1 this
  refine ⟨hg.prod_right_ae, hg.integral_prod_left, ?_⟩
  unfold over
  rw [same]
  exact (mp.integral_comp' (f := e) g).trans (integral_prod g hg)

/-! Programs. -/

/-- The part of a result that is not a real number: truth values and integers. -/
abbrev Label := List (Bool × ℤ)

/-- A program over real variables, the innermost first, with constants behind
them. A result has a label and real numbers. -/
inductive Program where
  | point (v : Label) (rs : List Term)
  | void
  | scale (w : Piece) (e : Program)
  | choose (c : Cond) (a b : Program)
  | add (a b : Program)
  | draw (w : Piece) (e : Program)
  /-- An operation has no value here. -/
  | undefined

/-- The real numbers of a result, by their places. -/
def numbers (rs : List Term) (xs : List ℝ) : ℕ → ℝ := fun i => (rs.getD i .zero).denote xs

namespace Program

/-- The integral of a test of the results. -/
def test (f : Label → (ℕ → ℝ) → ℝ) : Program → List ℝ → Option ℝ
  | point v rs, xs => some (f v (numbers rs xs))
  | void, _ => some 0
  | scale w e, xs => Value.mul (some (w.denote xs)) (e.test f xs)
  | choose c a b, xs => if c.holds xs = true then a.test f xs else b.test f xs
  | add a b, xs => Value.add (a.test f xs) (b.test f xs)
  | draw w e, xs => partialIntegral volume fun x => Value.mul (some (w.denote (x :: xs))) (e.test f (x :: xs))
  | undefined, _ => none

end Program

/-- One of the results of a program behind `k` draws, with factors that read
the variables behind the first ones. -/
structure Leaf where
  k : ℕ
  ws : List (ℕ × Piece)
  v : Label
  rs : List Term

def weigh : List (ℕ × Piece) → List ℝ → ℝ
  | [], _ => 1
  | (j, w) :: ws, vs => w.denote (vs.drop j) * weigh ws vs

namespace Leaf
def times (w : Piece) (l : Leaf) : Leaf := ⟨l.k, (l.k, w) :: l.ws, l.v, l.rs⟩
def drawn (w : Piece) (l : Leaf) : Leaf := ⟨l.k + 1, (l.k, w) :: l.ws, l.v, l.rs⟩
def value (f : Label → (ℕ → ℝ) → ℝ) (l : Leaf) (vs : List ℝ) : ℝ := weigh l.ws vs * f l.v (numbers l.rs vs)
end Leaf

def when (c : Cond) : Piece := .mask c (.term .one)

def Program.leaves : Program → List Leaf
  | .point v rs => [⟨0, [], v, rs⟩]
  | .void => []
  | .scale w e => e.leaves.map (.times w)
  | .choose c a b => a.leaves.map (.times (when c)) ++ b.leaves.map (.times (when (.not c)))
  | .add a b => a.leaves ++ b.leaves
  | .draw w e => e.leaves.map (.drawn w)
  | .undefined => []

/-- What a test adds up to on the leaves. -/
def total (f : Label → (ℕ → ℝ) → ℝ) (ls : List Leaf) (xs : List ℝ) : ℝ := (ls.map fun l => over l.k (l.value f) xs).sum

variable {f : Label → (ℕ → ℝ) → ℝ}

theorem drop_behind {k : ℕ} (v : Fin k → ℝ) (xs : List ℝ) : (List.ofFn v ++ xs).drop k = xs := by
  rw [List.drop_append_of_le_length (by simp), List.drop_of_length_le (by simp), List.nil_append]

theorem times_value (w : Piece) (l : Leaf) (v : Fin l.k → ℝ) (xs : List ℝ) :
    (l.times w).value f (List.ofFn v ++ xs) = w.denote xs * l.value f (List.ofFn v ++ xs) := by
  show w.denote ((List.ofFn v ++ xs).drop l.k) * weigh l.ws _ * _ = _
  rw [drop_behind, mul_assoc]; rfl

theorem over_times (w : Piece) (l : Leaf) (xs : List ℝ) : over l.k ((l.times w).value f) xs = w.denote xs * over l.k (l.value f) xs := by
  unfold over
  simp_rw [times_value]
  exact integral_const_mul _ _

theorem total_times (w : Piece) (xs : List ℝ) : ∀ ls : List Leaf, total f (ls.map (.times w)) xs = w.denote xs * total f ls xs
  | [] => (mul_zero _).symm
  | l :: ls => by
    show over l.k ((l.times w).value f) xs + total f (ls.map (.times w)) xs = w.denote xs * (over l.k (l.value f) xs + total f ls xs)
    rw [total_times w xs ls, over_times]; ring

theorem total_append (ls ms : List Leaf) (xs : List ℝ) : total f (ls ++ ms) xs = total f ls xs + total f ms xs := by
  simp [total]

/-- The leaves of every draw can be integrated. -/
def Program.Fine (f : Label → (ℕ → ℝ) → ℝ) : Program → Prop
  | .point _ _ | .void => True
  | .scale _ e => e.Fine f
  | .choose _ a b | .add a b => a.Fine f ∧ b.Fine f
  | .draw w e => e.Fine f ∧ ∀ xs, ∀ l ∈ e.leaves, Good (l.k + 1) ((l.times w).value f) xs
  | .undefined => False

theorem drawn_total (w : Piece) (xs : List ℝ) : ∀ {ls : List Leaf}, (∀ l ∈ ls, Good (l.k + 1) ((l.times w).value f) xs) →
    Integrable (fun y => w.denote (y :: xs) * total f ls (y :: xs)) ∧
      ∫ y, w.denote (y :: xs) * total f ls (y :: xs) = total f (ls.map (.drawn w)) xs
  | [], _ => by simp [total]
  | l :: ls, h => by
    obtain ⟨-, i, e⟩ := peel (h l List.mem_cons_self)
    obtain ⟨j, e'⟩ := drawn_total w xs fun m hm => h m (List.mem_cons_of_mem _ hm)
    simp_rw [over_times] at i e
    have s : (fun y => w.denote (y :: xs) * total f (l :: ls) (y :: xs)) =
        fun y => w.denote (y :: xs) * over l.k (l.value f) (y :: xs) + w.denote (y :: xs) * total f ls (y :: xs) := by
      funext y; exact mul_add _ _ _
    rw [s]
    exact ⟨i.add j, (integral_add i j).trans (congrArg₂ (· + ·) e.symm e')⟩

theorem Program.test_total : ∀ (e : Program) (xs : List ℝ), e.Fine f → e.test f xs = some (total f e.leaves xs)
  | .point v rs, xs, _ => by
    show some _ = some (over 0 _ xs + 0)
    rw [over_zero, add_zero]; simp [Leaf.value, weigh]
  | .void, _, _ => rfl
  | .scale w e, xs, h => by
    show Value.mul _ (e.test f xs) = some (total f (e.leaves.map (.times w)) xs)
    rw [test_total e xs h, total_times]; rfl
  | .choose c a b, xs, h => by
    show (if c.holds xs = true then a.test f xs else b.test f xs) = some (total f (a.leaves.map (.times (when c)) ++ b.leaves.map (.times (when (.not c)))) xs)
    rw [total_append, total_times, total_times, test_total a xs h.1, test_total b xs h.2]
    cases hc : c.holds xs <;> simp [when, Piece.denote, Cond.holds, hc, Term.denote]
  | .add a b, xs, h => by
    show Value.add (a.test f xs) (b.test f xs) = some (total f (a.leaves ++ b.leaves) xs)
    rw [total_append, test_total a xs h.1, test_total b xs h.2]; rfl
  | .draw w e, xs, h => by
    obtain ⟨i, v⟩ := drawn_total w xs (h.2 xs)
    show partialIntegral volume (fun x => Value.mul (some (w.denote (x :: xs))) (e.test f (x :: xs))) = some (total f (e.leaves.map (.drawn w)) xs)
    simp_rw [fun x => test_total e (x :: xs) h.1]
    exact (Convolution.partial_of_integrable i).trans (congrArg some v)
  | .undefined, _, h => h.elim
#qsym_check_axioms Program.test_total

/-- It has no value, whatever the numbers outside are. -/
def Program.fails : Program → Bool
  | .undefined => true
  | .scale _ e | .draw _ e => e.fails
  | .choose _ a b => a.fails && b.fails
  | .add a b => a.fails || b.fails
  | .point _ _ | .void => false

theorem Program.missing : ∀ {e : Program}, e.fails = true → ∀ xs, e.test f xs = none
  | .undefined, _, _ => rfl
  | .scale w e, h, xs => congrArg (Value.mul _) (missing (e := e) h xs)
  | .draw w e, h, xs => if_neg fun d => by
    obtain ⟨v, hv⟩ := d.1 0
    have hv : Value.mul _ (e.test f (0 :: xs)) = some v := hv
    rw [missing (e := e) h (0 :: xs)] at hv; cases hv
  | .choose c a b, h, xs => by
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 h
    show (if c.holds xs = true then a.test f xs else b.test f xs) = none
    rw [missing ha xs, missing hb xs, ite_self]
  | .add a b, h, xs => by
    show Value.add (a.test f xs) (b.test f xs) = none
    rcases Bool.or_eq_true_iff.1 h with h | h
    · rw [missing h xs]; rfl
    · rw [missing h xs]; cases a.test f xs <;> rfl
#qsym_check_axioms Program.missing

/-! Programs whose draws are bounded. -/

theorem atom_drop : ∀ (j : ℕ) (vs : List ℝ) (i : ℕ), atomAt (vs.drop j) i = atomAt vs (i + j)
  | 0, _, _ => rfl
  | _ + 1, [], i => by simp [atomAt]
  | j + 1, _ :: vs, i => (atom_drop j vs i).trans (by rw [← Nat.add_assoc]; rfl)

/-- Bounded where the variables are. -/
def Local (h : List ℝ → ℝ) : Prop := ∀ R : ℝ, ∃ C, ∀ xs, (∀ i, |atomAt xs i| ≤ R) → |h xs| ≤ C

namespace Local
variable {g h : List ℝ → ℝ}

theorem const (c : ℝ) : Local fun _ => c := fun _ => ⟨|c|, fun _ _ => le_rfl⟩
theorem atom (i : ℕ) : Local fun xs => atomAt xs i := fun R => ⟨R, fun _ h => h i⟩
theorem neg (hg : Local g) : Local fun xs => -g xs := fun R => by
  obtain ⟨C, hC⟩ := hg R; exact ⟨C, fun xs hx => by rw [abs_neg]; exact hC xs hx⟩
theorem add (hg : Local g) (hh : Local h) : Local fun xs => g xs + h xs := fun R => by
  obtain ⟨C, hC⟩ := hg R; obtain ⟨D, hD⟩ := hh R
  exact ⟨C + D, fun xs hx => (abs_add _ _).trans (add_le_add (hC xs hx) (hD xs hx))⟩
theorem mul (hg : Local g) (hh : Local h) : Local fun xs => g xs * h xs := fun R => by
  obtain ⟨C, hC⟩ := hg R; obtain ⟨D, hD⟩ := hh R
  exact ⟨C * D, fun xs hx => by rw [abs_mul]; exact mul_le_mul (hC xs hx) (hD xs hx) (abs_nonneg _) ((abs_nonneg _).trans (hC xs hx))⟩
theorem pow (hg : Local g) : ∀ n : ℕ, Local fun xs => g xs ^ n
  | 0 => by simpa only [pow_zero] using const 1
  | n + 1 => by simpa only [pow_succ] using (hg.pow n).mul hg
theorem guarded (p : List ℝ → Prop) [∀ xs, Decidable (p xs)] (hg : Local g) : Local fun xs => if p xs then g xs else 0 := fun R => by
  obtain ⟨C, hC⟩ := hg R
  refine ⟨max C 0, fun xs hx => ?_⟩
  dsimp only
  split_ifs
  · exact (hC xs hx).trans (le_max_left _ _)
  · rw [abs_zero]; exact le_max_right _ _
end Local

/-- Functions that are bounded on bounded sets. -/
def _root_.QSym.RealTerm.Fun.steady : Fun → Bool
  | .log | .power _ | .expint | .bessel _ => false
  | _ => true

private theorem primitive_continuous {g : ℝ → ℝ} (hg : Continuous g) (c : ℝ) : Continuous fun x => c * ∫ t in (0 : ℝ)..x, g t :=
  continuous_const.mul (intervalIntegral.continuous_primitive (fun a b => hg.intervalIntegrable a b) 0)

theorem Local.fn {g : List ℝ → ℝ} (hg : Local g) {f : Fun} (h : f.steady = true) : Local fun xs => f.at (g xs) := fun R => by
  have c : Continuous f.at := by
    cases f with
    | exp => exact Real.continuous_exp
    | log => cases h
    | sqrt => exact Real.continuous_sqrt
    | sin => exact Real.continuous_sin
    | cos => exact Real.continuous_cos
    | sinh => exact Real.continuous_sinh
    | cosh => exact Real.continuous_cosh
    | tanh =>
      have e : Fun.tanh.at = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
      rw [e]; exact Real.continuous_sinh.div Real.continuous_cosh fun x => (Real.cosh_pos x).ne'
    | atan => exact Real.continuous_arctan
    | erf => exact primitive_continuous (by fun_prop) _
    | erfc => exact continuous_const.sub (primitive_continuous (by fun_prop) _)
    | erfi => exact primitive_continuous (by fun_prop) _
    | abs => exact continuous_abs
    | pi | par => exact continuous_const
    | power | expint | bessel => cases h
  obtain ⟨C, hC⟩ := hg R
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := -C) (b := C)).exists_bound_of_continuousOn c.continuousOn
  exact ⟨D, fun xs hx => hD _ (abs_le.1 (hC xs hx))⟩

/-- An expression with the same value whatever the variables are. -/
def fixed (t : Term) : Bool := t.number.isSome || t.reads fun _ => false

theorem fixed_value {t : Term} (h : fixed t = true) : ∃ r : ℝ, ∀ xs, t.denote xs = r := by
  rcases Bool.or_eq_true_iff.1 h with h | h
  · obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 h
    exact ⟨q, fun xs => RealTerm.number_eq xs hq⟩
  · exact ⟨t.denote [], fun xs => Term.reads_value (fun _ h => absurd h Bool.false_ne_true) t h⟩

/-- An expression that is bounded where the variables are, by its form. A quotient is one by a number. -/
def wholeTerm : Term → Bool
  | .inv a => fixed a
  | .neg a | .pow a _ => wholeTerm a
  | .add a b | .sub a b | .mul a b => wholeTerm a && wholeTerm b
  | .div a b => wholeTerm a && fixed b
  | .fn f a => f.steady && wholeTerm a
  | _ => true

theorem wholeTerm_local : ∀ t : Term, wholeTerm t = true → Local t.denote
  | .zero, _ => .const 0
  | .one, _ => .const 1
  | .nat n, _ => .const (n : ℝ)
  | .int z, _ => .const (z : ℝ)
  | .rat q, _ => .const (q : ℝ)
  | .atom i, _ => .atom i
  | .neg a, h => (wholeTerm_local a h).neg
  | .inv a, h => by
    obtain ⟨r, hr⟩ := fixed_value h
    have e : (Term.inv a).denote = fun _ => r⁻¹ := funext fun xs => congrArg (·⁻¹) (hr xs)
    rw [e]; exact .const _
  | .add a b, h => (wholeTerm_local a (Bool.and_eq_true_iff.1 h).1).add (wholeTerm_local b (Bool.and_eq_true_iff.1 h).2)
  | .sub a b, h => by
    simpa only [← sub_eq_add_neg] using (wholeTerm_local a (Bool.and_eq_true_iff.1 h).1).add (wholeTerm_local b (Bool.and_eq_true_iff.1 h).2).neg
  | .mul a b, h => (wholeTerm_local a (Bool.and_eq_true_iff.1 h).1).mul (wholeTerm_local b (Bool.and_eq_true_iff.1 h).2)
  | .div a b, h => by
    obtain ⟨r, hr⟩ := fixed_value (Bool.and_eq_true_iff.1 h).2
    have e : (Term.div a b).denote = fun xs => a.denote xs * r⁻¹ := funext fun xs => by
      show a.denote xs / b.denote xs = _
      rw [hr xs, div_eq_mul_inv]
    rw [e]; exact (wholeTerm_local a (Bool.and_eq_true_iff.1 h).1).mul (.const _)
  | .pow a n, h => (wholeTerm_local a h).pow n
  | .fn _ a, h => (wholeTerm_local a (Bool.and_eq_true_iff.1 h).2).fn (Bool.and_eq_true_iff.1 h).1

def wholePiece : Piece → Bool
  | .term t => wholeTerm t
  | .mask _ f => wholePiece f
  | .add f g | .mul f g => wholePiece f && wholePiece g

theorem wholePiece_local : ∀ w : Piece, wholePiece w = true → Local w.denote
  | .term t, h => wholeTerm_local t h
  | .mask p f, h => (wholePiece_local f h).guarded fun xs => p.holds xs = true
  | .add f g, h => (wholePiece_local f (Bool.and_eq_true_iff.1 h).1).add (wholePiece_local g (Bool.and_eq_true_iff.1 h).2)
  | .mul f g, h => (wholePiece_local f (Bool.and_eq_true_iff.1 h).1).mul (wholePiece_local g (Bool.and_eq_true_iff.1 h).2)

/-- A polynomial without inverses of the variables. -/
def wholePoly (p : Poly) : Bool := p.all fun t => t.1.all fun x => decide (x.1 % 2 = 0)

theorem wholePoly_local : ∀ p : Poly, wholePoly p = true → Local fun xs => eval xs p
  | [], _ => .const 0
  | (m, c) :: p, h => by
    unfold wholePoly at h
    rw [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨hm, hp⟩ := h
    refine ((Local.const c).mul ?_).add (wholePoly_local p hp)
    clear hp
    induction m with
    | nil => exact .const 1
    | cons x m ih =>
      dsimp only at hm
      rw [List.all_cons, Bool.and_eq_true] at hm
      obtain ⟨hx, hm⟩ := hm
      refine Local.mul ?_ (ih hm)
      have e : ∀ xs, variableAt xs x.1 = atomAt xs (x.1 / 2) := fun xs => if_pos (of_decide_eq_true hx)
      simpa only [e] using (Local.atom (x.1 / 2)).pow x.2

/-- Where `s ≤ t`, the innermost variable is not above this (`up`), or not
below it. -/
def linearEnds (up : Bool) (s t : Term) : List Poly := match (Term.sub t s).poly.bind split with
  | some (a, b) => match RealTerm.number a with
    | some a => if (if up then a < 0 else 0 < a) then [scaled [] (-a⁻¹) b] else []
    | none => []
  | none => []

/-- Polynomials that the innermost variable is not above (`up`), or not below,
where the condition holds: one of them bounds it. -/
def condEnds (up : Bool) : Cond → List Poly
  | .le s t | .lt s t => linearEnds up s t
  | .not (.le s t) | .not (.lt s t) => linearEnds up t s
  | .and p q => match condEnds up p with
    | [] => condEnds up q
    | bs => bs
  | _ => []

def pieceEnds (up : Bool) : Piece → List Poly
  | .term _ => []
  | .mask p f => match condEnds up p with
    | [] => pieceEnds up f
    | bs => bs
  | .mul f g => match pieceEnds up f with
    | [] => pieceEnds up g
    | bs => bs
  | .add f g => match pieceEnds up f, pieceEnds up g with
    | [], _ => []
    | _, [] => []
    | bs, cs => bs ++ cs

/-- The number is not on the wrong side of all of these. -/
def Ended (up : Bool) (y : ℝ) (xs : List ℝ) (bs : List Poly) : Prop := ∃ b ∈ bs, if up then y ≤ eval xs b else eval xs b ≤ y

private theorem ends_linear {up : Bool} {s t : Term} {y : ℝ} {xs : List ℝ} (h : 0 ≤ t.denote (y :: xs) - s.denote (y :: xs)) (ne : linearEnds up s t ≠ []) :
    Ended up y xs (linearEnds up s t) := by
  unfold linearEnds at ne ⊢
  split at ne
  · rename_i a b hp
    split at ne
    · rename_i a' ha
      by_cases hc : (if up then a' < 0 else 0 < a')
      swap
      · rw [if_neg hc] at ne; exact absurd rfl ne
      rw [if_pos hc]
      refine ⟨_, List.mem_singleton_self _, ?_⟩
      obtain ⟨p, hp', hs⟩ := Option.bind_eq_some_iff.1 hp
      have v : t.denote (y :: xs) - s.denote (y :: xs) = a' * y + eval xs b := by
        have := RealTerm.poly_value (y :: xs) _ hp'
        rw [show t.denote (y :: xs) - s.denote (y :: xs) = (Term.sub t s).denote (y :: xs) from rfl, this]
        have := split_value y xs hs
        rw [show value (variableAt (y :: xs)) p = eval (y :: xs) p from rfl, this, show eval xs a = a' from RealTerm.number_value _ ha]
      have e : eval xs (scaled [] (-a'⁻¹) b) = -(a' : ℝ)⁻¹ * eval xs b := by
        show value _ (scaled _ _ _) = _
        rw [RealTerm.scaled_value]; simp [monomialValue]
      rw [v] at h
      cases up with
      | false =>
        have hc : (0 : ℝ) < a' := by exact_mod_cast (by simpa using hc : 0 < a')
        show eval xs _ ≤ y
        rw [e, neg_mul, neg_le, ← sub_nonneg]
        have : -y ≤ (a' : ℝ)⁻¹ * eval xs b := by rw [inv_mul_eq_div, le_div_iff₀ hc]; linarith
        linarith
      | true =>
        have hc : (a' : ℝ) < 0 := by exact_mod_cast (by simpa using hc : a' < 0)
        show y ≤ eval xs _
        rw [e]
        have : y ≤ eval xs b / -a' := by rw [le_div_iff₀ (neg_pos.2 hc)]; linarith
        rwa [div_neg, div_eq_mul_inv, mul_comm, ← neg_mul] at this
    · exact absurd rfl ne
  · exact absurd rfl ne

theorem condEnds_spec {up : Bool} {y : ℝ} {xs : List ℝ} : ∀ {p : Cond}, p.holds (y :: xs) = true → condEnds up p ≠ [] → Ended up y xs (condEnds up p)
  | .le s t, h, ne => ends_linear (sub_nonneg.2 (of_decide_eq_true h)) ne
  | .lt s t, h, ne => ends_linear (sub_nonneg.2 (of_decide_eq_true h).le) ne
  | .and p q, h, ne => by
    obtain ⟨hp, hq⟩ := Bool.and_eq_true_iff.1 h
    unfold condEnds at ne ⊢
    cases e : condEnds up p with
    | nil => simp only [e] at ne ⊢; exact condEnds_spec hq ne
    | cons b bs => simp only; rw [← e]; exact condEnds_spec hp (by rw [e]; exact List.cons_ne_nil _ _)
  | .not (.le s t), h, ne => ends_linear (sub_nonneg.2 (le_of_not_le (of_decide_eq_false (Bool.not_eq_true' _ ▸ h)))) ne
  | .not (.lt s t), h, ne => ends_linear (sub_nonneg.2 (not_lt.1 (of_decide_eq_false (Bool.not_eq_true' _ ▸ h)))) ne
  | .truth _, _, ne => absurd rfl ne
  | .not (.truth _), _, ne => absurd rfl ne
  | .not (.not _), _, ne => absurd rfl ne
  | .not (.and _ _), _, ne => absurd rfl ne
  | .not (.or _ _), _, ne => absurd rfl ne
  | .or _ _, _, ne => absurd rfl ne

theorem pieceEnds_spec {up : Bool} {y : ℝ} {xs : List ℝ} : ∀ {w : Piece}, w.denote (y :: xs) ≠ 0 → pieceEnds up w ≠ [] → Ended up y xs (pieceEnds up w)
  | .term _, _, ne => absurd rfl ne
  | .mask p f, h, ne => by
    have hp : p.holds (y :: xs) = true := by_contra fun hn => h (if_neg hn)
    have hf : f.denote (y :: xs) ≠ 0 := fun e => h ((if_pos hp).trans e)
    unfold pieceEnds at ne ⊢
    cases e : condEnds up p with
    | nil => simp only [e] at ne ⊢; exact pieceEnds_spec hf ne
    | cons b bs => simp only; rw [← e]; exact condEnds_spec hp (by rw [e]; exact List.cons_ne_nil _ _)
  | .mul f g, h, ne => by
    unfold pieceEnds at ne ⊢
    cases e : pieceEnds up f with
    | nil => simp only [e] at ne ⊢; exact pieceEnds_spec (right_ne_zero_of_mul h) ne
    | cons b bs => simp only; rw [← e]; exact pieceEnds_spec (left_ne_zero_of_mul h) (by rw [e]; exact List.cons_ne_nil _ _)
  | .add f g, h, ne => by
    unfold pieceEnds at ne ⊢
    cases e : pieceEnds up f with
    | nil => simp only [e] at ne; exact absurd rfl ne
    | cons b bs => cases e' : pieceEnds up g with
      | nil => simp only [e, e'] at ne; exact absurd rfl ne
      | cons c cs =>
        by_cases hf : f.denote (y :: xs) = 0
        · have hg : g.denote (y :: xs) ≠ 0 := fun hg => h (show _ + _ = _ by rw [hf, hg, add_zero])
          obtain ⟨d, hd, l⟩ := pieceEnds_spec (up := up) hg (by rw [e']; exact List.cons_ne_nil _ _)
          exact ⟨d, List.mem_append_right _ (e' ▸ hd), l⟩
        · obtain ⟨d, hd, l⟩ := pieceEnds_spec (up := up) hf (by rw [e]; exact List.cons_ne_nil _ _)
          exact ⟨d, List.mem_append_left _ (e ▸ hd), l⟩
#qsym_check_axioms pieceEnds_spec

/-! Tests of such programs exist. -/

/-- A test that is measurable, and bounded where the numbers are. -/
structure Tame (f : Label → (ℕ → ℝ) → ℝ) : Prop where
  measurable (v : Label) : Measurable (f v)
  bounded (v : Label) (R : ℝ) : ∃ C, ∀ x : ℕ → ℝ, (∀ i, |x i| ≤ R) → |f v x| ≤ C

private theorem integral_measurable {g : ℝ → ℝ} (hg : Continuous g) : Measurable fun x => ∫ t in (0 : ℝ)..x, g t :=
  (intervalIntegral.continuous_primitive (fun a b => hg.intervalIntegrable a b) 0).measurable

theorem fun_measurable : ∀ f : Fun, Measurable f.at
  | .exp => Real.measurable_exp
  | .log => Real.measurable_log
  | .sqrt => Real.continuous_sqrt.measurable
  | .sin => Real.measurable_sin
  | .cos => Real.measurable_cos
  | .sinh => Real.measurable_sinh
  | .cosh => Real.measurable_cosh
  | .tanh => by
    have e : Fun.tanh.at = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
    rw [e]; exact Real.measurable_sinh.div Real.measurable_cosh
  | .atan => Real.continuous_arctan.measurable
  | .erf => (integral_measurable (by fun_prop)).const_mul _
  | .erfc => measurable_const.sub ((integral_measurable (by fun_prop)).const_mul _)
  | .erfi => (integral_measurable (by fun_prop)).const_mul _
  | .abs => continuous_abs.measurable
  | .pi | .par _ => measurable_const
  | .power _ => measurable_id.pow_const _
  | .expint => Special.expint_measurable
  | .bessel n => Special.besselK_measurable n

section
variable {Ω : Type} [MeasurableSpace Ω] {ρ : Ω → List ℝ} (h : ∀ i, Measurable fun ω => atomAt (ρ ω) i)
include h

theorem term_measurable : ∀ t : Term, Measurable fun ω => t.denote (ρ ω)
  | .zero | .one | .nat _ | .int _ | .rat _ => measurable_const
  | .atom i => h i
  | .neg a => (term_measurable a).neg
  | .inv a => (term_measurable a).inv
  | .add a b => (term_measurable a).add (term_measurable b)
  | .sub a b => (term_measurable a).sub (term_measurable b)
  | .mul a b => (term_measurable a).mul (term_measurable b)
  | .div a b => (term_measurable a).div (term_measurable b)
  | .pow a n => (term_measurable a).pow_const n
  | .fn f a => (fun_measurable f).comp (term_measurable a)

theorem cond_measurable : ∀ p : Cond, MeasurableSet {ω | p.holds (ρ ω) = true}
  | .truth b => by simp [Cond.holds]
  | .le s t => by simpa only [Cond.holds, decide_eq_true_eq] using measurableSet_le (term_measurable h s) (term_measurable h t)
  | .lt s t => by simpa only [Cond.holds, decide_eq_true_eq] using measurableSet_lt (term_measurable h s) (term_measurable h t)
  | .not p => by
    have e : {ω | (Cond.not p).holds (ρ ω) = true} = {ω | p.holds (ρ ω) = true}ᶜ := by ext ω; simp [Cond.holds]
    rw [e]; exact (cond_measurable p).compl
  | .and p q => by
    have e : {ω | (Cond.and p q).holds (ρ ω) = true} = {ω | p.holds (ρ ω) = true} ∩ {ω | q.holds (ρ ω) = true} := by ext ω; simp [Cond.holds]
    rw [e]; exact (cond_measurable p).inter (cond_measurable q)
  | .or p q => by
    have e : {ω | (Cond.or p q).holds (ρ ω) = true} = {ω | p.holds (ρ ω) = true} ∪ {ω | q.holds (ρ ω) = true} := by ext ω; simp [Cond.holds]
    rw [e]; exact (cond_measurable p).union (cond_measurable q)

theorem piece_measurable : ∀ w : Piece, Measurable fun ω => w.denote (ρ ω)
  | .term t => term_measurable h t
  | .mask p f => (piece_measurable f).ite (cond_measurable h p) measurable_const
  | .add f g => (piece_measurable f).add (piece_measurable g)
  | .mul f g => (piece_measurable f).mul (piece_measurable g)

theorem weigh_measurable : ∀ ws : List (ℕ × Piece), Measurable fun ω => weigh ws (ρ ω)
  | [] => measurable_const
  | (j, w) :: ws => (piece_measurable (ρ := fun ω => (ρ ω).drop j) (fun i => by simp_rw [atom_drop]; exact h (i + j)) w).mul (weigh_measurable ws)

theorem value_measurable {f : Label → (ℕ → ℝ) → ℝ} (hf : Tame f) (l : Leaf) : Measurable fun ω => l.value f (ρ ω) :=
  (weigh_measurable h l.ws).mul ((hf.measurable l.v).comp (measurable_pi_iff.2 fun i => term_measurable h (l.rs.getD i .zero)))
end

theorem atom_front : ∀ {k : ℕ} (v : Fin k → ℝ) (xs : List ℝ) (i : ℕ), atomAt (List.ofFn v ++ xs) i = if h : i < k then v ⟨i, h⟩ else atomAt xs (i - k)
  | 0, _, _, _ => by simp
  | k + 1, v, xs, 0 => by simp [List.ofFn_succ, atomAt]
  | k + 1, v, xs, i + 1 => by
    rw [List.ofFn_succ, List.cons_append]
    show atomAt (List.ofFn (fun i => v i.succ) ++ xs) i = _
    rw [atom_front]
    by_cases hi : i < k
    · rw [dif_pos hi, dif_pos (Nat.succ_lt_succ hi)]; rfl
    · rw [dif_neg hi, dif_neg fun h => hi (Nat.lt_of_succ_lt_succ h), Nat.add_sub_add_right]

theorem front_measurable (k : ℕ) (xs : List ℝ) (i : ℕ) : Measurable fun v : Fin k → ℝ => atomAt (List.ofFn v ++ xs) i := by
  simp_rw [atom_front]
  by_cases hi : i < k
  · simp_rw [dif_pos hi]; exact measurable_pi_apply _
  · simp_rw [dif_neg hi]; exact measurable_const

/-- Every draw is between polynomials in the draws before it. -/
def Program.compact : Program → Bool
  | .point _ rs => rs.all wholeTerm
  | .void => true
  | .scale w e => wholePiece w && e.compact
  | .choose _ a b | .add a b => a.compact && b.compact
  | .draw w e => wholePiece w && ((pieceEnds false w).all wholePoly && !(pieceEnds false w).isEmpty) &&
      ((pieceEnds true w).all wholePoly && !(pieceEnds true w).isEmpty) && e.compact
  | .undefined => false

/-- The leaves are bounded, and zero behind some draws. -/
def Program.Bounded (f : Label → (ℕ → ℝ) → ℝ) (e : Program) : Prop := ∀ R : ℝ, ∃ S : ℝ, ∀ xs, (∀ i, |atomAt xs i| ≤ R) → ∀ l ∈ e.leaves, ∀ v : Fin l.k → ℝ,
  (l.value f (List.ofFn v ++ xs) ≠ 0 → ∀ i, |v i| ≤ S) ∧ |l.value f (List.ofFn v ++ xs)| ≤ S

private theorem numbers_local : ∀ rs : List Term, rs.all wholeTerm = true → ∀ R : ℝ, ∃ C, ∀ xs, (∀ i, |atomAt xs i| ≤ R) → ∀ i, |numbers rs xs i| ≤ C
  | [], _, _ => ⟨0, fun _ _ _ => by simp [numbers, Term.denote]⟩
  | t :: rs, h, R => by
    rw [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨C, hC⟩ := wholeTerm_local t h.1 R
    obtain ⟨D, hD⟩ := numbers_local rs h.2 R
    refine ⟨max C D, fun xs hx i => ?_⟩
    cases i with
    | zero => exact (hC xs hx).trans (le_max_left _ _)
    | succ i => exact (hD xs hx i).trans (le_max_right _ _)

private theorem ends_local : ∀ bs : List Poly, bs.all wholePoly = true → ∀ R : ℝ, ∃ C, ∀ xs, (∀ i, |atomAt xs i| ≤ R) → ∀ b ∈ bs, |eval xs b| ≤ C
  | [], _, _ => ⟨0, fun _ _ _ hb => by cases hb⟩
  | b :: bs, h, R => by
    rw [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨C, hC⟩ := wholePoly_local b h.1 R
    obtain ⟨D, hD⟩ := ends_local bs h.2 R
    refine ⟨max C D, fun xs hx c hc => ?_⟩
    rcases List.mem_cons.1 hc with rfl | hc
    · exact (hC xs hx).trans (le_max_left _ _)
    · exact (hD xs hx c hc).trans (le_max_right _ _)

private theorem times_bounded {f : Label → (ℕ → ℝ) → ℝ} {e : Program} {w : Piece} (hw : Local w.denote) (h : e.Bounded f) (R : ℝ) : ∃ S : ℝ, ∀ xs, (∀ i, |atomAt xs i| ≤ R) →
    ∀ l ∈ e.leaves, ∀ v : Fin l.k → ℝ, ((l.times w).value f (List.ofFn v ++ xs) ≠ 0 → ∀ i, |v i| ≤ S) ∧ |(l.times w).value f (List.ofFn v ++ xs)| ≤ S := by
  obtain ⟨C, hC⟩ := hw R
  obtain ⟨S, hS⟩ := h R
  refine ⟨max S (C * S), fun xs hx l hl v => ?_⟩
  obtain ⟨h1, h2⟩ := hS xs hx l hl v
  rw [times_value]
  refine ⟨fun ne i => (h1 (right_ne_zero_of_mul ne) i).trans (le_max_left _ _), ?_⟩
  rw [abs_mul]
  exact (mul_le_mul (hC xs hx) h2 (abs_nonneg _) ((abs_nonneg _).trans (hC xs hx))).trans (le_max_right _ _)

private theorem when_local (c : Cond) : Local (when c).denote := (Local.const 1).guarded fun xs => c.holds xs = true

/-- The variables of a leaf with one more draw. -/
theorem last_front {k : ℕ} (v : Fin (k + 1) → ℝ) (xs : List ℝ) :
    List.ofFn v ++ xs = List.ofFn (fun i : Fin k => v i.castSucc) ++ v (Fin.last k) :: xs := by
  rw [List.ofFn_succ', List.concat_eq_append, List.append_assoc]; rfl

theorem Program.bounded {f : Label → (ℕ → ℝ) → ℝ} (hf : Tame f) : ∀ e : Program, e.compact = true → e.Bounded f
  | .point v rs, h => fun R => by
    obtain ⟨C, hC⟩ := numbers_local rs h R
    obtain ⟨S, hS⟩ := hf.bounded v C
    refine ⟨S, fun xs hx l hl => ?_⟩
    rw [List.mem_singleton.1 hl]
    intro u
    refine ⟨fun _ i => i.elim0, ?_⟩
    rw [List.ofFn_zero, List.nil_append]
    simpa [Leaf.value, weigh] using hS _ (hC xs hx)
  | .void, _ => fun _ => ⟨0, fun _ _ _ hl => by cases hl⟩
  | .scale w e, h => fun R => by
    obtain ⟨hw, he⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨S, hS⟩ := times_bounded (wholePiece_local w hw) (bounded hf e he) R
    refine ⟨S, fun xs hx l hl => ?_⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl
    exact hS xs hx m hm
  | .choose c a b, h => fun R => by
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨S, hS⟩ := times_bounded (when_local c) (bounded hf a ha) R
    obtain ⟨T, hT⟩ := times_bounded (when_local (.not c)) (bounded hf b hb) R
    refine ⟨max S T, fun xs hx l hl => ?_⟩
    rcases List.mem_append.1 hl with hl | hl
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl
      exact fun v => ⟨fun ne i => ((hS xs hx m hm v).1 ne i).trans (le_max_left _ _), (hS xs hx m hm v).2.trans (le_max_left _ _)⟩
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl
      exact fun v => ⟨fun ne i => ((hT xs hx m hm v).1 ne i).trans (le_max_right _ _), (hT xs hx m hm v).2.trans (le_max_right _ _)⟩
  | .add a b, h => fun R => by
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨S, hS⟩ := bounded hf a ha R
    obtain ⟨T, hT⟩ := bounded hf b hb R
    refine ⟨max S T, fun xs hx l hl => ?_⟩
    rcases List.mem_append.1 hl with hl | hl
    · exact fun v => ⟨fun ne i => ((hS xs hx l hl v).1 ne i).trans (le_max_left _ _), (hS xs hx l hl v).2.trans (le_max_left _ _)⟩
    · exact fun v => ⟨fun ne i => ((hT xs hx l hl v).1 ne i).trans (le_max_right _ _), (hT xs hx l hl v).2.trans (le_max_right _ _)⟩
  | .draw w e, h => fun R => by
    simp only [compact, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
    obtain ⟨⟨⟨hw, h0, n0⟩, h1, n1⟩, he⟩ := h
    obtain ⟨A, hA⟩ := ends_local _ h0 R
    obtain ⟨B, hB⟩ := ends_local _ h1 R
    obtain ⟨S, hS⟩ := times_bounded (wholePiece_local w hw) (bounded hf e he) (max R (max A B))
    -- The draw itself is between its ends where the weight is not zero.
    refine ⟨max (max A B) (max S 0), fun xs hx l hl => ?_⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl
    intro v
    show (_ → _) ∧ _
    rw [last_front v xs]
    show ((m.times w).value f (List.ofFn (fun i : Fin m.k => v i.castSucc) ++ v (Fin.last m.k) :: xs) ≠ 0 → _) ∧
      |(m.times w).value f (List.ofFn (fun i : Fin m.k => v i.castSucc) ++ v (Fin.last m.k) :: xs)| ≤ _
    by_cases hz : w.denote (v (Fin.last m.k) :: xs) = 0
    · rw [times_value, hz, zero_mul]
      exact ⟨fun ne => absurd rfl ne, by rw [abs_zero]; exact (le_max_right _ _).trans (le_max_right _ _)⟩
    have hy : |v (Fin.last m.k)| ≤ max A B := by
      obtain ⟨a, ha, la⟩ := pieceEnds_spec (up := false) hz n0
      obtain ⟨b, hb, lb⟩ := pieceEnds_spec (up := true) hz n1
      have la : eval xs a ≤ v (Fin.last m.k) := la
      have lb : v (Fin.last m.k) ≤ eval xs b := lb
      exact abs_le.2 ⟨(neg_le_neg ((hA xs hx a ha).trans (le_max_left _ _))).trans ((neg_abs_le _).trans la), lb.trans ((le_abs_self _).trans ((hB xs hx b hb).trans (le_max_right _ _)))⟩
    have near : ∀ i, |atomAt (v (Fin.last m.k) :: xs) i| ≤ max R (max A B) := fun i => by
      cases i with
      | zero => exact hy.trans (le_max_right _ _)
      | succ i => exact (hx i).trans (le_max_left _ _)
    obtain ⟨h1, h2⟩ := hS _ near m hm fun i => v i.castSucc
    refine ⟨fun ne i => ?_, h2.trans ((le_max_left _ _).trans (le_max_right _ _))⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact hy.trans (le_max_left _ _)
    · exact (h1 ne j).trans ((le_max_left _ _).trans (le_max_right _ _))
  | .undefined, h => absurd h Bool.false_ne_true

/-- A bounded function that is zero outside of a box. -/
private theorem boxed {k : ℕ} {h : (Fin k → ℝ) → ℝ} (hm : Measurable h) {S : ℝ} (hs : ∀ v, (h v ≠ 0 → ∀ i, |v i| ≤ S) ∧ |h v| ≤ S) : Integrable h := by
  let B : Set (Fin k → ℝ) := Set.pi univ fun _ => Icc (-S) S
  have fin : volume B ≠ ⊤ := (isCompact_univ_pi fun _ => isCompact_Icc).measure_lt_top.ne
  have on : IntegrableOn h B := Measure.integrableOn_of_bounded (M := S) fin hm.aestronglyMeasurable (Filter.Eventually.of_forall fun v => (hs v).2)
  refine on.integrable_of_forall_not_mem_eq_zero fun v hv => ?_
  by_contra ne
  exact hv fun i _ => abs_le.1 ((hs v).1 ne i)

private theorem list_bound : ∀ xs : List ℝ, ∃ R : ℝ, ∀ i, |atomAt xs i| ≤ R
  | [] => ⟨0, fun i => by simp [atomAt]⟩
  | x :: xs => by
    obtain ⟨R, hR⟩ := list_bound xs
    refine ⟨max |x| R, fun i => ?_⟩
    cases i with
    | zero => exact le_max_left _ _
    | succ i => exact (hR i).trans (le_max_right _ _)

theorem Program.good {f : Label → (ℕ → ℝ) → ℝ} (hf : Tame f) {e : Program} (h : e.compact = true) (xs : List ℝ) : ∀ l ∈ e.leaves, Good l.k (l.value f) xs := fun l hl => by
  obtain ⟨R, hR⟩ := list_bound xs
  obtain ⟨S, hS⟩ := e.bounded hf h R
  exact boxed (value_measurable (front_measurable l.k xs) hf l) (hS xs hR l hl)

theorem Program.fine {f : Label → (ℕ → ℝ) → ℝ} (hf : Tame f) : ∀ e : Program, e.compact = true → e.Fine f
  | .point _ _, _ | .void, _ => trivial
  | .scale _ e, h => fine hf e (Bool.and_eq_true_iff.1 h).2
  | .choose _ a b, h | .add a b, h => ⟨fine hf a (Bool.and_eq_true_iff.1 h).1, fine hf b (Bool.and_eq_true_iff.1 h).2⟩
  | .draw _ e, h => ⟨fine hf e (Bool.and_eq_true_iff.1 h).2, fun xs _ hl => good hf h xs _ (List.mem_map_of_mem hl)⟩
  | .undefined, h => absurd h Bool.false_ne_true

/-- A test of a program whose draws are bounded is the sum over its leaves. -/
theorem Program.observed {f : Label → (ℕ → ℝ) → ℝ} (hf : Tame f) {e : Program} (h : e.compact = true) (xs : List ℝ) : e.test f xs = some (total f e.leaves xs) :=
  e.test_total xs (e.fine hf h)
#qsym_check_axioms Program.observed

/-! Other coordinates for the draws of a leaf. -/

/-- The integral in coordinates that are affine in the variables. -/
theorem change {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (hM : M.det ≠ 0) (b : Fin k → ℝ) {h : (Fin k → ℝ) → ℝ} (hh : Measurable h) (hi : Integrable h) :
    Integrable (fun u => h (M.mulVec u + b)) ∧ ∫ v, h v = |M.det| * ∫ u, h (M.mulVec u + b) := by
  let T := Matrix.toLin' M
  have mt : Measurable T := T.continuous_on_pi.measurable
  have hg : Measurable fun v : Fin k → ℝ => h (v + b) := hh.comp (measurable_id.add_const b)
  have ig : Integrable fun v : Fin k → ℝ => h (v + b) := hi.comp_add_right b
  have e := Real.map_matrix_volume_pi_eq_smul_volume_pi hM
  have on : Integrable (fun v : Fin k → ℝ => h (v + b)) (Measure.map T volume) := by rw [e]; exact ig.smul_measure ENNReal.ofReal_ne_top
  refine ⟨(integrable_map_measure hg.aestronglyMeasurable mt.aemeasurable).1 on, ?_⟩
  have v : ∫ u, h (M.mulVec u + b) = |M.det⁻¹| * ∫ v, h v := by
    calc ∫ u, h (M.mulVec u + b) = ∫ v, h (v + b) ∂(Measure.map T volume) := (integral_map mt.aemeasurable hg.aestronglyMeasurable).symm
      _ = |M.det⁻¹| * ∫ v, h (v + b) := by
        rw [e, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]
      _ = |M.det⁻¹| * ∫ v, h v := by rw [integral_add_right_eq_self]
  rw [v, abs_inv, mul_inv_cancel_left₀ (abs_ne_zero.2 hM)]

/-- The determinant, by its first row. -/
def det : (n : ℕ) → (Fin n → Fin n → ℚ) → ℚ
  | 0, _ => 1
  | n + 1, A => ((List.finRange (n + 1)).map fun j => if A 0 j = 0 then 0 else (-1) ^ (j : ℕ) * A 0 j * det n fun i l => A i.succ (j.succAbove l)).sum

theorem det_eq : ∀ (n : ℕ) (A : Fin n → Fin n → ℚ), (Matrix.of fun i j => (A i j : ℝ)).det = (det n A : ℝ)
  | 0, _ => by simp [det]
  | n + 1, A => by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_def, det, Rat.cast_list_sum, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
    have ih := det_eq n fun i l => A i.succ (j.succAbove l)
    show _ = ((if A 0 j = 0 then 0 else (-1) ^ (j : ℕ) * A 0 j * det n fun i l => A i.succ (j.succAbove l) : ℚ) : ℝ)
    rw [show (Matrix.of fun i j => (A i j : ℝ)).submatrix Fin.succ j.succAbove = Matrix.of fun i l => ((A i.succ (j.succAbove l) : ℚ) : ℝ) from rfl, ih]
    split_ifs with h0
    · simp [h0]
    · push_cast; rfl

/-- The coefficients of the first `k` variables, and the rest. -/
def linear : ℕ → Poly → Option (List ℚ × Poly)
  | 0, p => some ([], p)
  | k + 1, p => (split p).bind fun q => (number q.1).bind fun a => (linear k q.2).map fun r => (a :: r.1, r.2)

theorem linear_value (cs : List ℝ) : ∀ {k : ℕ} {p : Poly} {r : List ℚ × Poly}, linear k p = some r → ∀ u : Fin k → ℝ,
    eval (List.ofFn u ++ cs) p = ∑ j : Fin k, (r.1.getD j 0 : ℝ) * u j + eval cs r.2
  | 0, _, _, h, u => by cases h; simp
  | k + 1, p, _, h, u => by
    obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [List.ofFn_succ, List.cons_append, split_value _ _ hq, linear_value cs hr, show eval _ q.1 = a from number_value _ ha, Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]
    ring

/-- The old variables, by polynomials in new ones, with the constants behind them. -/
def place (s : List Poly) (k : ℕ) (us : List ℝ) : List ℝ := s.map (eval us) ++ us.drop k

/-- The size of the determinant of these coordinates. -/
def frame (k : ℕ) (s : List Poly) : Option ℚ := if s.length = k then (every (linear k) s).bind fun R =>
    let d := det k fun i j => (R.getD i ([], [])).1.getD j 0
    if d = 0 then none else some |d|
  else none

private theorem every_get {α β : Type} {f : α → Option β} : ∀ {l : List α} {l' : List β}, every f l = some l' → l'.length = l.length ∧
    ∀ i (h : i < l.length) (h' : i < l'.length), f l[i] = some l'[i]
  | [], _, e => by cases e; exact ⟨rfl, fun i h => absurd h (Nat.not_lt_zero _)⟩
  | a :: l, _, e => by
    obtain ⟨b, hb, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨bs, hs, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨len, all⟩ := every_get hs
    refine ⟨congrArg (· + 1) len, fun i h h' => ?_⟩
    cases i with
    | zero => exact hb
    | succ i => exact all i (Nat.lt_of_succ_lt_succ h) (Nat.lt_of_succ_lt_succ h')

theorem frame_spec {k : ℕ} {s : List Poly} {d : ℚ} (hd : frame k s = some d) (cs : List ℝ) {h : List ℝ → ℝ} (hh : Measurable fun v : Fin k → ℝ => h (List.ofFn v ++ cs))
    (hi : Good k h cs) : Good k (fun us => h (place s k us)) cs ∧ over k h cs = d * over k (fun us => h (place s k us)) cs := by
  unfold frame at hd
  split_ifs at hd with len
  obtain ⟨R, hR, hd⟩ := Option.bind_eq_some_iff.1 hd
  obtain ⟨lenR, rows⟩ := every_get hR
  dsimp only at hd
  split_ifs at hd with h0
  cases hd
  let A : Fin k → Fin k → ℚ := fun i j => (R.getD i ([], [])).1.getD j 0
  let M : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => (A i j : ℝ)
  let b : Fin k → ℝ := fun i => eval cs (R.getD i ([], [])).2
  have hM : M.det = (det k A : ℝ) := det_eq k A
  have ne : M.det ≠ 0 := by rw [hM]; exact Rat.cast_ne_zero.2 h0
  obtain ⟨i, v⟩ := change M ne b hh hi
  have same : ∀ u : Fin k → ℝ, List.ofFn (M.mulVec u + b) ++ cs = place s k (List.ofFn u ++ cs) := fun u => by
    unfold place
    rw [drop_behind]
    refine congrArg (· ++ cs) (List.ext_getElem (by simp [len]) fun j h1 h2 => ?_)
    have hj : j < k := by simpa using h1
    have row := rows j (len ▸ hj) (lenR ▸ len ▸ hj)
    rw [List.getElem_ofFn, List.getElem_map, linear_value cs row u]
    have g : R.getD j ([], []) = R[j]'(lenR ▸ len ▸ hj) := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (lenR ▸ len ▸ hj : j < R.length)]
    show ∑ l, (A ⟨j, hj⟩ l : ℝ) * u l + eval cs (R.getD j ([], [])).2 = _
    simp only [A, g]
  simp_rw [same] at i v
  refine ⟨i, ?_⟩
  unfold over
  rw [v, hM]; push_cast; rfl
#qsym_check_axioms frame_spec

/-- The polynomial for a variable. -/
def placed (s : List Poly) (i : ℕ) : Poly := match s[i]? with
  | some p => p
  | none => [([(2 * i, 1)], 1)]

theorem placed_value (s : List Poly) (us : List ℝ) (i : ℕ) : atomAt (place s s.length us) i = eval us (placed s i) := by
  unfold place
  have front : ∀ (xs ys : List ℝ) (i : ℕ), atomAt (xs ++ ys) i = if h : i < xs.length then xs[i] else atomAt ys (i - xs.length) := by
    intro xs
    induction xs with
    | nil => intro ys i; simp
    | cons x xs ih =>
      intro ys i
      cases i with
      | zero => simp [atomAt]
      | succ i =>
        show atomAt (xs ++ ys) i = _
        rw [ih]
        by_cases h : i < xs.length
        · have h' : i + 1 < (x :: xs).length := by simpa using h
          rw [dif_pos h, dif_pos h']; rfl
        · have h' : ¬i + 1 < (x :: xs).length := by simpa using h
          rw [dif_neg h, dif_neg h']; congr 1; simp
  rw [front]
  by_cases h : i < s.length
  · rw [dif_pos (by simpa using h)]
    simp [placed, List.getElem?_eq_getElem h]
  · rw [dif_neg (by simpa using h), atom_drop]
    simp only [List.length_map, Nat.sub_add_cancel (not_lt.1 h)]
    have e : variableAt us (2 * i) = atomAt us i := by simp [variableAt]
    simp [placed, List.getElem?_eq_none (not_lt.1 h), eval, value, monomialValue, e]

/-! Expressions in other coordinates. -/

/-- The polynomial of an expression whose variables are the polynomials `s`. -/
def termOver (s : ℕ → Poly) : Term → Option Poly
  | .zero => some []
  | .one => some (constant 1)
  | .nat n => some (constant n)
  | .int z => some (constant z)
  | .rat q => some (constant q)
  | .atom i => some (s i)
  | .neg a => (termOver s a).map (scaled [] (-1))
  | .inv a => (termOver s a).bind reciprocal
  | .add a b => (termOver s a).bind fun p => (termOver s b).map (RealTerm.add p)
  | .sub a b => (termOver s a).bind fun p => (termOver s b).map fun q => RealTerm.add p (scaled [] (-1) q)
  | .mul a b => (termOver s a).bind fun p => (termOver s b).map (RealTerm.mul p)
  | .div a b => (termOver s a).bind fun p => ((termOver s b).bind reciprocal).map (RealTerm.mul p)
  | .pow a n => (termOver s a).map (power · n)
  | .fn _ _ => none

section
variable {s : ℕ → Poly} {us vs : List ℝ} (hs : ∀ i, atomAt vs i = eval us (s i))
include hs

theorem termOver_value : ∀ {t : Term} {p : Poly}, termOver s t = some p → t.denote vs = eval us p
  | .zero, _, h => by cases h; rfl
  | .one, _, h => by cases h; rw [eval, RealTerm.constant_value]; simp [Term.denote]
  | .nat n, _, h => by cases h; rw [eval, RealTerm.constant_value]; simp [Term.denote]
  | .int z, _, h => by cases h; rw [eval, RealTerm.constant_value]; simp [Term.denote]
  | .rat q, _, h => by cases h; rw [eval, RealTerm.constant_value]; simp [Term.denote]
  | .atom i, _, h => by cases h; exact hs i
  | .neg a, _, h => by
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [Term.denote, termOver_value hp, eval, eval, RealTerm.scaled_value]; simp [monomialValue]
  | .inv a, _, h => by
    obtain ⟨p, hp, hq⟩ := Option.bind_eq_some_iff.1 h
    rw [Term.denote, termOver_value hp, eval, eval, RealTerm.reciprocal_value _ hq]
  | .add a b, _, h => by
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [Term.denote, termOver_value hp, termOver_value hq, eval, eval, eval, RealTerm.add_value]
  | .sub a b, _, h => by
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [Term.denote, termOver_value hp, termOver_value hq, eval, eval, eval, RealTerm.add_value, RealTerm.scaled_value]; simp [monomialValue]; ring
  | .mul a b, _, h => by
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [Term.denote, termOver_value hp, termOver_value hq, eval, eval, eval, RealTerm.mul_value]
  | .div a b, _, h => by
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨q, hq, hr⟩ := Option.bind_eq_some_iff.1 hr
    rw [Term.denote, termOver_value hp, termOver_value hq, eval, eval, eval, RealTerm.mul_value, RealTerm.reciprocal_value _ hr, div_eq_mul_inv]
  | .pow a n, _, h => by
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [Term.denote, termOver_value hp, eval, eval, RealTerm.power_value]
  | .fn _ _, _, h => by cases h
end

/-- The truth of a condition, where `sign` decides for polynomials. -/
def condOver (s : ℕ → Poly) (sign : Bool → Poly → Option Bool) : Cond → Option Bool
  | .truth b => some b
  | .le a b => (termOver s (.sub b a)).bind (sign false)
  | .lt a b => (termOver s (.sub b a)).bind (sign true)
  | .not p => (condOver s sign p).map Bool.not
  | .and p q => match condOver s sign p with
    | some false => some false
    | some true => condOver s sign q
    | none => match condOver s sign q with
      | some false => some false
      | _ => none
  | .or p q => match condOver s sign p with
    | some true => some true
    | some false => condOver s sign q
    | none => match condOver s sign q with
      | some true => some true
      | _ => none

theorem condOver_value {s : ℕ → Poly} {us vs : List ℝ} (hs : ∀ i, atomAt vs i = eval us (s i)) {sign : Bool → Poly → Option Bool} (hd : Decides us sign) :
    ∀ {c : Cond} {b : Bool}, condOver s sign c = some b → c.holds vs = b
  | .truth _, _, h => by cases h; rfl
  | .le x y, r, h => by
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.1 h
    have e : y.denote vs - x.denote vs = _ := termOver_value hs hp
    rw [Bool.eq_iff_iff, hd.least h, show value (variableAt us) p = eval us p from rfl, ← e, sub_nonneg]
    exact decide_eq_true_iff
  | .lt x y, r, h => by
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.1 h
    have e : y.denote vs - x.denote vs = _ := termOver_value hs hp
    rw [Bool.eq_iff_iff, hd.strict h, show value (variableAt us) p = eval us p from rfl, ← e, sub_pos]
    exact decide_eq_true_iff
  | .not p, r, h => by
    obtain ⟨b, hp, rfl⟩ := Option.map_eq_some_iff.1 h
    exact congrArg Bool.not (condOver_value hs hd hp)
  | .and p q, r, h => by
    unfold condOver at h
    show (p.holds vs && q.holds vs) = r
    split at h
    · rename_i e; rw [condOver_value hs hd e]; cases h; rfl
    · rename_i e; rw [condOver_value hs hd e, condOver_value hs hd h]; rfl
    · split at h
      · rename_i e; rw [condOver_value hs hd e]; cases h; exact Bool.and_false _
      · cases h
  | .or p q, r, h => by
    unfold condOver at h
    show (p.holds vs || q.holds vs) = r
    split at h
    · rename_i e; rw [condOver_value hs hd e]; cases h; rfl
    · rename_i e; rw [condOver_value hs hd e, condOver_value hs hd h]; rfl
    · split at h
      · rename_i e; rw [condOver_value hs hd e]; cases h; exact Bool.or_true _
      · cases h

/-- A product, which is zero where one factor is. -/
def times (p q : Option Poly) : Option Poly := match p with
  | some [] => some []
  | some p => match q with
    | some [] => some []
    | some q => some (RealTerm.mul p q)
    | none => none
  | none => match q with
    | some [] => some []
    | _ => none

theorem times_value' {us : List ℝ} {p q : Option Poly} {r : Poly} {x y : ℝ} (h : times p q = some r) (hx : ∀ a, p = some a → x = eval us a) (hy : ∀ a, q = some a → y = eval us a) :
    x * y = eval us r := by
  unfold times at h
  split at h
  · cases h; rw [hx _ rfl]; exact zero_mul _
  · split at h
    · cases h; rw [hy _ rfl]; exact mul_zero _
    · cases h; rw [hx _ rfl, hy _ rfl]; exact (RealTerm.mul_value _ _ _).symm
    · cases h
  · split at h
    · cases h; rw [hy _ rfl]; exact mul_zero _
    · cases h

def pieceOver (s : ℕ → Poly) (sign : Bool → Poly → Option Bool) : Piece → Option Poly
  | .term t => termOver s t
  | .mask c f => match condOver s sign c with
    | some true => pieceOver s sign f
    | some false => some []
    | none => match pieceOver s sign f with
      | some [] => some []
      | _ => none
  | .add f g => (pieceOver s sign f).bind fun p => (pieceOver s sign g).map (RealTerm.add p)
  | .mul f g => times (pieceOver s sign f) (pieceOver s sign g)

theorem pieceOver_value {s : ℕ → Poly} {us vs : List ℝ} (hs : ∀ i, atomAt vs i = eval us (s i)) {sign : Bool → Poly → Option Bool} (hd : Decides us sign) :
    ∀ {w : Piece} {p : Poly}, pieceOver s sign w = some p → w.denote vs = eval us p
  | .term _, _, h => termOver_value hs h
  | .mask c f, r, h => by
    unfold pieceOver at h
    show (if c.holds vs = true then f.denote vs else 0) = _
    split at h
    · rename_i e; rw [condOver_value hs hd e, if_pos rfl]; exact pieceOver_value hs hd h
    · rename_i e; rw [condOver_value hs hd e, if_neg Bool.false_ne_true]; cases h; rfl
    · split at h
      · rename_i e; rw [pieceOver_value hs hd e]; cases h; split_ifs <;> rfl
      · cases h
  | .add f g, _, h => by
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
    show f.denote vs + g.denote vs = _
    rw [pieceOver_value hs hd hp, pieceOver_value hs hd hq]; exact (RealTerm.add_value _ _ _).symm
  | .mul _ _, _, h => times_value' h (fun _ e => pieceOver_value hs hd e) fun _ e => pieceOver_value hs hd e

/-- The factors of a leaf, each of which reads the variables behind the first ones. -/
def weighOver (s : ℕ → Poly) (sign : Bool → Poly → Option Bool) : List (ℕ × Piece) → Option Poly
  | [] => some [([], 1)]
  | (j, w) :: ws => times (pieceOver (fun i => s (i + j)) sign w) (weighOver s sign ws)

theorem weighOver_value {s : ℕ → Poly} {us vs : List ℝ} (hs : ∀ i, atomAt vs i = eval us (s i)) {sign : Bool → Poly → Option Bool} (hd : Decides us sign) :
    ∀ {ws : List (ℕ × Piece)} {p : Poly}, weighOver s sign ws = some p → weigh ws vs = eval us p
  | [], _, h => by cases h; simp [weigh, eval, value, monomialValue]
  | (_, _) :: _, _, h => times_value' h (fun _ e => pieceOver_value (fun i => (atom_drop _ _ _).trans (hs _)) hd e) fun _ e => weighOver_value hs hd e

/-! Cylinders: every variable is between two polynomials in the variables behind it. -/

abbrev Range := Option Poly × Option Poly

def Inside : List Range → List ℝ → Prop
  | [], _ => True
  | r :: K, y :: xs => Inside K xs ∧ (∀ l, r.1 = some l → eval xs l < y) ∧ ∀ h, r.2 = some h → y < eval xs h
  | _ :: _, [] => False

/-- At the end of its range where it is least. -/
def least (r : Range) (a : ℚ) (b : Poly) : Option Poly := (if 0 < a then r.1 else r.2).map fun e => RealTerm.add b (scaled [] a e)

/-- A polynomial that is affine in every variable is not negative on a cylinder. -/
def nonneg : List Range → Poly → Bool
  | [], p => match number p with
    | some c => decide (0 ≤ c)
    | none => false
  | r :: K, p => match split p with
    | some (a, b) => match number a with
      | some a => if a = 0 then nonneg K b else match least r a b with
        | some q => nonneg K q
        | none => false
      | none => false
    | none => false

/-- It is positive. -/
def positive : List Range → Poly → Bool
  | [], p => match number p with
    | some c => decide (0 < c)
    | none => false
  | r :: K, p => match split p with
    | some (a, b) => match number a with
      | some a => if a = 0 then positive K b else match least r a b with
        | some q => nonneg K q
        | none => false
      | none => false
    | none => false

private theorem least_spec {r : Range} {a : ℚ} {b q : Poly} {y : ℝ} {xs : List ℝ} (h : least r a b = some q) (ha : a ≠ 0) (hl : ∀ l, r.1 = some l → eval xs l < y)
    (hh : ∀ h, r.2 = some h → y < eval xs h) : eval xs q < a * y + eval xs b := by
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
  have v : eval xs (RealTerm.add b (scaled [] a e)) = eval xs b + a * eval xs e := by
    show value _ _ = _
    rw [RealTerm.add_value, RealTerm.scaled_value]; simp [monomialValue]
  rw [v]
  split_ifs at he with h0
  · have := mul_lt_mul_of_pos_left (hl e he) (Rat.cast_pos.2 h0 : (0 : ℝ) < a); linarith
  · have := mul_lt_mul_of_neg_left (hh e he) (Rat.cast_lt_zero.2 (lt_of_le_of_ne (not_lt.1 h0) ha) : (a : ℝ) < 0); linarith

theorem nonneg_value : ∀ {K : List Range} {p : Poly} {xs : List ℝ}, nonneg K p = true → Inside K xs → 0 ≤ eval xs p
  | [], p, xs, h, _ => by
    unfold nonneg at h
    split at h
    · rename_i c hc
      rw [show eval xs p = c from number_value _ hc]; exact Rat.cast_nonneg.2 (of_decide_eq_true h)
    · cases h
  | _ :: _, _, [], _, hi => hi.elim
  | r :: K, p, y :: xs, h, hi => by
    obtain ⟨hK, hl, hh⟩ := hi
    unfold nonneg at h
    split at h
    · rename_i a b hs
      split at h
      · rename_i a' ha
        rw [split_value y xs hs, show eval xs a = a' from number_value _ ha]
        split_ifs at h with h0
        · subst h0; rw [Rat.cast_zero, zero_mul, zero_add]; exact nonneg_value h hK
        · split at h
          · rename_i q hq
            exact (nonneg_value h hK).trans (least_spec hq h0 hl hh).le
          · cases h
      · cases h
    · cases h

theorem positive_value : ∀ {K : List Range} {p : Poly} {xs : List ℝ}, positive K p = true → Inside K xs → 0 < eval xs p
  | [], p, xs, h, _ => by
    unfold positive at h
    split at h
    · rename_i c hc
      rw [show eval xs p = c from number_value _ hc]; exact Rat.cast_pos.2 (of_decide_eq_true h)
    · cases h
  | _ :: _, _, [], _, hi => hi.elim
  | r :: K, p, y :: xs, h, hi => by
    obtain ⟨hK, hl, hh⟩ := hi
    unfold positive at h
    split at h
    · rename_i a b hs
      split at h
      · rename_i a' ha
        rw [split_value y xs hs, show eval xs a = a' from number_value _ ha]
        split_ifs at h with h0
        · subst h0; rw [Rat.cast_zero, zero_mul, zero_add]; exact positive_value h hK
        · split at h
          · rename_i q hq
            exact (nonneg_value h hK).trans_lt (least_spec hq h0 hl hh)
          · cases h
      · cases h
    · cases h

/-- The sign of such a polynomial on a cylinder. -/
def sign (K : List Range) (strict : Bool) (p : Poly) : Option Bool :=
  let n := scaled [] (-1) p
  if strict then if positive K p then some true else if nonneg K n then some false else none
  else if nonneg K p then some true else if positive K n then some false else none

theorem sign_decides {K : List Range} {xs : List ℝ} (hi : Inside K xs) : Decides xs (sign K) := by
  have neg (p : Poly) : eval xs (scaled [] (-1) p) = -eval xs p := by
    show value _ _ = _
    rw [RealTerm.scaled_value]; simp [monomialValue]
  constructor
  · intro p b h
    unfold sign at h
    simp only [Bool.false_eq_true, if_false] at h
    split_ifs at h with h1 h2
    · cases h; exact iff_of_true rfl (nonneg_value h1 hi)
    · cases h
      have := positive_value h2 hi
      rw [neg] at this
      exact iff_of_false Bool.false_ne_true (not_le.2 (neg_pos.1 this))
  · intro p b h
    unfold sign at h
    simp only [if_true] at h
    split_ifs at h with h1 h2
    · cases h; exact iff_of_true rfl (positive_value h1 hi)
    · cases h
      have := nonneg_value h2 hi
      rw [neg] at this
      exact iff_of_false Bool.false_ne_true (not_lt.2 (neg_nonneg.1 this))
#qsym_check_axioms sign_decides

/-! Polynomials whose coefficients are computed. Lean evaluates by need, and
long sums would leave deep towers of rational operations. A match on a number
computes it. -/

/-- The same function, after the number has been computed. -/
def strictNat {α : Type} (n : ℕ) (k : ℕ → α) : α := match n with
  | 0 => k 0
  | n + 1 => k (n + 1)
theorem strictNat_eq {α : Type} (n : ℕ) (k : ℕ → α) : strictNat n k = k n := by cases n <;> rfl
def strictRat {α : Type} : ℚ → (ℚ → α) → α
  | ⟨.ofNat 0, d, h, c⟩, k => k ⟨.ofNat 0, d, h, c⟩
  | ⟨.ofNat (n + 1), 0, h, c⟩, k => k ⟨.ofNat (n + 1), 0, h, c⟩
  | ⟨.ofNat (n + 1), d + 1, h, c⟩, k => k ⟨.ofNat (n + 1), d + 1, h, c⟩
  | ⟨.negSucc 0, 0, h, c⟩, k => k ⟨.negSucc 0, 0, h, c⟩
  | ⟨.negSucc 0, d + 1, h, c⟩, k => k ⟨.negSucc 0, d + 1, h, c⟩
  | ⟨.negSucc (n + 1), 0, h, c⟩, k => k ⟨.negSucc (n + 1), 0, h, c⟩
  | ⟨.negSucc (n + 1), d + 1, h, c⟩, k => k ⟨.negSucc (n + 1), d + 1, h, c⟩
theorem strictRat_eq {α : Type} (q : ℚ) (k : ℚ → α) : strictRat q k = k q := by
  obtain ⟨n, d, h, c⟩ := q
  rcases n with (_ | n) | (_ | n) <;> rcases d with _ | d <;> rfl
def strictMonomial {α : Type} : Monomial → (Monomial → α) → α
  | [], k => k []
  | (x, i) :: m, k => strictNat x fun x => strictNat i fun i => strictMonomial m fun m => k ((x, i) :: m)
theorem strictMonomial_eq {α : Type} : ∀ (m : Monomial) (k : Monomial → α), strictMonomial m k = k m
  | [], _ => rfl
  | (x, i) :: m, k => by rw [strictMonomial, strictNat_eq, strictNat_eq, strictMonomial_eq m]
def strictPoly {α : Type} : Poly → (Poly → α) → α
  | [], k => k []
  | (m, c) :: p, k => strictMonomial m fun m => strictRat c fun c => strictPoly p fun p => k ((m, c) :: p)
theorem strictPoly_eq {α : Type} : ∀ (p : Poly) (k : Poly → α), strictPoly p k = k p
  | [], _ => rfl
  | (m, c) :: p, k => by rw [strictPoly, strictMonomial_eq, strictRat_eq, strictPoly_eq p]

/-- A polynomial that is computed. -/
def strictly (p : Poly) : Option Poly := strictPoly p some
theorem strictly_some {p q : Poly} (h : strictly p = some q) : p = q := Option.some.inj ((strictPoly_eq p some).symm.trans h)

/-! Integrals on cylinders. -/

/-- The integral of a polynomial over the innermost variable. -/
def between (lo hi : Poly) : Poly → Option Poly
  | [] => some []
  | (m, c) :: p => (between lo hi p).bind fun q => (lowerMonomial (order m).2).map fun n =>
      RealTerm.add (scaled n (c / ((order m).1 + 1 : ℕ)) (RealTerm.add (power hi ((order m).1 + 1)) (scaled [] (-1) (power lo ((order m).1 + 1))))) q

theorem between_value (xs : List ℝ) {lo hi : Poly} : ∀ {p q : Poly}, between lo hi p = some q →
    Continuous (fun y => eval (y :: xs) p) ∧ ∫ y in (eval xs lo)..(eval xs hi), eval (y :: xs) p = eval xs q
  | [], _, h => by cases h; exact ⟨continuous_const, by simp [eval, value]⟩
  | (m, c) :: p, _, h => by
    obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨cont, v⟩ := between_value xs hq
    have e : (fun y => eval (y :: xs) ((m, c) :: p)) = fun y => (c * monomialValue (variableAt xs) n) * y ^ (order m).1 + eval (y :: xs) p := by
      funext y
      show (c : ℝ) * monomialValue _ m + _ = _
      rw [order_value, lowerMonomial_value y xs hn]; ring
    have one : Continuous fun y : ℝ => (c * monomialValue (variableAt xs) n) * y ^ (order m).1 := by fun_prop
    rw [e]
    refine ⟨one.add cont, ?_⟩
    rw [intervalIntegral.integral_add (one.intervalIntegrable _ _) (cont.intervalIntegrable _ _), v, intervalIntegral.integral_const_mul, integral_pow]
    show _ = value _ (RealTerm.add _ _)
    rw [RealTerm.add_value, RealTerm.scaled_value, RealTerm.add_value, RealTerm.scaled_value, RealTerm.power_value, RealTerm.power_value]
    simp only [monomialValue]; push_cast; ring

/-- How the range of a variable is cut, with the same for the variables inside
of it. The factors vanish in front of the first number and behind the last. -/
inductive Tree (π : Type) where
  | zero
  | here
  | start (l : π) (T : Tree π)
  | next (h : π) (T rest : Tree π)
  | stop

def Tree.map {π σ : Type} (f : π → σ) : Tree π → Tree σ
  | zero => zero
  | here => here
  | start l T => start (f l) (T.map f)
  | next h T rest => next (f h) (T.map f) (rest.map f)
  | stop => stop

def free : ℕ → List Range → List Range
  | 0, K => K
  | n + 1, K => (none, none) :: free n K

theorem free_inside {K : List Range} {xs : List ℝ} (h : Inside K xs) : ∀ {n : ℕ} (v : Fin n → ℝ), Inside (free n K) (List.ofFn v ++ xs)
  | 0, _ => by simpa [free] using h
  | n + 1, v => by
    rw [List.ofFn_succ, List.cons_append]
    refine ⟨free_inside h _, ?_, ?_⟩ <;> intro _ e <;> cases e

def nothing : Option Poly → Bool
  | some [] => true
  | _ => false

theorem nothing_iff {p : Option Poly} (h : nothing p = true) : p = some [] := by
  unfold nothing at h
  split at h
  · rfl
  · cases h

/-- The integral of the factors over `n` variables. With an end `l` it is the
one over the numbers behind it. -/
def worth (s : ℕ → Poly) (ws : List (ℕ × Piece)) : Tree Poly → ℕ → List Range → Option Poly → Option Poly
  | .zero, n, K, none => if nothing (weighOver s (sign (free n K)) ws) then some [] else none
  | .here, 0, K, none => (weighOver s (sign K) ws).bind strictly
  | .start l T, n + 1, K, none => if nothing (weighOver s (sign (free n ((none, some l) :: K))) ws) then worth s ws T (n + 1) K (some l) else none
  | .next h T rest, n + 1, K, some l => if positive K (RealTerm.add h (scaled [] (-1) l)) then
      (worth s ws T n ((some l, some h) :: K) none).bind fun p => ((between l h p).bind strictly).bind fun q =>
        (worth s ws rest (n + 1) K (some h)).bind fun r => strictly (RealTerm.add q r) else none
  | .stop, n + 1, K, some l => if nothing (weighOver s (sign (free n ((some l, none) :: K))) ws) then some [] else none
  | _, _, _, _ => none

/-- What this is for a function of the variables. -/
def Worth (g : List ℝ → ℝ) (n : ℕ) (xs : List ℝ) (p : Poly) : Option Poly → Prop
  | none => over n g xs = eval xs p
  | some l => ∃ m, n = m + 1 ∧ ∫ y in Ioi (eval xs l), over m g (y :: xs) = eval xs p

variable {s : ℕ → Poly} {ws : List (ℕ × Piece)} {g : List ℝ → ℝ}

private theorem vanish (hg : ∀ {K xs p}, Inside K xs → weighOver s (sign K) ws = some p → g xs = eval xs p) {n : ℕ} {K : List Range} {xs : List ℝ} (hi : Inside K xs)
    (h : nothing (weighOver s (sign (free n K)) ws) = true) : over n g xs = 0 := by
  unfold over
  have e : (fun v : Fin n → ℝ => g (List.ofFn v ++ xs)) = fun _ => 0 := funext fun v => (hg (free_inside hi v) (nothing_iff h)).trans rfl
  rw [e, integral_zero]

theorem worth_value (hg : ∀ {K xs p}, Inside K xs → weighOver s (sign K) ws = some p → g xs = eval xs p) : ∀ (T : Tree Poly) {n : ℕ} {K : List Range} {lo : Option Poly} {p : Poly}
    {xs : List ℝ}, worth s ws T n K lo = some p → Inside K xs → Good n g xs → Worth g n xs p lo
  | .zero, n, K, none, _, xs, h, hi, _ => by
    unfold worth at h
    split_ifs at h with hz
    cases h; exact vanish hg hi hz
  | .here, 0, K, none, _, xs, h, hi, _ => by
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.1 h
    cases strictly_some h
    exact (over_zero _ _).trans (hg hi hp)
  | .start l T, n + 1, K, none, p, xs, h, hi, i => by
    unfold worth at h
    split_ifs at h with hz
    obtain ⟨m, hm, v⟩ := worth_value hg T h hi i
    cases hm
    obtain ⟨-, j, e⟩ := peel i
    show over (n + 1) g xs = _
    rw [e, ← integral_add_compl (measurableSet_Ioi (a := eval xs l)) j, v]
    have z : ∫ y in (Ioi (eval xs l))ᶜ, over n g (y :: xs) = 0 := by
      rw [compl_Ioi, integral_Iic_eq_integral_Iio]
      refine (setIntegral_congr_fun measurableSet_Iio fun y hy => ?_).trans (integral_zero _ _)
      exact vanish hg (K := (none, some l) :: K) ⟨hi, (fun _ e => by cases e), (fun _ e => by cases e; exact hy)⟩ hz
    rw [z, add_zero]
  | .next h' T rest, n + 1, K, some l, _, xs, h, hi, i => by
    unfold worth at h
    split_ifs at h with hp
    obtain ⟨p, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨q, h2, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨q', h2, hq⟩ := Option.bind_eq_some_iff.1 h2
    cases strictly_some hq
    obtain ⟨r, h3, h⟩ := Option.bind_eq_some_iff.1 h
    cases strictly_some h
    obtain ⟨m, hm, v⟩ := worth_value hg rest h3 hi i
    cases hm
    obtain ⟨near, j, -⟩ := peel i
    have less : eval xs l < eval xs h' := by
      have := positive_value hp hi
      have e : eval xs (RealTerm.add h' (scaled [] (-1) l)) = eval xs h' - eval xs l := by
        show value _ _ = _
        rw [RealTerm.add_value, RealTerm.scaled_value]; simp [monomialValue]; ring
      rw [e] at this; exact sub_pos.1 this
    refine ⟨n, rfl, ?_⟩
    rw [← Ioc_union_Ioi_eq_Ioi less.le, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi j.integrableOn j.integrableOn, v]
    show _ = value _ (RealTerm.add q r)
    rw [RealTerm.add_value]
    refine congrArg (· + _) ?_
    rw [← intervalIntegral.integral_of_le less.le, show value (variableAt xs) q = eval xs q from rfl, ← (between_value xs h2).2]
    rw [intervalIntegral.integral_of_le less.le, intervalIntegral.integral_of_le less.le, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [near] with y hy inside
    exact worth_value hg T h1 ⟨hi, (fun _ e => by cases e; exact inside.1), (fun _ e => by cases e; exact inside.2)⟩ hy
  | .stop, n + 1, K, some l, _, xs, h, hi, i => by
    unfold worth at h
    split_ifs at h with hz
    cases h
    refine ⟨n, rfl, (setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_).trans (integral_zero _ _)⟩
    exact vanish hg (K := (some l, none) :: K) ⟨hi, (fun _ e => by cases e; exact hy), (fun _ e => by cases e)⟩ hz
  | .zero, _, _, some _, _, _, h, _, _ => by cases h
  | .here, 0, _, some _, _, _, h, _, _ => by cases h
  | .here, _ + 1, _, _, _, _, h, _, _ => by cases h
  | .start _ _, 0, _, _, _, _, h, _, _ => by cases h
  | .start _ _, _ + 1, _, some _, _, _, h, _, _ => by cases h
  | .next _ _ _, 0, _, _, _, _, h, _, _ => by cases h
  | .next _ _ _, _ + 1, _, none, _, _, h, _, _ => by cases h
  | .stop, 0, _, _, _, _, h, _, _ => by cases h
  | .stop, _ + 1, _, none, _, _, h, _, _ => by cases h
#qsym_check_axioms worth_value

end QSym.Distribution.Cylinder
