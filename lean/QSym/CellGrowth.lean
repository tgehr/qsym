import QSym.CellTree
import QSym.DensityData

/-!
Tests of programs whose draws have no bounds. The integral of a test exists
for all values of the draws outside of it, if the test grows at most like a
power of the draws, and every draw has the moment that this needs. Trees are
the evidence for the moments, and their values may grow, too.
-/
noncomputable section
namespace QSym.Distribution.Cells
open MeasureTheory Set RealTerm
open Range (Between)
open Cylinder

/-! Growth. -/

/-- The sum of the absolute values, and one more. -/
def extent (xs : List ℝ) : ℝ := 1 + (xs.map fun x => |x|).sum

theorem extent_cons (y : ℝ) (xs : List ℝ) : extent (y :: xs) = extent xs + |y| := by simp only [extent, List.map_cons, List.sum_cons]; ring
theorem one_le_extent : ∀ xs : List ℝ, 1 ≤ extent xs
  | [] => by simp [extent]
  | x :: xs => by rw [extent_cons]; exact (one_le_extent xs).trans (le_add_of_nonneg_right (abs_nonneg x))
theorem extent_pos (xs : List ℝ) : 0 < extent xs := zero_lt_one.trans_le (one_le_extent xs)
theorem atom_extent : ∀ (xs : List ℝ) (i : ℕ), |atomAt xs i| ≤ extent xs
  | [], i => by simp [atomAt, extent]
  | x :: xs, 0 => by rw [extent_cons]; exact le_add_of_nonneg_left (extent_pos xs).le
  | x :: xs, i + 1 => by rw [extent_cons]; exact (atom_extent xs i).trans (le_add_of_nonneg_right (abs_nonneg x))

/-- At most a multiple of this power. -/
def Grows (h : List ℝ → ℝ) (n : ℕ) : Prop := ∃ C, 0 ≤ C ∧ ∀ xs, |h xs| ≤ C * extent xs ^ n

section
variable {g h : List ℝ → ℝ} {m n : ℕ}

theorem Grows.mono (k : Grows h m) (l : m ≤ n) : Grows h n :=
  k.imp fun _ hC => ⟨hC.1, fun xs => (hC.2 xs).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_extent xs) l) hC.1)⟩
theorem Grows.add (j : Grows g m) (k : Grows h n) : Grows (fun xs => g xs + h xs) (max m n) := by
  obtain ⟨C, hC, c⟩ := j.mono (le_max_left m n)
  obtain ⟨D, hD, d⟩ := k.mono (le_max_right m n)
  exact ⟨C + D, add_nonneg hC hD, fun xs => (abs_add _ _).trans (by rw [add_mul]; exact add_le_add (c xs) (d xs))⟩
theorem Grows.mul (j : Grows g m) (k : Grows h n) : Grows (fun xs => g xs * h xs) (m + n) := by
  obtain ⟨C, hC, c⟩ := j
  obtain ⟨D, hD, d⟩ := k
  refine ⟨C * D, mul_nonneg hC hD, fun xs => ?_⟩
  rw [abs_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (c xs) (d xs) (abs_nonneg _) (mul_nonneg hC (pow_nonneg (extent_pos xs).le _))
theorem Grows.pow (k : Grows h m) (n : ℕ) : Grows (fun xs => h xs ^ n) (n * m) := by
  obtain ⟨C, hC, c⟩ := k
  refine ⟨C ^ n, pow_nonneg hC n, fun xs => ?_⟩
  rw [abs_pow, Nat.mul_comm, pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (c xs) n
/-- A function that is smaller than one that grows so, or than one. -/
theorem Grows.below (k : Grows h m) (l : ∀ xs, |g xs| ≤ 1 + |h xs|) : Grows g m := by
  obtain ⟨C, hC, c⟩ := k
  refine ⟨1 + C, add_nonneg zero_le_one hC, fun xs => (l xs).trans ?_⟩
  rw [add_mul, one_mul]
  exact add_le_add (one_le_pow₀ (one_le_extent xs)) (c xs)
theorem Grows.bounded {C : ℝ} (c : ∀ xs, |h xs| ≤ C) : Grows h 0 := ⟨C, (abs_nonneg _).trans (c []), fun xs => by rw [pow_zero, mul_one]; exact c xs⟩
end

/-! Bounded expressions, and others that grow like a power. -/

/-- Functions between two numbers. -/
def _root_.QSym.RealTerm.Term.capped (t : Term) : Bool := t.reads (fun _ => false) || match t with
  | .neg a | .pow a _ => a.capped
  | .add a b | .sub a b | .mul a b => a.capped && b.capped
  | .div a b => a.capped && b.reads fun _ => false
  | .fn .exp a => (Term.neg a).sure [] .least
  | .fn f _ => f.flat
  | _ => false

theorem capped_spec (t : Term) (h : t.capped = true) : ∃ C, ∀ xs, |t.denote xs| ≤ C := by
  have constant : ∀ {t : Term}, t.reads (fun _ => false) = true → ∃ C, ∀ xs, |t.denote xs| ≤ C := fun {t} s =>
    ⟨|t.denote []|, fun xs => by rw [Term.reads_value (ok := fun _ => false) (us := xs) (vs := []) (fun _ h => by cases h) t s]⟩
  induction t with
  | zero | one | nat | int | rat => exact constant rfl
  | atom i => cases h
  | neg a ih =>
    unfold Term.capped at h
    refine (Bool.or_eq_true_iff.1 h).elim constant fun h => ?_
    obtain ⟨C, hC⟩ := ih h; exact ⟨C, fun xs => by show |-a.denote xs| ≤ C; rw [abs_neg]; exact hC xs⟩
  | pow a n ih =>
    unfold Term.capped at h
    refine (Bool.or_eq_true_iff.1 h).elim constant fun h => ?_
    obtain ⟨C, hC⟩ := ih h; exact ⟨C ^ n, fun xs => by show |a.denote xs ^ n| ≤ _; rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hC xs) n⟩
  | inv a _ => unfold Term.capped at h; exact (Bool.or_eq_true_iff.1 h).elim constant fun h => by cases h
  | add a b iha ihb =>
    unfold Term.capped at h
    refine (Bool.or_eq_true_iff.1 h).elim constant fun h => ?_
    obtain ⟨C, hC⟩ := iha (Bool.and_eq_true_iff.1 h).1
    obtain ⟨D, hD⟩ := ihb (Bool.and_eq_true_iff.1 h).2
    exact ⟨C + D, fun xs => (abs_add _ _).trans (add_le_add (hC xs) (hD xs))⟩
  | sub a b iha ihb =>
    unfold Term.capped at h
    refine (Bool.or_eq_true_iff.1 h).elim constant fun h => ?_
    obtain ⟨C, hC⟩ := iha (Bool.and_eq_true_iff.1 h).1
    obtain ⟨D, hD⟩ := ihb (Bool.and_eq_true_iff.1 h).2
    exact ⟨C + D, fun xs => (abs_sub _ _).trans (add_le_add (hC xs) (hD xs))⟩
  | mul a b iha ihb =>
    unfold Term.capped at h
    refine (Bool.or_eq_true_iff.1 h).elim constant fun h => ?_
    obtain ⟨C, hC⟩ := iha (Bool.and_eq_true_iff.1 h).1
    obtain ⟨D, hD⟩ := ihb (Bool.and_eq_true_iff.1 h).2
    exact ⟨C * D, fun xs => by
      show |a.denote xs * b.denote xs| ≤ _
      rw [abs_mul]; exact mul_le_mul (hC xs) (hD xs) (abs_nonneg _) ((abs_nonneg _).trans (hC xs))⟩
  | div a b iha _ =>
    unfold Term.capped at h
    refine (Bool.or_eq_true_iff.1 h).elim constant fun h => ?_
    obtain ⟨C, hC⟩ := iha (Bool.and_eq_true_iff.1 h).1
    exact ⟨C * |b.denote []|⁻¹, fun xs => by
      show |a.denote xs / b.denote xs| ≤ _
      rw [Term.reads_value (ok := fun _ => false) (us := xs) (vs := []) (fun _ h => by cases h) b (Bool.and_eq_true_iff.1 h).2, abs_div, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hC xs) (inv_nonneg.2 (abs_nonneg _))⟩
  | fn f a _ =>
    unfold Term.capped at h
    refine (Bool.or_eq_true_iff.1 h).elim constant fun h => ?_
    by_cases e : f = .exp
    · subst e
      refine ⟨1, fun xs => ?_⟩
      have s := Term.sure_spec (g := .least) (xs := xs) (fun _ h => absurd h List.not_mem_nil) h
      show |Real.exp (a.denote xs)| ≤ 1
      rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.2 (neg_nonneg.1 s)
    · have k : f.flat = true := by cases f <;> first | exact h | exact absurd rfl e
      obtain ⟨C, hC⟩ := Fun.flat_value k
      exact ⟨C, fun xs => hC _⟩

/-- A power of the draws like which an expression grows. -/
def _root_.QSym.RealTerm.Term.growth (t : Term) : Option ℕ := if t.capped then some 0 else match t with
  | .atom _ => some 1
  | .neg a | .fn .abs a | .fn .sqrt a => a.growth
  | .add a b | .sub a b => a.growth.bind fun m => b.growth.map (max m)
  | .mul a b => a.growth.bind fun m => b.growth.map (m + ·)
  | .div a b => if b.reads (fun _ => false) then a.growth else none
  | .pow a n => a.growth.map (n * ·)
  | _ => none

theorem growth_spec (t : Term) : ∀ {n : ℕ}, t.growth = some n → Grows (fun xs => t.denote xs) n := by
  have start : ∀ {t : Term} {n : ℕ} {o : Option ℕ}, (if t.capped = true then some 0 else o) = some n → (o = some n → Grows (fun xs => t.denote xs) n) → Grows (fun xs => t.denote xs) n := fun {t n o} h k => by
    split_ifs at h with c
    · cases h; obtain ⟨C, hC⟩ := capped_spec t c; exact .bounded hC
    · exact k h
  induction t with
  | atom i => exact fun h => start h fun h => by cases h; exact ⟨1, zero_le_one, fun xs => by rw [one_mul, pow_one]; exact atom_extent xs i⟩
  | neg a ih => exact fun h => start h fun h => (ih h).imp fun C hC => ⟨hC.1, fun xs => by show |-a.denote xs| ≤ _; rw [abs_neg]; exact hC.2 xs⟩
  | add a b iha ihb =>
    exact fun h => start h fun h => by
      obtain ⟨m, hm, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 h
      exact (iha hm).add (ihb hk)
  | sub a b iha ihb =>
    exact fun h => start h fun h => by
      obtain ⟨m, hm, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 h
      have n : Grows (fun xs => -b.denote xs) k := (ihb hk).imp fun C hC => ⟨hC.1, fun xs => by rw [abs_neg]; exact hC.2 xs⟩
      have := (iha hm).add n
      simp only [← sub_eq_add_neg] at this
      exact this
  | mul a b iha ihb =>
    exact fun h => start h fun h => by
      obtain ⟨m, hm, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 h
      exact (iha hm).mul (ihb hk)
  | div a b iha _ =>
    exact fun h => start h fun h => by
      split_ifs at h with r
      have k := (iha h).mul (Grows.bounded (h := fun xs => (b.denote xs)⁻¹) (C := |(b.denote [])⁻¹|) fun xs => by
        show |(b.denote xs)⁻¹| ≤ _
        rw [Term.reads_value (ok := fun _ => false) (us := xs) (vs := []) (fun _ h => by cases h) b r])
      simp only [Nat.add_zero, ← div_eq_mul_inv] at k
      exact k
  | pow a n ih =>
    exact fun h => start h fun h => by
      obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 h
      exact (ih hm).pow n
  | fn f a ih =>
    intro n h
    cases f with
    | abs => exact start h fun h => (ih h).imp fun C hC => ⟨hC.1, fun xs => by show |(|a.denote xs|)| ≤ _; rw [abs_abs]; exact hC.2 xs⟩
    | sqrt =>
      refine start h fun h => (ih h).below fun xs => ?_
      show |Real.sqrt (a.denote xs)| ≤ _
      rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_left (by positivity)]
      nlinarith [abs_nonneg (a.denote xs), le_abs_self (a.denote xs)]
    | _ => exact start h fun h => by cases h
  | _ => exact fun h => start h fun h => by cases h

def _root_.QSym.RealTerm.Piece.growth : Piece → Option ℕ
  | .term t => t.growth
  | .mask _ f => f.growth
  | .add f g => f.growth.bind fun m => g.growth.map (max m)
  | .mul f g => f.growth.bind fun m => g.growth.map (m + ·)

theorem piece_growth : ∀ {w : Piece} {n : ℕ}, w.growth = some n → Grows (fun xs => w.denote xs) n
  | .term t, _, h => growth_spec t h
  | .mask p f, _, h => (piece_growth (w := f) h).imp fun C hC => ⟨hC.1, fun xs => by
      show |if p.holds xs = true then f.denote xs else 0| ≤ _
      split
      · exact hC.2 xs
      · rw [abs_zero]; exact (abs_nonneg _).trans (hC.2 xs)⟩
  | .add f g, _, h => by
    obtain ⟨m, hm, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 h
    exact (piece_growth hm).add (piece_growth hk)
  | .mul f g, _, h => by
    obtain ⟨m, hm, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 h
    exact (piece_growth hm).mul (piece_growth hk)

/-! Draws. -/

/-- A tree for an integral over a draw, which is this expression in the draws before it. -/
structure Drawn where
  ns : List Note
  T : Tree
  m : Term
  N : Option Names

def Drawn.is (d : Drawn) (w : Piece) : Bool := match noted d.ns [] with
  | some hs => match d.T.value w 1 hs none none with
    | some v => v.agrees hs d.N d.m
    | none => false
  | none => false

theorem Drawn.is_spec {d : Drawn} {w : Piece} (pos : ∀ xs, 0 ≤ w.denote xs) (h : d.is w = true) (xs : List ℝ) : Integrable (fun y => w.denote (y :: xs)) ∧ ∫ y, w.denote (y :: xs) = d.m.denote xs := by
  unfold is at h
  split at h
  · rename_i hs hn
    have fs : ∀ f ∈ hs, Fact.holds xs f := noted_spec hn fun _ h => absurd h List.not_mem_nil
    split at h
    · rename_i v hv
      obtain ⟨g, i⟩ := Tree.value_spec hv (us := xs) (.inl pos) fs
      rw [show Between ((none : Option Term).map (Term.denote xs)) ((none : Option Term).map (Term.denote xs)) = univ from Range.between_none] at i
      simp only [over_zero] at i
      refine ⟨integrableOn_univ.1 i.1, ?_⟩
      rw [← setIntegral_univ, i.2, Term.agrees_value fs h]
    · cases h
  · cases h

/-- The same for a number. -/
def Drawn.shows (d : Drawn) (w : Piece) : Bool := d.m.reads (fun _ => false) && d.is w

theorem Drawn.shows_spec {d : Drawn} {w : Piece} (pos : ∀ xs, 0 ≤ w.denote xs) (h : d.shows w = true) (xs : List ℝ) : Integrable (fun y => w.denote (y :: xs)) ∧ ∫ y, w.denote (y :: xs) = d.m.denote [] := by
  obtain ⟨c, h⟩ := Bool.and_eq_true_iff.1 h
  rw [← Term.reads_value (ok := fun _ => false) (us := xs) (fun _ h => by cases h) d.m c]; exact is_spec pos h xs

/-- A power of the absolute value of a draw times its weight. -/
def powered (d : ℕ) (w : Piece) : Piece := .mul (.term (if d % 2 = 0 then .pow (.atom 0) d else .pow (.fn .abs (.atom 0)) d)) w

theorem powered_value (d : ℕ) (w : Piece) (y : ℝ) (xs : List ℝ) : (powered d w).denote (y :: xs) = |y| ^ d * w.denote (y :: xs) := by
  show Term.denote (y :: xs) (if d % 2 = 0 then _ else _) * _ = _
  split_ifs with e
  · show y ^ d * _ = _; rw [(Nat.even_iff.2 e).pow_abs]
  · rfl

/-- The integral with a power of the extent. -/
theorem draw_extent {w : Piece} (pos : ∀ xs, 0 ≤ w.denote xs) {d a b : ℕ} {m q : List ℝ → ℝ} (hm : ∀ xs, Integrable (fun y => w.denote (y :: xs)) ∧ ∫ y, w.denote (y :: xs) = m xs)
    (hq : ∀ xs, Integrable (fun y => |y| ^ d * w.denote (y :: xs)) ∧ ∫ y, |y| ^ d * w.denote (y :: xs) = q xs) (gm : Grows m a) (gq : Grows q b) :
    ∃ K, 0 ≤ K ∧ ∀ xs, Integrable (fun y => w.denote (y :: xs) * extent (y :: xs) ^ d) ∧ ∫ y, w.denote (y :: xs) * extent (y :: xs) ^ d ≤ K * extent xs ^ max (d + a) b := by
  obtain ⟨A, hA, cm⟩ := gm.mono (n := max (d + a) b - d) (by omega)
  obtain ⟨B, hB, cq⟩ := gq.mono (le_max_right (d + a) b)
  have measurable : ∀ xs, Measurable fun y => w.denote (y :: xs) * extent (y :: xs) ^ d := fun xs => by
    refine (piece_measurable (ρ := fun y : ℝ => y :: xs) (fun i => ?_) w).mul ?_
    · cases i with
      | zero => exact measurable_id
      | succ i => exact measurable_const
    · simp_rw [extent_cons]; exact (measurable_const.add continuous_abs.measurable).pow_const d
  refine ⟨2 ^ (d - 1) * (A + B), by positivity, fun xs => ?_⟩
  obtain ⟨im, vm⟩ := hm xs
  obtain ⟨iq, vq⟩ := hq xs
  have E := one_le_extent xs
  have i : Integrable fun y => 2 ^ (d - 1) * (extent xs ^ d * w.denote (y :: xs) + |y| ^ d * w.denote (y :: xs)) := ((im.const_mul _).add iq).const_mul _
  have l : ∀ y, w.denote (y :: xs) * extent (y :: xs) ^ d ≤ 2 ^ (d - 1) * (extent xs ^ d * w.denote (y :: xs) + |y| ^ d * w.denote (y :: xs)) := fun y => by
    have p := pos (y :: xs)
    have := mul_le_mul_of_nonneg_left (add_pow_le (extent_pos xs).le (abs_nonneg y) d) p
    rw [extent_cons]; linarith
  have n : ∀ y, 0 ≤ w.denote (y :: xs) * extent (y :: xs) ^ d := fun y => mul_nonneg (pos _) (pow_nonneg (extent_pos _).le _)
  have j : Integrable fun y => w.denote (y :: xs) * extent (y :: xs) ^ d := i.mono' (measurable xs).aestronglyMeasurable (.of_forall fun y => by rw [Real.norm_of_nonneg (n y)]; exact l y)
  refine ⟨j, (integral_mono j i l).trans ?_⟩
  rw [integral_const_mul, integral_add (im.const_mul _) iq, integral_const_mul, vm, vq, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [add_mul]
  refine add_le_add ?_ ((le_abs_self _).trans (cq xs))
  have e : extent xs ^ max (d + a) b = extent xs ^ d * extent xs ^ (max (d + a) b - d) := by rw [← pow_add]; congr 1; omega
  rw [e, mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (cm xs)) (by positivity)

/-! Tests. -/

/-- One, and also the absolute value of the first number of a result. -/
def slow (b : Bool) : Label → (ℕ → ℝ) → ℝ := fun _ x => if b then 1 + |x 0| else 1

theorem one_le_slow (b : Bool) (v : Label) (x : ℕ → ℝ) : 1 ≤ slow b v x := by
  cases b with
  | true => exact le_add_of_nonneg_right (abs_nonneg _)
  | false => exact le_rfl

/-- A test that is not larger than a multiple of this. -/
structure Slow (b : Bool) (f : Label → (ℕ → ℝ) → ℝ) : Prop where
  measurable (v : Label) : Measurable (f v)
  bounded : ∃ C, ∀ v x, |f v x| ≤ C * slow b v x

theorem _root_.QSym.Distribution.Cylinder.Mild.slow {f : Label → (ℕ → ℝ) → ℝ} (h : Mild f) : Slow false f := ⟨h.measurable, h.bounded.imp fun C hC v x => (hC v x).trans (mul_one C).ge⟩

theorem slow_slow (b : Bool) : Slow b (slow b) := by
  refine ⟨fun v => ?_, 1, fun v x => by rw [one_mul, abs_of_nonneg (zero_le_one.trans (one_le_slow b v x))]⟩
  cases b with
  | true => exact measurable_const.add (continuous_abs.measurable.comp (measurable_pi_apply 0))
  | false => exact measurable_const

theorem Slow.tame {b : Bool} {f : Label → (ℕ → ℝ) → ℝ} (h : Slow b f) : Tame f := by
  refine ⟨h.measurable, fun v R => ?_⟩
  obtain ⟨C, hC⟩ := h.bounded
  refine ⟨|C| * (1 + |R|), fun x hx => (hC v x).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (zero_le_one.trans (one_le_slow b v x))).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg C)))⟩
  cases b with
  | true => exact add_le_add le_rfl ((hx 0).trans (le_abs_self R))
  | false => exact le_add_of_nonneg_right (abs_nonneg R)

theorem slow_good {b : Bool} {f : Label → (ℕ → ℝ) → ℝ} (hf : Slow b f) {l : Leaf} (pos : ∀ vs, 0 ≤ weigh l.ws vs) {n : ℕ} {xs : List ℝ} (h : Good n (l.value (slow b)) xs) : Good n (l.value f) xs := by
  obtain ⟨C, hC⟩ := hf.bounded
  refine (Integrable.const_mul h C).mono' (leaf_measurable hf.tame l n xs).aestronglyMeasurable (.of_forall fun v => ?_)
  show |weigh l.ws _ * f l.v _| ≤ C * (weigh l.ws _ * slow b l.v _)
  rw [abs_mul, abs_of_nonneg (pos _), mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hC _ _) (pos _)

/-- A power of the outer draws like which the integrals of such tests grow. The evidence for the draws, the innermost first, is used up. -/
def _root_.QSym.Distribution.Cylinder.Program.grows (b : Bool) : Program → List Drawn → Option (ℕ × List Drawn)
  | .point _ rs, Ds => if b then (match rs with
      | [] => some 0
      | r :: _ => r.growth).map (·, Ds) else some (0, Ds)
  | .void, Ds => some (0, Ds)
  | .scale w e, Ds => (e.grows b Ds).bind fun x => w.growth.map fun n => (n + x.1, x.2)
  | .choose _ p q, Ds | .add p q, Ds => (p.grows b Ds).bind fun x => (q.grows b x.2).map fun y => (max x.1 y.1, y.2)
  | .draw w e, Ds => (e.grows b Ds).bind fun x => match x with
    | (0, M :: Ds) => if M.is w then M.m.growth.map (·, Ds) else none
    | (d + 1, M :: Q :: Ds) => if M.is w && Q.is (powered (d + 1) w) then M.m.growth.bind fun m => Q.m.growth.map fun q => (max (d + 1 + m) q, Ds) else none
    | _ => none

/-- The integrals of the tests grow like this power. -/
def Tests (b : Bool) (e : Program) (d : ℕ) : Prop := (∀ {f : Label → (ℕ → ℝ) → ℝ}, Slow b f → e.Fine f) ∧
  ∃ K, 0 ≤ K ∧ ∀ xs, ∀ l ∈ e.leaves, Good l.k (l.value (slow b)) xs ∧ over l.k (l.value (slow b)) xs ≤ K * extent xs ^ d

theorem draw_tests {b : Bool} {w : Piece} {e : Program} {d n : ℕ} (pos : ∀ xs, 0 ≤ w.denote xs) (p : e.Positive) (h : Tests b e d) {L : ℝ} (hL : 0 ≤ L)
    (k : ∀ xs, Integrable (fun y => w.denote (y :: xs) * extent (y :: xs) ^ d) ∧ ∫ y, w.denote (y :: xs) * extent (y :: xs) ^ d ≤ L * extent xs ^ n) : Tests b (.draw w e) n := by
  obtain ⟨F, K, hK, g⟩ := h
  have nonneg : ∀ l ∈ e.leaves, ∀ vs, 0 ≤ l.value (slow b) vs := fun l hl vs => mul_nonneg (weigh_nonneg p l hl vs) (zero_le_one.trans (one_le_slow b _ _))
  have whole : ∀ xs, ∀ l ∈ e.leaves, Good (l.k + 1) ((l.times w).value (slow b)) xs := fun xs l hl => by
    have weights : ∀ vs, 0 ≤ weigh (l.times w).ws vs := fun vs => mul_nonneg (pos _) (weigh_nonneg p l hl vs)
    refine unpeel (leaf_measurable (slow_slow b).tame (l.times w) (l.k + 1) xs) (fun vs => mul_nonneg (weights vs) (zero_le_one.trans (one_le_slow b _ _))) (fun y => ?_) ?_
    · show Integrable (fun v : Fin l.k → ℝ => (l.times w).value (slow b) (List.ofFn v ++ y :: xs)) volume
      simp_rw [times_value]; exact (g (y :: xs) l hl).1.const_mul _
    · refine ((k xs).1.mul_const K).mono' (over_measurable (leaf_measurable (slow_slow b).tame (l.times w) (l.k + 1) xs)).aestronglyMeasurable (.of_forall fun y => ?_)
      have n : 0 ≤ over l.k (l.value (slow b)) (y :: xs) := integral_nonneg fun v => nonneg l hl _
      rw [over_times, Real.norm_of_nonneg (mul_nonneg (pos _) n), mul_assoc, mul_comm (extent _ ^ d)]
      exact mul_le_mul_of_nonneg_left (g (y :: xs) l hl).2 (pos _)
  refine ⟨fun hf => ⟨F hf, fun xs l hl => slow_good (l := l.times w) hf (fun vs => mul_nonneg (pos _) (weigh_nonneg p l hl vs)) (whole xs l hl)⟩, L * K, mul_nonneg hL hK, fun xs l hl => ?_⟩
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl
  refine ⟨whole xs m hm, ?_⟩
  show over (m.k + 1) ((m.times w).value (slow b)) xs ≤ _
  obtain ⟨-, i, s⟩ := peel (whole xs m hm)
  rw [s]
  refine (integral_mono i ((k xs).1.mul_const K) fun y => ?_).trans ?_
  · dsimp only
    rw [over_times, mul_assoc, mul_comm (extent _ ^ d)]
    exact mul_le_mul_of_nonneg_left (g (y :: xs) m hm).2 (pos _)
  · rw [integral_mul_const, mul_right_comm]; exact mul_le_mul_of_nonneg_right (k xs).2 hK

theorem scaled_tests {b : Bool} {e : Program} {d : ℕ} (p : e.Positive) {K : ℝ} (k : ∀ xs, ∀ l ∈ e.leaves, Good l.k (l.value (slow b)) xs ∧ over l.k (l.value (slow b)) xs ≤ K * extent xs ^ d)
    {w : Piece} {C : ℝ} {n : ℕ} (hw : ∀ xs, |w.denote xs| ≤ C * extent xs ^ n) (xs : List ℝ) : ∀ l ∈ e.leaves,
    Good (l.times w).k ((l.times w).value (slow b)) xs ∧ over (l.times w).k ((l.times w).value (slow b)) xs ≤ C * K * extent xs ^ (n + d) := fun l hl => by
  obtain ⟨g, u⟩ := k xs l hl
  refine ⟨?_, ?_⟩
  · show Integrable (fun v : Fin l.k → ℝ => (l.times w).value (slow b) (List.ofFn v ++ xs)) volume
    simp_rw [times_value]; exact g.const_mul _
  · show over l.k ((l.times w).value (slow b)) xs ≤ _
    rw [over_times, pow_add, mul_mul_mul_comm]
    exact mul_le_mul ((le_abs_self _).trans (hw xs)) u (integral_nonneg fun v => mul_nonneg (weigh_nonneg p l hl _) (zero_le_one.trans (one_le_slow b _ _))) ((abs_nonneg _).trans (hw xs))

theorem grows_spec {b : Bool} : ∀ {e : Program} {Ds Es : List Drawn} {d : ℕ}, e.Positive → e.grows b Ds = some (d, Es) → Tests b e d := by
  have more : ∀ {K L : ℝ} {m n : ℕ} (xs : List ℝ), K ≤ L → 0 ≤ L → m ≤ n → K * extent xs ^ m ≤ L * extent xs ^ n := fun xs h h0 l =>
    mul_le_mul h (pow_le_pow_right₀ (one_le_extent xs) l) (pow_nonneg (extent_pos xs).le _) h0
  have when_one : ∀ (c : Cond) (xs : List ℝ), |(when c).denote xs| ≤ 1 * extent xs ^ 0 := fun c xs => by
    show |if c.holds xs = true then (1 : ℝ) else 0| ≤ _
    split <;> simp
  intro e
  induction e with
  | point v rs =>
    intro Ds Es d _ h
    refine ⟨fun _ => trivial, ?_⟩
    have here : ∀ {n : ℕ}, Grows (fun xs => slow b v (numbers rs xs)) n → ∃ K, 0 ≤ K ∧ ∀ xs, ∀ l ∈ (Program.point v rs).leaves, Good l.k (l.value (slow b)) xs ∧ over l.k (l.value (slow b)) xs ≤ K * extent xs ^ n :=
      fun g => g.imp fun K hK => ⟨hK.1, fun xs l hl => by
        rw [List.mem_singleton.1 hl]
        refine ⟨good_zero _ _, ?_⟩
        rw [over_zero]
        show 1 * slow b v (numbers rs xs) ≤ _
        rw [one_mul]; exact (le_abs_self _).trans (hK.2 xs)⟩
    unfold Program.grows at h
    cases b with
    | false => cases h; exact here (.bounded (C := 1) fun xs => by simp [slow])
    | true =>
      obtain ⟨n, hn, h⟩ := Option.map_eq_some_iff.1 h
      cases h
      have r : Grows (fun xs => numbers rs xs 0) d := by
        cases rs with
        | nil => cases hn; exact .bounded (C := 0) fun xs => by simp [numbers, Term.denote]
        | cons r rs => exact growth_spec r hn
      obtain ⟨C, hC, c⟩ := r
      exact here ⟨1 + C, add_nonneg zero_le_one hC, fun xs => by
        show |1 + (|numbers rs xs 0|)| ≤ _
        rw [abs_of_nonneg (by positivity), add_mul, one_mul]
        exact add_le_add (one_le_pow₀ (one_le_extent xs)) (c xs)⟩
  | void => exact fun _ h => ⟨fun _ => trivial, 0, le_rfl, fun _ _ hl => absurd hl List.not_mem_nil⟩
  | scale w e ih =>
    intro Ds Es d p h
    obtain ⟨⟨m, Us⟩, he, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨n, hn, h⟩ := Option.map_eq_some_iff.1 h
    cases h
    obtain ⟨F, K, hK, k⟩ := ih p.2 he
    obtain ⟨C, hC, c⟩ := piece_growth hn
    refine ⟨fun hf => F hf, C * K, mul_nonneg hC hK, fun xs l hl => ?_⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl
    exact scaled_tests p.2 k c xs m hm
  | choose c a a' iha ihb =>
    intro Ds Es d p h
    obtain ⟨⟨m, Us⟩, ha, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨n, Vs⟩, hb, h⟩ := Option.map_eq_some_iff.1 h
    cases h
    obtain ⟨Fa, K, hK, ka⟩ := iha p.1 ha
    obtain ⟨Fb, L, hL, kb⟩ := ihb p.2 hb
    refine ⟨fun hf => ⟨Fa hf, Fb hf⟩, max K L, hK.trans (le_max_left _ _), fun xs l hl => ?_⟩
    rcases List.mem_append.1 hl with hl | hl <;> obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hl
    · obtain ⟨g, s⟩ := scaled_tests p.1 ka (when_one c) xs u hu
      rw [one_mul, Nat.zero_add] at s
      exact ⟨g, s.trans (more xs (le_max_left _ _) (hK.trans (le_max_left _ _)) (le_max_left _ _))⟩
    · obtain ⟨g, s⟩ := scaled_tests p.2 kb (when_one (.not c)) xs u hu
      rw [one_mul, Nat.zero_add] at s
      exact ⟨g, s.trans (more xs (le_max_right _ _) (hK.trans (le_max_left _ _)) (le_max_right _ _))⟩
  | add a a' iha ihb =>
    intro Ds Es d p h
    obtain ⟨⟨m, Us⟩, ha, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨n, Vs⟩, hb, h⟩ := Option.map_eq_some_iff.1 h
    cases h
    obtain ⟨Fa, K, hK, ka⟩ := iha p.1 ha
    obtain ⟨Fb, L, hL, kb⟩ := ihb p.2 hb
    refine ⟨fun hf => ⟨Fa hf, Fb hf⟩, max K L, hK.trans (le_max_left _ _), fun xs l hl => ?_⟩
    rcases List.mem_append.1 hl with hl | hl
    · exact ⟨(ka xs l hl).1, (ka xs l hl).2.trans (more xs (le_max_left _ _) (hK.trans (le_max_left _ _)) (le_max_left _ _))⟩
    · exact ⟨(kb xs l hl).1, (kb xs l hl).2.trans (more xs (le_max_right _ _) (hK.trans (le_max_left _ _)) (le_max_right _ _))⟩
  | draw w e ih =>
    intro Ds Es d p h
    obtain ⟨⟨m, Us⟩, he, h⟩ := Option.bind_eq_some_iff.1 h
    have t := ih p.2 he
    split at h
    · rename_i M Vs hx
      cases hx
      split_ifs at h with c
      obtain ⟨n, hn, h⟩ := Option.map_eq_some_iff.1 h
      cases h
      have mass := Drawn.is_spec p.1 c
      obtain ⟨L, hL, k⟩ := draw_extent p.1 (d := 0) (q := M.m.denote) mass (fun xs => by simpa only [pow_zero, one_mul] using mass xs) (growth_spec _ hn) (growth_spec _ hn)
      rw [Nat.zero_add, max_self] at k
      exact draw_tests p.1 p.2 t hL k
    · rename_i d M Q Vs hx
      cases hx
      split_ifs at h with c
      obtain ⟨n, hn, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨q, hq, h⟩ := Option.map_eq_some_iff.1 h
      cases h
      obtain ⟨c, c'⟩ := Bool.and_eq_true_iff.1 c
      have second := Drawn.is_spec (w := powered (d + 1) w) (fun xs => mul_nonneg (by
        show 0 ≤ Term.denote xs (if (d + 1) % 2 = 0 then _ else _)
        split_ifs with e
        · exact (Nat.even_iff.2 e).pow_nonneg _
        · exact pow_nonneg (abs_nonneg _) _) (p.1 xs)) c'
      simp only [powered_value] at second
      obtain ⟨L, hL, k⟩ := draw_extent p.1 (Drawn.is_spec p.1 c) second (growth_spec _ hn) (growth_spec _ hq)
      exact draw_tests p.1 p.2 t hL k
    · cases h
#qsym_check_axioms grows_spec

/-- All integrals of the tests exist: the draws are bounded by the ones before them, or there is evidence for their moments. -/
def exist (b : Bool) (e : Program) : Option (List Drawn) → Bool
  | none => e.compact
  | some Ds => (e.grows b Ds).isSome

theorem exist_spec {b : Bool} {e : Program} (p : e.Positive) {f : Label → (ℕ → ℝ) → ℝ} (hf : Slow b f) : ∀ {Es : Option (List Drawn)}, exist b e Es = true → e.Fine f ∧ ∀ l ∈ e.leaves, Good l.k (l.value f) []
  | none, h => ⟨Program.fine hf.tame e h, Program.good hf.tame h []⟩
  | some _, h => by
    obtain ⟨t, _, _, g⟩ := grows_spec p (Option.isSome_iff_exists.1 h).choose_spec
    exact ⟨t hf, fun l hl => slow_good hf (weigh_nonneg p l hl) (g [] l hl).1⟩

end QSym.Distribution.Cells
