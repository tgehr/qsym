import QSym.CylinderData
import QSym.MissingValue
import QSym.NullRows
import QSym.SweepData
import QSym.DistributionWeightObservation
import QSym.ConstantKernel

/-! Two programs of this kind have the same law if their integrals agree for
all numbers that they return. The draws of a result are written in other
coordinates, of which these numbers are the first ones, and the integrals over
the others are polynomials on finitely many cells. So a report compares a
program with the law that is shown, which is such a program, too. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace QSym.Distribution.Cylinder
open MeasureTheory Set
open AlgebraCertificate (Monomial)
open RealTerm
variable [Values]

/-! Two programs that have the same law. -/

/-- A leaf in coordinates `s`, of which the outer ones are the numbers of its
result, with a coefficient. -/
structure Slot where
  l : Leaf
  s : List Poly
  c : ℚ

namespace Slot
def factors (x : Slot) (us : List ℝ) : ℝ := weigh x.l.ws (place x.s x.l.k us)
def value (f : Label → (ℕ → ℝ) → ℝ) (x : Slot) (us : List ℝ) : ℝ := x.l.value f (place x.s x.l.k us)
end Slot

/-- What the leaves add up to where the numbers of the result are on a cylinder. -/
def balance (m : ℕ) (K : List Range) : List Slot → List (Tree Poly) → Option Poly
  | [], [] => some []
  | x :: xs, T :: Ts => (worth (placed x.s) x.l.ws T (x.l.k - m) K none).bind fun p => (balance m K xs Ts).bind fun q => strictly (RealTerm.add (scaled [] x.c p) q)
  | _, _ => none

/-- The cells of these numbers, with the integrals over the other draws on each. -/
inductive Grid (π : Type) where
  | cell (ts : List (Tree π))
  | cut (h : π) (G rest : Grid π)
  | last (G : Grid π)

def Grid.map {π σ : Type} (f : π → σ) : Grid π → Grid σ
  | cell ts => cell (ts.map (Tree.map f))
  | cut h G rest => cut (f h) (G.map f) (rest.map f)
  | last G => last (G.map f)

/-- All of the integrals add up to zero on every cell. -/
def Grid.balanced (xs : List Slot) (M : ℕ) : Grid Poly → ℕ → List Range → Option Poly → Bool
  | cell ts, 0, K, none => nothing (balance M K xs ts)
  | cut h G rest, m + 1, K, lo => (match lo with
      | some l => positive K (RealTerm.add h (scaled [] (-1) l))
      | none => true) && G.balanced xs M m ((lo, some h) :: K) none && rest.balanced xs M (m + 1) K (some h)
  | last G, m + 1, K, lo => G.balanced xs M m ((lo, none) :: K) none
  | _, _, _, _ => false

/-- Without the first `n` variables. -/
def lowerBy : ℕ → Poly → Option Poly
  | 0, p => some p
  | n + 1, p => (lower p).bind (lowerBy n)

theorem lowerBy_value (zs : List ℝ) : ∀ {n : ℕ} {p q : Poly}, lowerBy n p = some q → ∀ u : Fin n → ℝ, eval (List.ofFn u ++ zs) p = eval zs q
  | 0, _, _, h, _ => by cases h; simp
  | n + 1, p, _, h, u => by
    obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.1 h
    rw [List.ofFn_succ, List.cons_append, lower_value _ _ hr, lowerBy_value zs h]

/-- The numbers of a result are these polynomials in the outer coordinates. -/
def shows (s : ℕ → Poly) (n : ℕ) : List Term → List Poly → Bool
  | [], [] => true
  | t :: ts, r :: rs => decide ((termOver s t).bind (lowerBy n) = some r) && shows s n ts rs
  | _, _ => false

theorem shows_value {s : ℕ → Poly} {n : ℕ} {zs vs : List ℝ} (u : Fin n → ℝ) (hs : ∀ i, atomAt vs i = eval (List.ofFn u ++ zs) (s i)) :
    ∀ {ts : List Term} {rs : List Poly}, shows s n ts rs = true → numbers ts vs = fun i => eval zs (rs.getD i [])
  | [], [], _ => by funext i; simp [numbers, Term.denote, eval, RealTerm.value]
  | t :: ts, r :: rs, h => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨p, hp, hq⟩ := Option.bind_eq_some_iff.1 (of_decide_eq_true h1)
    funext i
    cases i with
    | zero => exact (termOver_value hs hp).trans (lowerBy_value zs hq u)
    | succ i => exact congrFun (shows_value u hs h2) i
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

def Slot.fits (v : Label) (M : ℕ) (R : List Poly) (x : Slot) : Bool :=
  decide (x.l.v = v) && decide (M ≤ x.l.k) && decide (x.s.length = x.l.k) && shows (placed x.s) (x.l.k - M) x.l.rs R

section
variable {f : Label → (ℕ → ℝ) → ℝ} {v : Label} {M : ℕ} {R : List Poly}

private theorem sum_integral {ι : Type} (c : ι → ℝ) (φ : ι → ℝ → ℝ) (A : Set ℝ) : ∀ xs : List ι, (∀ x ∈ xs, Integrable (φ x)) →
    IntegrableOn (fun y => (xs.map fun x => c x * φ x y).sum) A ∧ ∫ y in A, (xs.map fun x => c x * φ x y).sum = (xs.map fun x => c x * ∫ y in A, φ x y).sum
  | [], _ => by simp
  | x :: xs, h => by
    obtain ⟨i, e⟩ := sum_integral c φ A xs fun z hz => h z (List.mem_cons_of_mem _ hz)
    have j := ((h x List.mem_cons_self).integrableOn (s := A)).const_mul (c x)
    simp only [List.map_cons, List.sum_cons]
    exact ⟨j.add i, (integral_add j i).trans (congrArg₂ (· + ·) (integral_const_mul _ _) e)⟩

/-- The integrals on a part of the range add up to zero. -/
private theorem part_zero (xs : List Slot) {m : ℕ} {zs : List ℝ} {A : Set ℝ} (hA : MeasurableSet A)
    (good : ∀ x ∈ xs, Integrable fun y => over (x.l.k - M + m) (x.value f) (y :: zs))
    (z : ∀ᵐ y, y ∈ A → (xs.map fun x => (x.c : ℝ) * over (x.l.k - M + m) (x.value f) (y :: zs)).sum = 0) :
    (xs.map fun x => (x.c : ℝ) * ∫ y in A, over (x.l.k - M + m) (x.value f) (y :: zs)).sum = 0 := by
  rw [← (sum_integral (fun x : Slot => (x.c : ℝ)) (fun x y => over (x.l.k - M + m) (x.value f) (y :: zs)) A xs good).2, setIntegral_congr_ae hA z, integral_zero]

private theorem balance_value {zs : List ℝ} {K : List Range} (hi : Inside K zs) : ∀ {xs : List Slot} {ts : List (Tree Poly)} {p : Poly}, balance M K xs ts = some p →
    (∀ x ∈ xs, x.fits v M R = true) → (∀ x ∈ xs, Good (x.l.k - M) x.factors zs) →
    (xs.map fun x => (x.c : ℝ) * over (x.l.k - M) (x.value f) zs).sum = f v (fun i => eval zs (R.getD i [])) * eval zs p
  | [], [], _, h, _, _ => by cases h; simp [eval, RealTerm.value]
  | x :: xs, T :: Ts, _, h, hf, good => by
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.1 h
    cases strictly_some h
    have ih := balance_value hi hq (fun y hy => hf y (List.mem_cons_of_mem _ hy)) fun y hy => good y (List.mem_cons_of_mem _ hy)
    have fit := hf x List.mem_cons_self
    simp only [Slot.fits, Bool.and_eq_true, decide_eq_true_eq] at fit
    obtain ⟨⟨⟨hv, -⟩, len⟩, hr⟩ := fit
    have at_ (us : List ℝ) (i : ℕ) : atomAt (place x.s x.l.k us) i = eval us (placed x.s i) := by rw [← len]; exact placed_value x.s us i
    have w : over (x.l.k - M) x.factors zs = eval zs p :=
      worth_value (g := x.factors) (fun hi e => weighOver_value (at_ _) (sign_decides hi) e) T hp hi (good x List.mem_cons_self)
    have e : over (x.l.k - M) (x.value f) zs = f v (fun i => eval zs (R.getD i [])) * eval zs p := by
      rw [← w]
      unfold over
      rw [← integral_const_mul]
      refine congrArg (integral volume) (funext fun u => ?_)
      show weigh _ _ * f _ (numbers _ _) = _ * weigh _ _
      rw [shows_value u (at_ _) hr, hv, mul_comm]
    rw [List.map_cons, List.sum_cons, ih, e]
    show _ = _ * RealTerm.value _ (RealTerm.add _ q)
    rw [RealTerm.add_value, RealTerm.scaled_value]; simp only [monomialValue]; ring
  | [], _ :: _, _, h, _, _ => by cases h
  | _ :: _, [], _, h, _, _ => by cases h

/-- What the balance says of the integrals over `m` more numbers. -/
private def Zero (f : Label → (ℕ → ℝ) → ℝ) (M : ℕ) (xs : List Slot) (m : ℕ) (zs : List ℝ) : Option Poly → Prop
  | none => (xs.map fun x => (x.c : ℝ) * over (x.l.k - M + m) (x.value f) zs).sum = 0
  | some l => ∃ m', m = m' + 1 ∧ (xs.map fun x => (x.c : ℝ) * ∫ y in Ioi (eval zs l), over (x.l.k - M + m') (x.value f) (y :: zs)).sum = 0

private theorem good_near {zs : List ℝ} {m : ℕ} : ∀ {xs : List Slot}, (∀ x ∈ xs, Good (x.l.k - M + (m + 1)) x.factors zs ∧ Good (x.l.k - M + (m + 1)) (x.value f) zs) →
    ∀ᵐ y, ∀ x ∈ xs, Good (x.l.k - M + m) x.factors (y :: zs) ∧ Good (x.l.k - M + m) (x.value f) (y :: zs)
  | [], _ => Filter.Eventually.of_forall fun _ _ h => by cases h
  | x :: xs, h => by
    filter_upwards [(peel (h x List.mem_cons_self).1).1, (peel (h x List.mem_cons_self).2).1, good_near fun z hz => h z (List.mem_cons_of_mem _ hz)] with y a b c
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact ⟨a, b⟩
    · exact c z hz

private theorem last_out {x : Slot} {zs : List ℝ} {m : ℕ} (h : Good (x.l.k - M + (m + 1)) (x.value f) zs) :
    over (x.l.k - M + (m + 1)) (x.value f) zs = ∫ y, over (x.l.k - M + m) (x.value f) (y :: zs) := (peel h).2.2

private theorem balanced_zero {xs : List Slot} (hf : ∀ x ∈ xs, x.fits v M R = true) : ∀ (G : Grid Poly) {m : ℕ} {K : List Range} {lo : Option Poly} {zs : List ℝ},
    G.balanced xs M m K lo = true → Inside K zs → (∀ x ∈ xs, Good (x.l.k - M + m) x.factors zs ∧ Good (x.l.k - M + m) (x.value f) zs) → Zero f M xs m zs lo
  | .cell ts, 0, K, none, zs, h, hi, good => by
    show (xs.map fun x => (x.c : ℝ) * over (x.l.k - M + 0) (x.value f) zs).sum = 0
    simp only [Nat.add_zero] at good ⊢
    rw [balance_value hi (nothing_iff h) hf fun x hx => (good x hx).1]; exact mul_zero _
  | .cut h' G rest, m + 1, K, lo, zs, h, hi, good => by
    simp only [Grid.balanced, Bool.and_eq_true] at h
    obtain ⟨⟨hl, h1⟩, h2⟩ := h
    have near := good_near good
    have all : ∀ x ∈ xs, Integrable fun y => over (x.l.k - M + m) (x.value f) (y :: zs) := fun x hx => (peel (good x hx).2).2.1
    obtain ⟨m', hm, behind⟩ := balanced_zero hf rest h2 hi good
    cases hm
    -- On the first part, by the cells inside.
    have front : ∀ᵐ y, (∀ l, lo = some l → eval zs l < y) ∧ y < eval zs h' → (xs.map fun x => (x.c : ℝ) * over (x.l.k - M + m) (x.value f) (y :: zs)).sum = 0 := by
      filter_upwards [near] with y hy inside
      exact balanced_zero hf G h1 ⟨hi, (fun l e => inside.1 l e), (fun _ e => by cases e; exact inside.2)⟩ hy
    cases lo with
    | none =>
      show (xs.map fun x => (x.c : ℝ) * over (x.l.k - M + (m + 1)) (x.value f) zs).sum = 0
      have split : (xs.map fun x => (x.c : ℝ) * over (x.l.k - M + (m + 1)) (x.value f) zs) =
          xs.map fun x => (x.c : ℝ) * (∫ y in Iio (eval zs h'), over (x.l.k - M + m) (x.value f) (y :: zs)) + (x.c : ℝ) * ∫ y in Ioi (eval zs h'), over (x.l.k - M + m) (x.value f) (y :: zs) :=
        List.map_congr_left fun x hx => by
          rw [last_out (good x hx).2, ← integral_add_compl (measurableSet_Ioi (a := eval zs h')) (all x hx), compl_Ioi, integral_Iic_eq_integral_Iio]; ring
      rw [split, List.sum_map_add, behind, add_zero]
      exact part_zero xs measurableSet_Iio all (by filter_upwards [front] with y hy lt using hy ⟨(fun _ e => by cases e), lt⟩)
    | some l =>
      have less : eval zs l < eval zs h' := by
        have := positive_value hl hi
        have e : eval zs (RealTerm.add h' (scaled [] (-1) l)) = eval zs h' - eval zs l := by
          show RealTerm.value _ _ = _
          rw [RealTerm.add_value, RealTerm.scaled_value]; simp [monomialValue]; ring
        rw [e] at this; exact sub_pos.1 this
      refine ⟨m, rfl, ?_⟩
      have split : (xs.map fun x => (x.c : ℝ) * ∫ y in Ioi (eval zs l), over (x.l.k - M + m) (x.value f) (y :: zs)) =
          xs.map fun x => (x.c : ℝ) * (∫ y in Ioo (eval zs l) (eval zs h'), over (x.l.k - M + m) (x.value f) (y :: zs)) + (x.c : ℝ) * ∫ y in Ioi (eval zs h'), over (x.l.k - M + m) (x.value f) (y :: zs) :=
        List.map_congr_left fun x hx => by
          rw [← Ioc_union_Ioi_eq_Ioi less.le, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi (all x hx).integrableOn (all x hx).integrableOn, integral_Ioc_eq_integral_Ioo]; ring
      rw [split, List.sum_map_add, behind, add_zero]
      exact part_zero xs measurableSet_Ioo all (by filter_upwards [front] with y hy lt using hy ⟨(fun _ e => by cases e; exact lt.1), lt.2⟩)
  | .last G, m + 1, K, lo, zs, h, hi, good => by
    have near := good_near good
    have all : ∀ x ∈ xs, Integrable fun y => over (x.l.k - M + m) (x.value f) (y :: zs) := fun x hx => (peel (good x hx).2).2.1
    have front : ∀ᵐ y, (∀ l, lo = some l → eval zs l < y) → (xs.map fun x => (x.c : ℝ) * over (x.l.k - M + m) (x.value f) (y :: zs)).sum = 0 := by
      filter_upwards [near] with y hy inside
      exact balanced_zero hf G h ⟨hi, (fun l e => inside l e), (fun _ e => by cases e)⟩ hy
    cases lo with
    | none =>
      show (xs.map fun x => (x.c : ℝ) * over (x.l.k - M + (m + 1)) (x.value f) zs).sum = 0
      have whole : (xs.map fun x => (x.c : ℝ) * over (x.l.k - M + (m + 1)) (x.value f) zs) =
          xs.map fun x => (x.c : ℝ) * ∫ y in univ, over (x.l.k - M + m) (x.value f) (y :: zs) :=
        List.map_congr_left fun x hx => by rw [last_out (good x hx).2, setIntegral_univ]
      rw [whole]
      exact part_zero xs MeasurableSet.univ all (by filter_upwards [front] with y hy _ using hy (fun _ e => by cases e))
    | some l => exact ⟨m, rfl, part_zero xs measurableSet_Ioi all (by filter_upwards [front] with y hy lt using hy (fun _ e => by cases e; exact lt))⟩
  | .cell _, 0, _, some _, _, h, _, _ => by cases h
  | .cell _, _ + 1, _, _, _, h, _, _ => by cases h
  | .cut _ _ _, 0, _, _, _, h, _, _ => by cases h
  | .last _, 0, _, _, _, h, _, _ => by cases h

/-! The whole comparison. -/

/-- The leaves in the coordinates that a certificate names, each with the
number of a kind of results. -/
def slots (q : ℚ) : List Leaf → List (ℕ × List Poly) → Option (List (ℕ × Slot))
  | [], [] => some []
  | l :: ls, a :: as => (frame l.k a.2).bind fun d => strictRat (q * d) fun c => (slots q ls as).map ((a.1, ⟨l, a.2, c⟩) :: ·)
  | _, _ => none

/-- A kind of results: a label, and numbers that are polynomials in `m` numbers. -/
structure Kind (π : Type) where
  v : Label
  m : ℕ
  R : List π
  grid : Grid π

def Kind.map {π σ : Type} (f : π → σ) (g : Kind π) : Kind σ := ⟨g.v, g.m, g.R.map f, g.grid.map f⟩

def Kind.zero (g : Kind Poly) (xs : List Slot) : Bool := xs.all (Slot.fits g.v g.m g.R) && g.grid.balanced xs g.m g.m [] none

def kindOf (j : ℕ) (xs : List (ℕ × Slot)) : List Slot := (xs.filter fun x => x.1 == j).map Prod.snd

def kinds : ℕ → List (Kind Poly) → List (ℕ × Slot) → Bool
  | _, [], _ => true
  | j, g :: gs, xs => g.zero (kindOf j xs) && kinds (j + 1) gs xs

/-- The first program has `q⁻¹` times the law of the second one. -/
def agree (e e' : Program) (q : ℚ) (as as' : List (ℕ × List Poly)) (gs : List (Kind Poly)) : Bool :=
  match slots q e.leaves as, slots (-1) e'.leaves as' with
  | some xs, some ys => (xs ++ ys).all (fun x => decide (x.1 < gs.length)) && kinds 0 gs (xs ++ ys)
  | _, _ => false

private theorem slots_sum (hf : Tame f) {q : ℚ} {cs : List ℝ} : ∀ {ls : List Leaf} {as : List (ℕ × List Poly)} {xs : List (ℕ × Slot)}, slots q ls as = some xs →
    (∀ l ∈ ls, Good l.k (l.value f) cs) → (xs.map fun x => (x.2.c : ℝ) * over x.2.l.k (x.2.value f) cs).sum = q * total f ls cs
  | [], [], _, h, _ => by cases h; simp [total]
  | l :: ls, a :: as, _, h, good => by
    obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.1 h
    rw [strictRat_eq] at h
    obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    have ih := slots_sum hf hx fun m hm => good m (List.mem_cons_of_mem _ hm)
    have v := (frame_spec hd cs (value_measurable (front_measurable l.k cs) hf l) (good l List.mem_cons_self)).2
    rw [List.map_cons, List.sum_cons, ih]
    show ((q * d : ℚ) : ℝ) * over l.k (fun us => l.value f (place a.2 l.k us)) cs + _ = q * (over l.k (l.value f) cs + total f ls cs)
    rw [v]; push_cast; ring
  | [], _ :: _, _, h, _ => by cases h
  | _ :: _, [], _, h, _ => by cases h

private theorem slots_good (hf : Tame f) {q : ℚ} {cs : List ℝ} : ∀ {ls : List Leaf} {as : List (ℕ × List Poly)} {xs : List (ℕ × Slot)}, slots q ls as = some xs →
    (∀ l ∈ ls, Good l.k (l.value f) cs) → ∀ x ∈ xs, Good x.2.l.k (x.2.value f) cs
  | [], [], _, h, _ => by cases h; exact fun _ h => by cases h
  | l :: ls, a :: as, _, h, good => by
    obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.1 h
    rw [strictRat_eq] at h
    obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    intro x hm
    rcases List.mem_cons.1 hm with rfl | hm
    · exact (frame_spec hd cs (value_measurable (front_measurable l.k cs) hf l) (good l List.mem_cons_self)).1
    · exact slots_good hf hx (fun m hm => good m (List.mem_cons_of_mem _ hm)) x hm
  | [], _ :: _, _, h, _ => by cases h
  | _ :: _, [], _, h, _ => by cases h

/-- Sums that vanish for every kind. -/
private theorem kinds_sum (a : Slot → ℝ) : ∀ (n : ℕ) (xs : List (ℕ × Slot)), (∀ x ∈ xs, x.1 < n) → (∀ j < n, ((kindOf j xs).map a).sum = 0) → (xs.map fun x => a x.2).sum = 0 := by
  intro n xs hx hz
  have h : ∀ xs : List (ℕ × Slot), (∀ x ∈ xs, x.1 < n) → (xs.map fun x => a x.2).sum = ∑ j ∈ Finset.range n, ((kindOf j xs).map a).sum := by
    intro xs
    induction xs with
    | nil => intro _; simp [kindOf]
    | cons x xs ih =>
      intro hx
      have step (j : ℕ) : ((kindOf j (x :: xs)).map a).sum = (if j = x.1 then a x.2 else 0) + ((kindOf j xs).map a).sum := by
        unfold kindOf
        by_cases e : j = x.1
        · subst e; simp
        · have : (x.1 == j) = false := by simpa using fun h : x.1 = j => e h.symm
          simp [List.filter_cons, this, e]
      simp_rw [step]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range n), if_pos (Finset.mem_range.2 (hx x List.mem_cons_self)), ← ih fun y hy => hx y (List.mem_cons_of_mem _ hy)]
      rfl
  rw [h xs hx]
  exact Finset.sum_eq_zero fun j hj => hz j (Finset.mem_range.1 hj)

private theorem kinds_zero : ∀ {gs : List (Kind Poly)} {j : ℕ} {xs : List (ℕ × Slot)}, kinds j gs xs = true → ∀ i < gs.length, ∃ g : Kind Poly, g.zero (kindOf (j + i) xs) = true
  | g :: gs, j, xs, h, i, hi => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    cases i with
    | zero => exact ⟨g, h1⟩
    | succ i =>
      obtain ⟨g', h'⟩ := kinds_zero h2 i (Nat.lt_of_succ_lt_succ hi)
      exact ⟨g', by rwa [Nat.add_assoc, Nat.add_comm 1] at h'⟩

/-- The constant test. -/
theorem Tame.one : Tame fun _ _ => 1 := ⟨fun _ => measurable_const, fun _ _ => ⟨|1|, fun _ _ => le_rfl⟩⟩

private theorem Kind.sum_zero {g : Kind Poly} {xs : List Slot} {cs : List ℝ} (h : g.zero xs = true) (g1 : ∀ x ∈ xs, Good x.l.k (x.value fun _ _ => 1) cs) (g2 : ∀ x ∈ xs, Good x.l.k (x.value f) cs) :
    (xs.map fun x => (x.c : ℝ) * over x.l.k (x.value f) cs).sum = 0 := by
  obtain ⟨hf, hb⟩ := Bool.and_eq_true_iff.1 h
  have hf := List.all_eq_true.1 hf
  have size : ∀ x ∈ xs, x.l.k - g.m + g.m = x.l.k := fun x hx => by
    have fit := hf x hx
    simp only [Slot.fits, Bool.and_eq_true, decide_eq_true_eq] at fit
    exact Nat.sub_add_cancel fit.1.1.2
  have z := balanced_zero (f := f) hf g.grid hb (zs := cs) trivial fun x hx => by
    rw [size x hx]
    have e : x.factors = x.value fun _ _ => 1 := funext fun us => (mul_one _).symm
    rw [e]; exact ⟨g1 x hx, g2 x hx⟩
  refine Eq.trans (congrArg List.sum (List.map_congr_left fun x hx => ?_)) z
  rw [size x hx]

theorem agree_total {e e' : Program} {q : ℚ} {as as' : List (ℕ × List Poly)} {gs : List (Kind Poly)} (h : agree e e' q as as' gs = true) (c : e.compact = true) (c' : e'.compact = true)
    (hf : Tame f) (cs : List ℝ) : q * total f e.leaves cs = total f e'.leaves cs := by
  unfold agree at h
  split at h
  · rename_i xs ys hx hy
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    have bound : ∀ x ∈ xs ++ ys, x.1 < gs.length := fun x hx => of_decide_eq_true (List.all_eq_true.1 h1 x hx)
    have good {f : Label → (ℕ → ℝ) → ℝ} (hf : Tame f) : ∀ x ∈ xs ++ ys, Good x.2.l.k (x.2.value f) cs := fun x hm => (List.mem_append.1 hm).elim
      (slots_good hf hx (e.good hf c cs) x) (slots_good hf hy (e'.good hf c' cs) x)
    have z : ((xs ++ ys).map fun x => (x.2.c : ℝ) * over x.2.l.k (x.2.value f) cs).sum = 0 :=
      kinds_sum (fun x => (x.c : ℝ) * over x.l.k (x.value f) cs) gs.length _ bound fun j hj => by
        obtain ⟨g, hg⟩ := kinds_zero h2 j hj
        rw [Nat.zero_add] at hg
        have sub : ∀ x ∈ kindOf j (xs ++ ys), ∃ y ∈ xs ++ ys, y.2 = x := fun x hx => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
          exact ⟨y, List.mem_of_mem_filter hy, rfl⟩
        exact g.sum_zero hg (fun x hx => by obtain ⟨y, hy, rfl⟩ := sub x hx; exact good Tame.one y hy) fun x hx => by obtain ⟨y, hy, rfl⟩ := sub x hx; exact good hf y hy
    rw [List.map_append, List.sum_append, slots_sum hf hx (e.good hf c cs), slots_sum hf hy (e'.good hf c' cs)] at z
    push_cast at z; linarith
  · cases h
#qsym_check_axioms agree_total
end

/-! Sums over a program, for masses and means. -/

/-- The sum over the leaves whose labels are kept, of their weights or of the
number at a place of their results. -/
def amount (keep : Label → Bool) (i : Option ℕ) : List Leaf → List (Tree Poly) → Option Poly
  | [], [] => some []
  | l :: ls, T :: Ts => if keep l.v then
      (worth (placed []) (match i with
        | none => l.ws
        | some i => (0, .term (l.rs.getD i .zero)) :: l.ws) T l.k [] none).bind fun p => (amount keep i ls Ts).bind fun q => strictly (RealTerm.add p q)
      else amount keep i ls Ts
  | _, _ => none

/-- The test that this is the integral of. -/
def kept (keep : Label → Bool) (i : Option ℕ) (v : Label) (x : ℕ → ℝ) : ℝ := if keep v then (match i with
  | none => 1
  | some i => x i) else 0

theorem kept_tame (keep : Label → Bool) (i : Option ℕ) : Tame (kept keep i) where
  measurable v := by
    unfold kept
    split_ifs
    · cases i with
      | none => exact measurable_const
      | some i => exact measurable_pi_apply i
    · exact measurable_const
  bounded v R := by
    refine ⟨max 1 R, fun x hx => ?_⟩
    unfold kept
    split_ifs
    · cases i with
      | none => simp
      | some i => exact (hx i).trans (le_max_right _ _)
    · simp

theorem amount_value {keep : Label → Bool} {i : Option ℕ} {cs : List ℝ} : ∀ {ls : List Leaf} {Ts : List (Tree Poly)} {p : Poly}, amount keep i ls Ts = some p →
    (∀ l ∈ ls, Good l.k (l.value (kept keep i)) cs) → total (kept keep i) ls cs = eval cs p
  | [], [], _, h, _ => by cases h; rfl
  | l :: ls, T :: Ts, _, h, good => by
    unfold amount at h
    show over l.k (l.value (kept keep i)) cs + total _ ls cs = _
    have at_ (us : List ℝ) (i : ℕ) : atomAt us i = eval us (placed [] i) := by have := placed_value [] us i; simpa [place] using this
    split_ifs at h with hk
    · obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.1 h
      cases strictly_some h
      rw [amount_value hq fun m hm => good m (List.mem_cons_of_mem _ hm)]
      show _ = RealTerm.value _ (RealTerm.add p q)
      rw [RealTerm.add_value]
      refine congrArg (· + _) ?_
      cases i with
      | none =>
        have e : l.value (kept keep none) = weigh l.ws := funext fun us => by simp [Leaf.value, kept, hk]
        rw [e]
        exact worth_value (fun hi e => weighOver_value (at_ _) (sign_decides hi) e) T hp trivial (e ▸ good l List.mem_cons_self)
      | some i =>
        have e : l.value (kept keep (some i)) = weigh ((0, .term (l.rs.getD i .zero)) :: l.ws) := funext fun us => by
          simp [Leaf.value, kept, hk, weigh, numbers, Piece.denote, mul_comm]
        rw [e]
        exact worth_value (fun hi e => weighOver_value (at_ _) (sign_decides hi) e) T hp trivial (e ▸ good l List.mem_cons_self)
    · rw [amount_value h fun m hm => good m (List.mem_cons_of_mem _ hm)]
      have e : l.value (kept keep i) = fun _ => 0 := funext fun us => by simp [Leaf.value, kept, hk]
      rw [e]; simp [over]
  | [], _ :: _, _, h, _ => by cases h
  | _ :: _, [], _, h, _ => by cases h

end QSym.Distribution.Cylinder

/-! Values that are defined. -/

namespace QSym.Known
variable {α : Type}
theorem present {x : Option α} {a : α} (hx : x = some a) : Binding.definedValue x = some true := by subst hx; rfl
theorem present_number {c : α → ℝ} {x : Option α} {r : ℝ} (hx : Reads c x r) : Binding.definedValue x = some true := by obtain ⟨a, rfl, -⟩ := hx; rfl
theorem guard {g : Option Bool} {x : Option α} {a : α} (hg : g = some true) (hx : x = some a) : Binding.guardValue g x = some a := by subst hg; exact hx
theorem guard_number {c : α → ℝ} {g : Option Bool} {x : Option α} {r : ℝ} (hg : g = some true) (hx : Reads c x r) : Reads c (Binding.guardValue g x) r := by subst hg; exact hx
theorem mass_point {d : Option (Distribution.D α)} {a : α} (hd : d = some (.dirac a)) : Distribution.massValue d = some 1 := by subst hd; rfl
theorem mass_empty {d : Option (Distribution.D α)} (hd : d = some .zero) : Distribution.massValue d = some 0 := by
  subst hd; exact Distribution.mass_zeroValue.trans (congrArg some Int.cast_zero)
open RealTerm (Cond Piece Term Values) in
/-- Both cases of a condition that a number depends on. -/
theorem either [Values] {v : Option ℝ} {xs : List ℝ} {f g : Piece} (c : Cond) (h : c.holds xs = true → v = some (f.denote xs)) (h' : c.holds xs = false → v = some (g.denote xs)) :
    v = some ((Piece.add (.mask c f) (.mask (.not c) g)).denote xs) := by
  cases hc : c.holds xs with
  | true => rw [h hc]; simp [Piece.denote, Cond.holds, hc]
  | false => rw [h' hc]; simp [Piece.denote, Cond.holds, hc]
open RealTerm (Cond Piece Values) in
/-- A number where a condition holds is one that is masked by this. -/
theorem held [Values] {v : Option ℝ} {xs : List ℝ} {f : Piece} (c : Cond) (h : c.holds xs = true) (hv : v = some (f.denote xs)) : v = some ((Piece.mask c f).denote xs) :=
  hv.trans (congrArg some (if_pos h).symm)
open RealTerm (Cond Piece Values) in
theorem held_not [Values] {v : Option ℝ} {xs : List ℝ} {f : Piece} (c : Cond) (h : c.holds xs = false) (hv : v = some (f.denote xs)) : v = some ((Piece.mask (.not c) f).denote xs) :=
  held (.not c) (congrArg not h) hv
open RealTerm (Piece Term Values) in
/-- A number that is not negative is its absolute value. -/
theorem sized [Values] {v : Option ℝ} {xs : List ℝ} {t : Term} (h : 0 ≤ t.denote xs) (hv : v = some ((Piece.term t).denote xs)) :
    v = some ((Piece.term (.fn .abs t)).denote xs) :=
  hv.trans (congrArg some (abs_of_nonneg h).symm)
/-- An absolute value, by the sign of the number: as the data of a piece, or
in the case at hand. -/
theorem abs_pieces {x : Option ℝ} {a : ℝ} (hx : x = some a) :
    Value.abs x = some ((if decide (0 ≤ a) = true then a else 0) + (if (!decide (0 ≤ a)) = true then -a else 0)) := by
  subst hx
  refine congrArg some ?_
  by_cases h : 0 ≤ a
  · simp [h, abs_of_nonneg h]
  · simp [h, abs_of_neg (not_le.1 h)]
theorem abs_above {x : Option ℝ} {a : ℝ} (hx : x = some a) (h : decide (0 ≤ a) = true) : Value.abs x = some a := by
  subst hx; exact congrArg some (abs_of_nonneg (of_decide_eq_true h))
theorem abs_below {x : Option ℝ} {a : ℝ} (hx : x = some a) (h : decide (0 ≤ a) = false) : Value.abs x = some (-a) := by
  subst hx; exact congrArg some (abs_of_neg (not_le.1 (of_decide_eq_false h)))
theorem min_reads {x y : Option ℝ} {a b : ℝ} (hx : x = some a) (hy : y = some b) : Functions.minR.apply x y = some (min a b) := by
  subst hx hy; simp [Function2.apply, Functions.minR]
theorem max_reads {x y : Option ℝ} {a b : ℝ} (hx : x = some a) (hy : y = some b) : Functions.maxR.apply x y = some (max a b) := by
  subst hx hy; simp [Function2.apply, Functions.maxR]
/-- The lesser of two numbers by their order: as the data of a piece, or in the
case at hand. -/
theorem min_pieces {x y : Option ℝ} {a b : ℝ} (hx : x = some a) (hy : y = some b) :
    Functions.minR.apply x y = some ((if decide (a ≤ b) = true then a else 0) + (if (!decide (a ≤ b)) = true then b else 0)) := by
  rw [min_reads hx hy]
  by_cases h : a ≤ b
  · simp [h]
  · simp [h, (not_le.1 h).le]
theorem min_first {x y : Option ℝ} {a b : ℝ} (hx : x = some a) (hy : y = some b) (h : decide (a ≤ b) = true) : Functions.minR.apply x y = some a := by
  rw [min_reads hx hy, min_eq_left (of_decide_eq_true h)]
theorem min_second {x y : Option ℝ} {a b : ℝ} (hx : x = some a) (hy : y = some b) (h : decide (a ≤ b) = false) : Functions.minR.apply x y = some b := by
  rw [min_reads hx hy, min_eq_right (not_le.1 (of_decide_eq_false h)).le]
/-- And the greater one. -/
theorem max_pieces {x y : Option ℝ} {a b : ℝ} (hx : x = some a) (hy : y = some b) :
    Functions.maxR.apply x y = some ((if decide (a ≤ b) = true then b else 0) + (if (!decide (a ≤ b)) = true then a else 0)) := by
  rw [max_reads hx hy]
  by_cases h : a ≤ b
  · simp [h]
  · simp [h, (not_le.1 h).le]
theorem max_second {x y : Option ℝ} {a b : ℝ} (hx : x = some a) (hy : y = some b) (h : decide (a ≤ b) = true) : Functions.maxR.apply x y = some b := by
  rw [max_reads hx hy, max_eq_right (of_decide_eq_true h)]
theorem max_first {x y : Option ℝ} {a b : ℝ} (hx : x = some a) (hy : y = some b) (h : decide (a ≤ b) = false) : Functions.maxR.apply x y = some a := by
  rw [max_reads hx hy, max_eq_left (not_le.1 (of_decide_eq_false h)).le]
end QSym.Known

noncomputable section
namespace QSym.Distribution.Cylinder
open MeasureTheory Set
open AlgebraCertificate (Monomial)
open RealTerm
variable [Values]

/-! What a program evaluates to. -/

/-- A test of a law is this number. -/
def Obs {β : Type} (d : Option (D β)) (t : β → Option ℝ) (u : Option ℝ) : Prop := (d.bind fun a => integrate a t) = u

namespace Obs
variable {β γ : Type} {F : Label → (ℕ → ℝ) → ℝ} {xs : List ℝ} {t : β → Option ℝ}

theorem point {x : Option β} {a : β} {v : Label} {rs : List Term} (hx : x = some a) (ht : t a = some (F v (numbers rs xs))) :
    Obs (diracValue x) t ((Program.point v rs).test F xs) := by subst hx; exact ht
theorem void : Obs (zeroValue (α := β)) t (Program.void.test F xs) := rfl
theorem scale {w : Option ℝ} {d : Option (D β)} {W : Piece} {e : Program} (hw : w = some (W.denote xs)) (h : Obs d t (e.test F xs)) :
    Obs (scaleValue w d) t ((Program.scale W e).test F xs) := by
  subst hw
  exact (integrate_scaleValue _ _ _).trans (congrArg (Value.mul _) h)
theorem add {d d' : Option (D β)} {e e' : Program} (h : Obs d t (e.test F xs)) (h' : Obs d' t (e'.test F xs)) :
    Obs (addValue d d') t ((Program.add e e').test F xs) := (integrate_addValue _ _ _).trans (congrArg₂ Value.add h h')
theorem choose {p : Option Bool} {d d' : Option (D β)} {c : Cond} {e e' : Program} (hp : p = some (c.holds xs)) (h : c.holds xs = true → Obs d t (e.test F xs))
    (h' : c.holds xs = false → Obs d' t (e'.test F xs)) : Obs (Binding.conditionalValue p d d') t ((Program.choose c e e').test F xs) := by
  subst hp
  show ((if c.holds xs = true then d else d').bind _) = if c.holds xs = true then e.test F xs else e'.test F xs
  cases hc : c.holds xs with
  | true => exact h hc
  | false => exact h' hc
theorem draw {w : ℝ → Option ℝ} {t : ℝ → Option ℝ} {W : Piece} {e : Program} (hw : ∀ x, w x = some (W.denote (x :: xs))) (h : ∀ x, t x = e.test F (x :: xs)) :
    Obs (weightValue (some w) lebesgueValue) t ((Program.draw W e).test F xs) := by
  rw [Convolution.weight_law hw, funext h]; rfl
theorem bind {d : Option (D γ)} {k : γ → Option (D β)} {u : Option ℝ} (h : Obs d (fun a => (k a).bind fun e => integrate e t) u) : Obs (bindValue d (some k)) t u :=
  (MixtureObservation.bind_test d k t).trans h
theorem real {d : Option (D γ)} {k : γ → Option (D ℝ)} {t : ℝ → Option ℝ} {u : Option ℝ} (ht : ∀ x, ∃ y, t x = some y) (h : Obs (bindValue d (some k)) t u) :
    Obs (GraphFibre.realBindValue d (some k)) t u := by
  choose f hf using ht
  have e : t = fun x => some (f x) := funext hf
  subst e
  exact (GraphFibre.realBind_total d (some k) f).trans h
/-- The result of the whole program. -/
theorem last {α : Type} {make : Label → (ℕ → ℝ) → α} {t : α → Option ℝ} (ht : ∀ v x, t (make v x) = some (F v x)) {v : Label} {rs : List Term} {a : α}
    (ha : a = make v (numbers rs xs)) : t a = (Program.point v rs).test F xs := (congrArg t ha).trans (ht _ _)
theorem real_push {p : Option (ℝ → Option Bool)} {g : Option (ℝ → Option ℝ)} {t : ℝ → Option ℝ} {u : Option ℝ} (ht : ∀ x, ∃ y, t x = some y)
    (h : Obs (pushforwardOnValue p g) t u) : Obs (GraphFibre.realPushforwardOnValue p g) t u := by
  choose f hf using ht
  have e : t = fun x => some (f x) := funext hf
  subst e
  exact (GraphFibre.realPushforward_total p g f).trans h
/-- A point whose value the rest of the program reads. -/
theorem pass {x : Option β} {a : β} {u : Option ℝ} (hx : x = some a) (h : t a = u) : Obs (diracValue x) t u := by subst hx; exact h
/-- A law that is known to be a point, or empty. -/
theorem point_at {d : Option (D β)} {a : β} {u : Option ℝ} (hd : d = some (.dirac a)) (h : t a = u) : Obs d t u := by subst hd; exact h
theorem empty_at {d : Option (D β)} (hd : d = some .zero) : Obs d t (Program.void.test F xs) := by subst hd; rfl
theorem yes {p : Option Bool} {d d' : Option (D β)} {u : Option ℝ} (hp : p = some true) (h : Obs d t u) : Obs (Binding.conditionalValue p d d') t u := by subst hp; exact h
theorem no {p : Option Bool} {d d' : Option (D β)} {u : Option ℝ} (hp : p = some false) (h : Obs d' t u) : Obs (Binding.conditionalValue p d d') t u := by subst hp; exact h
theorem guard {g : Option Bool} {d : Option (D β)} {u : Option ℝ} (hg : g = some true) (h : Obs d t u) : Obs (Binding.guardValue g d) t u := by subst hg; exact h
theorem guarded {g : Option Bool} {d : Option (D β)} {c : Cond} {e : Program} (hg : g = some (c.holds xs)) (h : c.holds xs = true → Obs d t (e.test F xs)) :
    Obs (Binding.guardValue g d) t ((Program.choose c e .undefined).test F xs) := by
  subst hg
  cases hc : c.holds xs with
  | true => exact (h hc).trans (if_pos hc).symm
  | false => exact (if_neg (by rw [hc]; exact Bool.false_ne_true)).symm
/-- A law that has no value. -/
theorem missing {d : Option (D β)} (h : d = none) : Obs d t (Program.undefined.test F xs) := by subst h; rfl
/-- A draw with its predicate and the map of the results. -/
theorem push {p : ℝ → Option Bool} {g : ℝ → Option β} {c : Cond} {e : Program} (hp : ∀ x, p x = some (c.holds (x :: xs)))
    (h : ∀ x, Obs (diracValue (g x)) t (e.test F (x :: xs))) : Obs (pushforwardOnValue (some p) (some g)) t ((Program.draw (when c) e).test F xs) := by
  refine congrArg (partialIntegral MeasureTheory.volume) (funext fun x => ?_)
  have hw : Value.mask (p x) (some 1) = some ((when c).denote (x :: xs)) := by
    rw [hp x]; cases hc : c.holds (x :: xs) <;> simp [Value.mask, when, Piece.denote, hc, Term.denote]
  show Value.mul (Value.mask (p x) (some 1)) ((g x).bind t) = _
  rw [hw, ← h x]
  cases g x <;> rfl
/-- A weight that reads the values of a law. -/
theorem weight {w : β → Option ℝ} {d : Option (D β)} {u : Option ℝ} (h : Obs d (fun a => Value.mul (w a) (t a)) u) : Obs (weightValue (some w) d) t u := by
  cases d with
  | none => exact h
  | some d => exact (integrate_weight d w t).trans h
theorem factor {w : β → Option ℝ} {a : β} {W : Piece} {e : Program} (hw : w a = some (W.denote xs)) (h : t a = e.test F xs) :
    (fun a => Value.mul (w a) (t a)) a = (Program.scale W e).test F xs := congrArg₂ Value.mul hw h
theorem missing_factor {w : β → Option ℝ} {a : β} (h : w a = none) : (fun a => Value.mul (w a) (t a)) a = Program.undefined.test F xs := by
  show Value.mul (w a) (t a) = none
  rw [h]; rfl
/-- A weight has to be defined for all numbers. -/
theorem missing_draw {w : ℝ → Option ℝ} {t : ℝ → Option ℝ} (u : ℝ) (h : w u = none) : Obs (weightValue (some w) lebesgueValue) t (Program.undefined.test F xs) := by
  refine if_neg fun d => ?_
  obtain ⟨v, hv⟩ := d.1 u
  have hv : Value.mul (Value.mul (some 1) (w u)) (t u) = some v := hv
  rw [h] at hv; cases hv
/-- Both cases of a condition that a value depends on. -/
theorem split {d : Option (D β)} (c : Cond) {e e' : Program} (h : c.holds xs = true → Obs d t (e.test F xs)) (h' : c.holds xs = false → Obs d t (e'.test F xs)) :
    Obs d t ((Program.choose c e e').test F xs) := by
  cases hc : c.holds xs with
  | true => exact (h hc).trans (if_pos hc).symm
  | false => exact (h' hc).trans (if_neg (by rw [hc]; exact Bool.false_ne_true)).symm
/-- What follows a real number is defined for all of them. -/
theorem defined {t : ℝ → Option ℝ} {e : Program} (hF : Tame F) (c : e.compact = true) (h : ∀ a, t a = e.test F (a :: xs)) (a : ℝ) : ∃ y, t a = some y :=
  ⟨_, (h a).trans (Program.observed hF c _)⟩
end Obs

/-! Conditions in the case at hand. -/

theorem negated {xs : List ℝ} {p : Cond} {b : Bool} (h : (Cond.not p).holds xs = b) : p.holds xs = !b := by
  rw [← h]; exact (Bool.not_not _).symm

private def sameGap (c : ℚ) (s t s' t' : Term) : Bool := (Term.sub t' s').same (.mul (.rat c) (.sub t s))

/-- What a comparison is where another one of the same numbers is `a`. -/
def sameAs (c : ℚ) (a : Bool) : Cond → Cond → Option Bool
  | .le s t, .le s' t' | .lt s t, .lt s' t' => if decide (0 < c) && sameGap c s t s' t' then some a else none
  | .lt s t, .le s' t' | .le s t, .lt s' t' => if decide (c < 0) && sameGap c s t s' t' then some !a else none
  | _, _ => none

private theorem gap_same {xs : List ℝ} {c : ℚ} {s t s' t' : Term} (h : sameGap c s t s' t' = true) : t'.denote xs - s'.denote xs = c * (t.denote xs - s.denote xs) :=
  RealTerm.equal xs _ _ h

private theorem flips {c x : ℝ} (hc : c < 0) : (0 ≤ c * x ↔ ¬0 < x) ∧ (0 < c * x ↔ ¬0 ≤ x) := by
  constructor
  · rw [not_lt]
    exact ⟨fun h => by_contra fun n => absurd (mul_neg_of_neg_of_pos hc (not_le.1 n)) (not_lt.2 h), fun h => by
      have := mul_nonneg (neg_nonneg.2 hc.le) (neg_nonneg.2 h); rwa [neg_mul_neg] at this⟩
  · rw [not_le]
    exact ⟨fun h => by_contra fun n => absurd (mul_nonpos_of_nonpos_of_nonneg hc.le (not_lt.1 n)) (not_le.2 h), mul_pos_of_neg_of_neg hc⟩

theorem same_condition (xs : List ℝ) (c : ℚ) (p q : Cond) {a b : Bool} (h : sameAs c a p q = some b) (hp : p.holds xs = a) : q.holds xs = b := by
  subst hp
  cases p <;> cases q <;> simp only [sameAs, reduceCtorEq] at h
  · rename_i s t s' t'
    split_ifs at h with hc
    rw [Bool.and_eq_true, decide_eq_true_eq] at hc
    cases h
    have g := gap_same (xs := xs) hc.2
    have pos : (0 : ℝ) < c := Rat.cast_pos.2 hc.1
    simp only [Cond.holds, decide_eq_decide]
    rw [← sub_nonneg, g, mul_nonneg_iff_of_pos_left pos, sub_nonneg]
  · rename_i s t s' t'
    split_ifs at h with hc
    rw [Bool.and_eq_true, decide_eq_true_eq] at hc
    cases h
    have g := gap_same (xs := xs) hc.2
    have neg : (c : ℝ) < 0 := Rat.cast_lt_zero.2 hc.1
    simp only [Cond.holds]
    rw [← decide_not, decide_eq_decide, ← sub_pos, g, (flips neg).2, sub_nonneg]
  · rename_i s t s' t'
    split_ifs at h with hc
    rw [Bool.and_eq_true, decide_eq_true_eq] at hc
    cases h
    have g := gap_same (xs := xs) hc.2
    have neg : (c : ℝ) < 0 := Rat.cast_lt_zero.2 hc.1
    simp only [Cond.holds]
    rw [← decide_not, decide_eq_decide, ← sub_nonneg, g, (flips neg).1, sub_pos]
  · rename_i s t s' t'
    split_ifs at h with hc
    rw [Bool.and_eq_true, decide_eq_true_eq] at hc
    cases h
    have g := gap_same (xs := xs) hc.2
    have pos : (0 : ℝ) < c := Rat.cast_pos.2 hc.1
    simp only [Cond.holds, decide_eq_decide]
    rw [← sub_pos, g, mul_pos_iff_of_pos_left pos, sub_pos]
#qsym_check_axioms same_condition

/-- Tests of a law are those of a program whose results `make` puts together. -/
def Reads {α : Type} (make : Label → (ℕ → ℝ) → α) (d : Option (D α)) (e : Program) (cs : List ℝ) : Prop :=
  ∀ (t : α → Option ℝ) (F : Label → (ℕ → ℝ) → ℝ), Tame F → (∀ v x, t (make v x) = some (F v x)) → Obs d t (e.test F cs)

/-- Marked results. The empty label is that of a failure. -/
def flagged {α : Type} (make : Label → (ℕ → ℝ) → α) (v : Label) (x : ℕ → ℝ) : D α := match v with
  | [] => .zero
  | v => .dirac (make v x)

def number (_ : Label) (x : ℕ → ℝ) : ℝ := x 0

/-! The checks. -/

/-- The first program has `q⁻¹` times the law of the second one. -/
def alike (e e' : Program) (q : ℚ) (as as' : List (ℕ × List Poly)) (gs : List (Kind Poly)) : Bool := e.compact && e'.compact && agree e e' q as as' gs

/-- How a certificate compares two programs: the weight that is taken out, the
coordinates of the results of both, each with the number of its kind, and the
cells of all kinds. -/
structure Plan where
  q : ℚ
  new : List (ℕ × List Term)
  old : List (ℕ × List Term)
  kinds : List (Kind Term)

def poly (t : Term) : Poly := t.poly.getD []
def places (as : List (ℕ × List Term)) : List (ℕ × List Poly) := as.map fun a => (a.1, a.2.map poly)
def trees (Ts : List (Tree Term)) : List (Tree Poly) := Ts.map (Tree.map poly)

/-- The programs agree by this plan. -/
def Plan.same (p : Plan) (e e' : Program) : Bool := alike e e' p.q (places p.new) (places p.old) (p.kinds.map (Kind.map poly))

/-- The second one has the mass one. -/
def whole (e' : Program) (q : ℚ) (Ts : List (Tree Poly)) : Bool := decide (0 < q) && decide (amount (fun _ => true) none e'.leaves Ts = some [([], 1)])

section
variable {α : Type} {make : Label → (ℕ → ℝ) → α} {d s : Option (D α)} {e e' : Program} {q : ℚ} {as as' : List (ℕ × List Poly)} {gs : List (Kind Poly)} {cs : List ℝ}

theorem alike_tests (hd : Reads make d e cs) (hs : Reads make s e' cs) (h : alike e e' q as as' gs = true) {t : α → Option ℝ} {F : Label → (ℕ → ℝ) → ℝ}
    (ht : ∀ v x, t (make v x) = some (F v x)) (hF : Tame F) : ∃ u : ℝ, (d.bind fun a => integrate a t) = some u ∧ (s.bind fun a => integrate a t) = some (q * u) := by
  simp only [alike, Bool.and_eq_true] at h
  obtain ⟨⟨c, c'⟩, h⟩ := h
  refine ⟨_, (hd t F hF ht).trans (Program.observed hF c cs), ?_⟩
  rw [agree_total h c c' hF cs]
  exact (hs t F hF ht).trans (Program.observed hF c' cs)

theorem whole_mass {Ts : List (Tree Poly)} (hd : Reads make d e cs) (hs : Reads make s e' cs) (h : alike e e' q as as' gs = true) (hw : whole e' q Ts = true) :
    0 < q ∧ massValue d = some ((q : ℝ)⁻¹) := by
  obtain ⟨hq, ha⟩ := Bool.and_eq_true_iff.1 hw
  have hq := of_decide_eq_true hq
  obtain ⟨u, h1, h2⟩ := alike_tests hd hs h (t := fun _ => some 1) (F := kept (fun _ => true) none) (fun _ _ => rfl) (kept_tame _ _)
  have c' : e'.compact = true := by simp only [alike, Bool.and_eq_true] at h; exact h.1.2
  have one : (s.bind fun a => integrate a fun _ => some 1) = some 1 := by
    refine (hs (fun _ => some 1) (kept (fun _ => true) none) (kept_tame _ _) fun _ _ => rfl).trans ((Program.observed (kept_tame _ _) c' cs).trans (congrArg some ?_))
    rw [amount_value (of_decide_eq_true ha) (Program.good (kept_tame _ _) c' cs)]
    simp [eval, value, monomialValue]
  have v : (q : ℝ) * u = 1 := Option.some.inj (h2.symm.trans one)
  refine ⟨hq, h1.trans (congrArg some ?_)⟩
  exact (inv_eq_of_mul_eq_one_right v).symm

/-- All of these tests agree after normalization. -/
theorem alike_normalized {Ts : List (Tree Poly)} (hd : Reads make d e cs) (hs : Reads make s e' cs) (h : alike e e' q as as' gs = true) (hw : whole e' q Ts = true) :
    ∃ z : ℝ, 0 < z ∧ massValue d = some z ∧ ∀ f : α → ℝ, Tame (fun v x => f (make v x)) →
      ((scaleValue (some z⁻¹) d).bind fun a => integrate a fun x => some (f x)) = s.bind fun a => integrate a fun x => some (f x) := by
  obtain ⟨hq, hm⟩ := whole_mass hd hs h hw
  refine ⟨_, inv_pos.2 (Rat.cast_pos.2 hq), hm, fun f hf => ?_⟩
  obtain ⟨u, h1, h2⟩ := alike_tests hd hs h (t := fun x => some (f x)) (fun _ _ => rfl) hf
  rw [integrate_scaleValue, h1, h2, inv_inv]; rfl

theorem alike_equal (hd : Reads make d e cs) (hs : Reads make s e' cs) (h : alike e e' 1 as as' gs = true) (f : α → ℝ) (hf : Tame fun v x => f (make v x)) :
    (d.bind fun a => integrate a fun x => some (f x)) = s.bind fun a => integrate a fun x => some (f x) := by
  obtain ⟨u, h1, h2⟩ := alike_tests hd hs h (t := fun x => some (f x)) (fun _ _ => rfl) hf
  rw [h1, h2, Rat.cast_one, one_mul]
end
#qsym_check_axioms alike_normalized
#qsym_check_axioms alike_equal

/-! Laws of numbers. -/

/-- The law that is shown: a density, points with their masses, or both. -/
def points (v : Label) : List (Term × Term) → Program
  | [] => .void
  | (p, y) :: as => .add (.scale (.term p) (.point v [y])) (points v as)
def shown (v : Label) : Option Piece → List (Term × Term) → Program
  | none, as => points v as
  | some y, as => .add (.draw y (.point v [.atom 0])) (points v as)
/-- The same with a mass of failures. -/
def shownFailing (y : Option Piece) (as : List (Term × Term)) (p : Term) : Program := .add (shown [(false, 0)] y as) (.scale (.term p) (.point [] []))

private theorem add_nothing (x : ℝ) : Value.add (some x) (some 0) = some x := congrArg some (add_zero x)

private theorem points_tests {v : Label} {F : Label → (ℕ → ℝ) → ℝ} {t : ℝ → Option ℝ} (ht : ∀ rs xs, t (numbers rs xs 0) = some (F v (numbers rs xs))) :
    ∀ as : List (Term × Term), (∃ u, (points v as).test F [] = some u) ∧ integrate (Uniform.Sweep.atoms as) t = (points v as).test F []
  | [] => ⟨⟨0, rfl⟩, rfl⟩
  | (p, y) :: as => by
    obtain ⟨⟨u, hu⟩, ih⟩ := points_tests ht as
    have one : integrate (Uniform.Partition.atom (p.denote []) (y.denote [])) t = some (p.denote [] * F v (numbers [y] [])) := by
      show Value.mul (some (p.denote [])) (t (numbers [y] [] 0)) = _
      rw [ht]; rfl
    have both : (points v ((p, y) :: as)).test F [] = Value.add (some (p.denote [] * F v (numbers [y] []))) ((points v as).test F []) := rfl
    refine ⟨⟨_, both.trans (by rw [hu]; rfl)⟩, ?_⟩
    rw [both]
    cases as with
    | nil => exact one.trans (add_nothing _).symm
    | cons a as => exact congrArg₂ Value.add one ih

private theorem law_tests {v : Label} {F : Label → (ℕ → ℝ) → ℝ} {t : ℝ → Option ℝ} (ht : ∀ rs xs, t (numbers rs xs 0) = some (F v (numbers rs xs))) (y : Option Piece)
    (as : List (Term × Term)) : integrate (Uniform.Sweep.law y as) t = (shown v y as).test F [] := by
  cases y with
  | none => exact (points_tests ht as).2
  | some y =>
    have dens : integrate (.density (fun x => some (y.shown [x])) some) t = (Program.draw y (.point v [.atom 0])).test F [] :=
      congrArg (partialIntegral volume) (funext fun x => congrArg₂ Value.mul (congrArg some (y.shown_eq [x])) (ht [.atom 0] [x]))
    cases as with
    | cons a as => exact congrArg₂ Value.add dens (points_tests ht (a :: as)).2
    | nil =>
      refine dens.trans ?_
      show _ = Value.add ((Program.draw y (.point v [.atom 0])).test F []) (some 0)
      cases (Program.draw y (.point v [.atom 0])).test F [] with
      | none => rfl
      | some u => exact (add_nothing u).symm

theorem reads_law (y : Option Piece) (as : List (Term × Term)) : Reads number (some (Uniform.Sweep.law y as)) (shown [] y as) [] :=
  fun _ _ _ ht => law_tests (fun rs xs => ht [] (numbers rs xs)) y as

theorem reads_failing (y : Option Piece) (as : List (Term × Term)) (p : Term) :
    Reads (flagged number) (withFailure (some (Uniform.Sweep.law y as)) (p.denote [])) (shownFailing y as p) [] := fun t F _ ht => by
  show ((addValue _ _).bind _) = _
  rw [integrate_addValue]
  refine congrArg₂ Value.add ?_ ?_
  · refine (MixtureObservation.bind_test _ _ _).trans ?_
    exact law_tests (v := [(false, 0)]) (t := fun x => t (.dirac x)) (fun rs xs => ht [(false, 0)] (numbers rs xs)) y as
  · show Value.mul (some (p.denote [])) (t .zero) = Value.mul (some (p.denote [])) (some (F [] (numbers [] [])))
    rw [← ht [] (numbers [] [])]; rfl

section
variable {e : Program} {p : Plan} {y : Option Piece} {bs : List (Term × Term)}

private theorem bounded_tame {f : ℝ → ℝ} (hf : Measurable f) (hb : ∃ C, ∀ x, ‖f x‖ ≤ C) : Tame fun v x => f (number v x) :=
  ⟨fun _ => hf.comp (measurable_pi_apply 0), fun _ _ => hb.imp fun _ h x _ => h (x 0)⟩

private theorem flagged_tame {f : D ℝ → ℝ} (hf : Measurable fun x => f (.dirac x)) (hb : ∃ C, ∀ x, ‖f (.dirac x)‖ ≤ C) : Tame fun v x => f (flagged number v x) where
  measurable v := by
    cases v with
    | nil => exact (measurable_const : Measurable fun _ : ℕ → ℝ => f .zero)
    | cons a v => exact hf.comp (measurable_pi_apply 0)
  bounded v R := by
    cases v with
    | nil => exact ⟨|f .zero|, fun _ _ => le_rfl⟩
    | cons a v => exact hb.imp fun _ h x _ => h (x 0)

theorem report {d : Option (D ℝ)} (hd : Reads number d e []) (h : p.same e (shown [] y bs) = true) (Ts : List (Tree Term))
    (hw : whole (shown [] y bs) p.q (trees Ts) = true) : BoundedNormalized d (some (Uniform.Sweep.law y bs)) := by
  obtain ⟨z, hz, hm, ht⟩ := alike_normalized hd (reads_law y bs) h hw
  exact ⟨z, hz, hm, fun f hf hb => ht f (bounded_tame hf hb)⟩

/-- The programs are compared without a weight. -/
theorem Plan.plain {e' : Program} (hq : p.q = 1) (h : p.same e e' = true) : alike e e' 1 (places p.new) (places p.old) (p.kinds.map (Kind.map poly)) = true := by
  rw [← hq]; exact h

theorem raw {d : Option (D ℝ)} (hd : Reads number d e []) (h : p.same e (shown [] y bs) = true) (hq : p.q = 1) : BoundedEq d (some (Uniform.Sweep.law y bs)) :=
  fun f hf hb => alike_equal hd (reads_law y bs) (Plan.plain hq h) f (bounded_tame hf hb)

theorem marked_report {d : Option (D (D ℝ))} (t : Term) (hd : Reads (flagged number) d e []) (h : p.same e (shownFailing y bs t) = true) (Ts : List (Tree Term))
    (hw : whole (shownFailing y bs t) p.q (trees Ts) = true) : MarkedBoundedNormalized d (withFailure (some (Uniform.Sweep.law y bs)) (t.denote [])) := by
  obtain ⟨z, hz, hm, ht⟩ := alike_normalized hd (reads_failing y bs t) h hw
  exact ⟨z, hz, hm, fun f hf hb => ht f (flagged_tame hf hb)⟩

theorem marked_raw {d : Option (D (D ℝ))} (t : Term) (hd : Reads (flagged number) d e []) (h : p.same e (shownFailing y bs t) = true) (hq : p.q = 1) :
    MarkedBoundedEq d (withFailure (some (Uniform.Sweep.law y bs)) (t.denote [])) :=
  fun f hf hb => alike_equal hd (reads_failing y bs t) (Plan.plain hq h) f (flagged_tame hf hb)
end

/-! Means. -/

section
variable {α : Type} {make : Label → (ℕ → ℝ) → α} {d : Option (D α)} {e e' : Program} {q : ℚ} {as as' : List (ℕ × List Poly)} {gs : List (Kind Poly)}
  {keep : Label → Bool} {i : Option ℕ} {Ts Us : List (Tree Poly)}

theorem alike_amount (hd : Reads make d e []) (h : alike e e' q as as' gs = true) {t : α → Option ℝ} (ht : ∀ v x, t (make v x) = some (kept keep i v x)) {p : Poly}
    (ha : amount keep i e'.leaves Ts = some p) : ∃ u : ℝ, (d.bind fun a => integrate a t) = some u ∧ q * u = eval [] p := by
  simp only [alike, Bool.and_eq_true] at h
  obtain ⟨⟨c, c'⟩, h⟩ := h
  refine ⟨_, (hd t _ (kept_tame _ _) ht).trans (Program.observed (kept_tame _ _) c []), ?_⟩
  rw [agree_total h c c' (kept_tame _ _) [], amount_value ha (Program.good (kept_tame _ _) c' [])]

/-- The mean of the results that are kept, from the second program. -/
def average (e' : Program) (q : ℚ) (keep : Label → Bool) (i : ℕ) (Ts Us : List (Tree Poly)) (v : Term) : Bool :=
  match (amount keep none e'.leaves Ts).bind RealTerm.number, amount keep (some i) e'.leaves Us with
  | some a, some b => decide (0 < q) && decide (0 < a) && decide (v.poly = some (scaled [] a⁻¹ b))
  | _, _ => false

theorem average_spec (hd : Reads make d e []) (h : alike e e' q as as' gs = true) {j : ℕ} {v : Term} (ha : average e' q keep j Ts Us v = true) {t t' : α → Option ℝ}
    (ht : ∀ v x, t (make v x) = some (kept keep none v x)) (ht' : ∀ v x, t' (make v x) = some (kept keep (some j) v x)) :
    ∃ z : ℝ, 0 < z ∧ (d.bind fun a => integrate a t) = some z ∧ (d.bind fun a => integrate a t') = some (z * v.denote []) := by
  unfold average at ha
  split at ha
  · rename_i a b h1 h2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
    obtain ⟨⟨hq, pos⟩, hv⟩ := ha
    obtain ⟨p, hp, ha⟩ := Option.bind_eq_some_iff.1 h1
    obtain ⟨u, e1, m1⟩ := alike_amount hd h ht hp
    obtain ⟨u', e2, m2⟩ := alike_amount hd h ht' h2
    have q0 : (0 : ℝ) < q := Rat.cast_pos.2 hq
    have a0 : (0 : ℝ) < a := Rat.cast_pos.2 pos
    rw [show eval [] p = a from RealTerm.number_value _ ha] at m1
    refine ⟨u, by rw [← mul_pos_iff_of_pos_left q0, m1]; exact a0, e1, e2.trans (congrArg some ?_)⟩
    have hv : v.denote [] = (a : ℝ)⁻¹ * eval [] b := by
      rw [RealTerm.poly_value [] v hv, RealTerm.scaled_value]; simp [monomialValue]
    have : (q : ℝ) * u' = q * (u * v.denote []) := by rw [m2, hv, ← mul_assoc, m1, mul_inv_cancel_left₀ a0.ne']
    exact mul_left_cancel₀ q0.ne' this
  · cases ha

/-- The integral of the results that are kept. -/
def integral (e' : Program) (keep : Label → Bool) (i : ℕ) (Us : List (Tree Poly)) (v : Term) : Bool :=
  match amount keep (some i) e'.leaves Us with
  | some b => decide (v.poly = some b)
  | none => false

theorem integral_spec (hd : Reads make d e []) (h : alike e e' 1 as as' gs = true) {j : ℕ} {v : Term} (ha : integral e' keep j Us v = true) {t : α → Option ℝ}
    (ht : ∀ v x, t (make v x) = some (kept keep (some j) v x)) : (d.bind fun a => integrate a t) = some (v.denote []) := by
  unfold integral at ha
  split at ha
  · rename_i b hb
    obtain ⟨u, e1, m1⟩ := alike_amount hd h ht hb
    rw [Rat.cast_one, one_mul] at m1
    exact e1.trans (congrArg some (m1.trans (RealTerm.poly_value [] v (of_decide_eq_true ha)).symm))
  · cases ha
end

def everyone (_ : Label) : Bool := true
def succeeds : Label → Bool
  | [] => false
  | _ => true

section
variable {e e' : Program} {p : Plan} {v : Term}

theorem mean {d : Option (D ℝ)} (hd : Reads number d e []) (h : p.same e e' = true) (Ts : List (Tree Term)) (v : Term)
    (ha : average e' p.q everyone 0 (trees Ts) (trees Ts) v = true) : ConditionalMean d (fun x => x) (v.denote []) :=
  average_spec hd h ha (fun _ _ => rfl) fun _ _ => rfl

theorem moment {d : Option (D ℝ)} (hd : Reads number d e []) (h : p.same e e' = true) (Ts : List (Tree Term)) (v : Term)
    (ha : (decide (p.q = 1) && integral e' everyone 0 (trees Ts) v) = true) : RawIntegral d (fun x => x) (v.denote []) := by
  rw [Bool.and_eq_true, decide_eq_true_eq] at ha
  exact integral_spec hd (Plan.plain ha.1 h) ha.2 fun _ _ => rfl

private theorem success_tests (d : Option (D (D ℝ))) (f : ℝ → ℝ) : ((bindValue d (some some)).bind fun a => integrate a fun x => some (f x)) =
    d.bind fun a => integrate a fun b => integrate b fun x => some (f x) := MixtureObservation.bind_test d some _

theorem marked_mean {d : Option (D (D ℝ))} (hd : Reads (flagged number) d e []) (h : p.same e e' = true) (Ts : List (Tree Term)) (v : Term)
    (ha : average e' p.q succeeds 0 (trees Ts) (trees Ts) v = true) : ConditionalMean (bindValue d (some some)) (fun x => x) (v.denote []) := by
  obtain ⟨z, hz, h1, h2⟩ := average_spec hd h ha (t := fun b => integrate b fun _ => some 1) (t' := fun b => integrate b fun x => some x)
    (fun v x => by cases v <;> rfl) (fun v x => by cases v <;> rfl)
  exact ⟨z, hz, (success_tests d fun _ => 1).trans h1, (success_tests d fun x => x).trans h2⟩

theorem marked_moment {d : Option (D (D ℝ))} (hd : Reads (flagged number) d e []) (h : p.same e e' = true) (Ts : List (Tree Term)) (v : Term)
    (ha : (decide (p.q = 1) && integral e' succeeds 0 (trees Ts) v) = true) : RawIntegral (bindValue d (some some)) (fun x => x) (v.denote []) := by
  rw [Bool.and_eq_true, decide_eq_true_eq] at ha
  exact (success_tests d fun x => x).trans (integral_spec hd (Plan.plain ha.1 h) ha.2 fun v x => by cases v <;> rfl)
end

/-! Results without real numbers: a program that adds up finitely many points. -/

section
variable {α : Type}
open NullRows (Pruning scores markers)

/-- The sum of these points, whose labels are read by `make`. -/
def outcomes (make : Label → α) : List (Term × Label) → Option (D α)
  | [] => zeroValue
  | (p, v) :: ss => addValue (scaleValue (some (p.denote [])) (diracValue (some (make v)))) (outcomes make ss)
/-- The same as a program. -/
def additions : List (Term × Label) → Program
  | [] => .void
  | (p, v) :: ss => .add (.scale (.term p) (.point v [])) (additions ss)

private theorem reads_outcomes (make : Label → α) : ∀ ss : List (Term × Label), Reads (fun v _ => make v) (outcomes make ss) (additions ss) []
  | [], _, _, _, _ => rfl
  | (_, v) :: ss, t, F, hF, ht => (integrate_addValue _ _ _).trans (congrArg₂ Value.add
      ((integrate_scaleValue _ _ _).trans (congrArg (Value.mul _) (ht v (numbers [] [])))) (reads_outcomes make ss t F hF ht))

private theorem constant_tame (g : Label → ℝ) : Tame fun v _ => g v := ⟨fun _ => measurable_const, fun v _ => ⟨|g v|, fun _ _ => le_rfl⟩⟩

/-- The program and this sum have the same tests. -/
def prune {d out : Option (D α)} (make : Label → α) {e : Program} (p : Plan) (ss : List (Term × Label)) (hd : Reads (fun v _ => make v) d e [])
    (h : (decide (p.q = 1) && p.same e (additions ss)) = true) (ho : out = outcomes make ss) : Pruning (scores (α := α)) where
  input := d
  output := out
  tests := by
    rintro _ ⟨f, rfl⟩
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [ho]
    exact alike_equal hd (reads_outcomes make ss) (Plan.plain h.1 h.2) f (constant_tame fun v => f (make v))

def pruneMarks {d out : Option (D (D α))} (make : Label → α) {e : Program} (p : Plan) (ss : List (Term × Label)) (hd : Reads (flagged fun v _ => make v) d e [])
    (h : (decide (p.q = 1) && p.same e (additions ss)) = true) (ho : out = outcomes (fun v => flagged (fun v _ => make v) v fun _ => 0) ss) : Pruning (markers (α := α)) where
  input := d
  output := out
  tests t ht := by
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    have total : ∀ v x, t (flagged (fun v _ => make v) v x) = some ((t (flagged (fun v _ => make v) v fun _ => 0)).getD 0) := fun v x => by
      rcases ht with ⟨f, rfl⟩ | ⟨f, rfl⟩ <;> cases v <;> rfl
    have tame := constant_tame fun v => (t (flagged (fun v _ => make v) v fun _ => 0)).getD 0
    obtain ⟨h1, c'⟩ : e.compact = true ∧ (additions ss).compact = true := by
      have := Plan.plain h.1 h.2
      simp only [alike, Bool.and_eq_true] at this; exact ⟨this.1.1, this.1.2⟩
    have same := Plan.plain h.1 h.2
    simp only [alike, Bool.and_eq_true] at same
    show (d.bind _) = out.bind _
    rw [ho]
    refine ((hd t _ tame total).trans (Program.observed tame h1 [])).trans ?_
    refine Eq.trans ?_ ((reads_outcomes _ ss t _ tame fun v _ => total v _).trans (Program.observed tame c' [])).symm
    have := agree_total same.2 h1 c' tame []
    rw [Rat.cast_one, one_mul] at this
    exact congrArg some this
end
#qsym_check_axioms report
#qsym_check_axioms raw
#qsym_check_axioms marked_report
#qsym_check_axioms marked_raw
#qsym_check_axioms mean
#qsym_check_axioms moment
#qsym_check_axioms marked_mean
#qsym_check_axioms marked_moment
#qsym_check_axioms prune
#qsym_check_axioms pruneMarks

end QSym.Distribution.Cylinder
