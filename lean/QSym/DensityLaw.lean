import QSym.DensityCheck
import QSym.FactTerm
import QSym.CylinderLaw
import QSym.CellTurn

/-!
Laws of numbers whose densities are integrals. A leaf of the program moves
with one of its draws, or it is a point of the law, or a failure. The density
at a number is the sum over the leaves that move, and the masses of the points
are sums over those that stay.
-/
set_option linter.unusedSectionVars false
noncomputable section
namespace QSym.Distribution.Cylinder
open MeasureTheory Set RealTerm
variable [Values] [Knowledge] [Sound]

/-- Their sum as real numbers. -/
def summed (ps : List (ℕ × Piece)) (xs : List ℝ) : ℝ := (ps.map fun p => over p.1 p.2.denote xs).sum

open Cells (Turn turned turn_law)

/-- What becomes of a leaf: its result moves with the draw `p` as a line or in another way, it is the point `i` of the law, or it fails. -/
inductive Fate where
  | moves (p : ℕ)
  | turns (p : ℕ) (T : Turn)
  | stays (i : ℕ)
  | fails

/-- Integrals for the density, for every point, and for the failures. -/
structure Sorted where
  moving : List (ℕ × Piece)
  staying : List (List (ℕ × Piece))
  failing : List (ℕ × Piece)

def insertAt {α : Type} : ℕ → α → List (List α) → List (List α)
  | _, _, [] => []
  | 0, a, x :: xs => (a :: x) :: xs
  | i + 1, a, x :: xs => x :: insertAt i a xs

/-- The leaves by their fates. The results have the label `s`, and `ys` are the points. -/
def sorted (s : Label) (ys : List Term) : List Leaf → List Fate → Option Sorted
  | [], [] => some ⟨[], ys.map fun _ => [], []⟩
  | ⟨n + 1, ws, v, [r]⟩ :: ls, .moves p :: fs => if v = s then (thick n p r ws).bind fun w => (sorted s ys ls fs).map fun x => { x with moving := (n, w) :: x.moving } else none
  | ⟨n + 1, ws, v, [r]⟩ :: ls, .turns p T :: fs => if v = s then (turned n p T r ws).bind fun ps => (sorted s ys ls fs).map fun x => { x with moving := ps.map (n, ·) ++ x.moving } else none
  | ⟨k, ws, v, [r]⟩ :: ls, .stays i :: fs => if v = s ∧ ys[i]? = some r ∧ r.reads (fun _ => false) = true
      then (sorted s ys ls fs).map fun x => { x with staying := insertAt i (k, factors .atom ws) x.staying } else none
  | ⟨k, ws, [], []⟩ :: ls, .fails :: fs => (sorted s ys ls fs).map fun x => { x with failing := (k, factors .atom ws) :: x.failing }
  | _, _ => none

section
variable {f : Label → (ℕ → ℝ) → ℝ} {s : Label}

/-- What the points add up to. -/
def pointed (f : Label → (ℕ → ℝ) → ℝ) (s : Label) : List (List (ℕ × Piece)) → List Term → ℝ
  | p :: ps, y :: ys => summed p [] * f s (numbers [y] []) + pointed f s ps ys
  | _, _ => 0

private theorem pointed_empty : ∀ ys zs : List Term, pointed f s (ys.map fun _ => []) zs = 0
  | [], _ => by cases ‹List Term› <;> rfl
  | _ :: _, [] => rfl
  | _ :: ys, _ :: zs => by
    show summed [] [] * _ + pointed f s (ys.map fun _ => []) zs = 0
    rw [pointed_empty ys zs]; simp [summed]

private theorem pointed_insert (d : ℕ × Piece) {r : Term} : ∀ {i : ℕ} {ps : List (List (ℕ × Piece))} {ys : List Term}, ys[i]? = some r → ps.length = ys.length →
    pointed f s (insertAt i d ps) ys = over d.1 d.2.denote [] * f s (numbers [r] []) + pointed f s ps ys
  | _, [], [], h, _ => by simp at h
  | _, [], _ :: _, _, h => by simp at h
  | _, _ :: _, [], _, h => by simp at h
  | 0, p :: ps, y :: ys, h, _ => by
    obtain rfl : y = r := by simpa using h
    show (over d.1 d.2.denote [] + (p.map _).sum) * _ + _ = _ + ((p.map _).sum * _ + _)
    ring
  | i + 1, p :: ps, y :: ys, h, hl => by
    show summed p [] * _ + pointed f s (insertAt i d ps) ys = _ + (summed p [] * _ + _)
    rw [pointed_insert d (by simpa using h) (by simpa using hl)]; ring

private theorem insertAt_length {α : Type} (a : α) : ∀ (i : ℕ) (xs : List (List α)), (insertAt i a xs).length = xs.length
  | i, [] => by cases i <;> rfl
  | 0, _ :: _ => rfl
  | i + 1, _ :: xs => congrArg (· + 1) (insertAt_length a i xs)

private theorem own_factors (ws : List (ℕ × Piece)) (vs : List ℝ) : (factors .atom ws).denote vs = weigh ws vs := factors_value (fun _ => rfl) ws

private theorem still {k : ℕ} {ws : List (ℕ × Piece)} {v : Label} {rs : List Term} {g : ℕ → ℝ} (h : ∀ vs : List ℝ, numbers rs vs = g) :
    over k ((⟨k, ws, v, rs⟩ : Leaf).value f) [] = over k (factors .atom ws).denote [] * f v g := by
  unfold over
  rw [← integral_mul_const]
  refine integral_congr_ae (.of_forall fun u => ?_)
  show weigh ws _ * f v (numbers rs _) = (factors .atom ws).denote _ * f v g
  rw [h, own_factors]

/-- What sorting says of the tests of the leaves. -/
structure Sums (f : Label → (ℕ → ℝ) → ℝ) (s : Label) (ys : List Term) (ls : List Leaf) (x : Sorted) : Prop where
  integrable : Integrable fun z => summed x.moving [z] * single f s z
  value : total f ls [] = (∫ z, summed x.moving [z] * single f s z) + pointed f s x.staying ys + summed x.failing [] * f [] (numbers [] [])
  length : x.staying.length = ys.length
  good : ∀ᵐ z, ∀ d ∈ x.moving, Good d.1 d.2.denote [z]

/-- The weights of a leaf are not negative, and it can be integrated with and without the test. -/
def Settled (f : Label → (ℕ → ℝ) → ℝ) (l : Leaf) : Prop := (∀ vs, 0 ≤ weigh l.ws vs) ∧ Good l.k (l.value one) [] ∧ Good l.k (l.value f) []

private theorem sorted_all {ys : List Term} (hf : Tame f) (n : ℕ) : ∀ {ls : List Leaf} {fs : List Fate} {x : Sorted}, ls.length = n → sorted s ys ls fs = some x →
    (∀ l ∈ ls, Settled f l) → Sums f s ys ls x := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro ls fs x hn h all
    unfold sorted at h
    split at h
    · cases h
      exact ⟨by simp [summed], by
          show (0 : ℝ) = (∫ z, summed [] [z] * single f s z) + pointed f s (ys.map fun _ => []) ys + summed [] [] * _
          rw [pointed_empty]; simp [summed], by simp, .of_forall fun _ _ h => absurd h List.not_mem_nil⟩
    · rename_i n ws v r ls p fs
      split at h
      · rename_i hv
        subst hv
        obtain ⟨w, hw, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
        have t := ih _ (by rw [← hn]; exact Nat.lt_succ_self _) rfl hx fun l hl => all l (List.mem_cons_of_mem _ hl)
        obtain ⟨-, mass, good⟩ := all _ List.mem_cons_self
        obtain ⟨a, b, m, rfl⟩ := thick_spec hw []
        obtain ⟨i, e⟩ := leaf_law m hf good
        have g := leaf_good m mass
        have split_ : (fun z => summed ((n, dense n p a b ws) :: x.moving) [z] * single f v z) =
            fun z => over n (dense n p a b ws).denote [z] * single f v z + summed x.moving [z] * single f v z := funext fun z => add_mul _ _ _
        refine ⟨?_, ?_, t.length, by filter_upwards [g, t.good] with z h k d hd using (List.mem_cons.1 hd).elim (fun e => e ▸ h) (k d)⟩
        · show Integrable fun z => summed ((n, dense n p a b ws) :: x.moving) [z] * single f v z
          rw [split_]; exact i.add t.integrable
        · show over (n + 1) _ [] + total f ls [] = (∫ z, summed ((n, dense n p a b ws) :: x.moving) [z] * single f v z) + _ + _
          rw [split_, integral_add i t.integrable, e, t.value]; ring
      · cases h
    · rename_i n ws v r ls p T fs
      split at h
      · rename_i hv
        subst hv
        obtain ⟨ps, hw, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
        have t := ih _ (by rw [← hn]; exact Nat.lt_succ_self _) rfl hx fun l hl => all l (List.mem_cons_of_mem _ hl)
        obtain ⟨pos, mass, good⟩ := all _ List.mem_cons_self
        obtain ⟨i, e, g⟩ := turn_law hw pos mass hf good
        have split_ : (fun z => summed (ps.map (n, ·) ++ x.moving) [z] * single f v z) =
            fun z => (ps.map fun w => over n w.denote [z]).sum * single f v z + summed x.moving [z] * single f v z := funext fun z => by
          unfold summed; rw [List.map_append, List.sum_append, List.map_map, add_mul]; rfl
        refine ⟨?_, ?_, t.length, ?_⟩
        · show Integrable fun z => summed (ps.map (n, ·) ++ x.moving) [z] * single f v z
          rw [split_]; exact i.add t.integrable
        · show over (n + 1) _ [] + total f ls [] = (∫ z, summed (ps.map (n, ·) ++ x.moving) [z] * single f v z) + _ + _
          rw [split_, integral_add i t.integrable, e, t.value]; ring
        · filter_upwards [g, t.good] with z h k d hd
          rcases List.mem_append.1 hd with hd | hd
          · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hd; exact h w hw
          · exact k d hd
      · cases h
    · rename_i k ws v r ls i fs
      split at h
      · rename_i hv
        obtain ⟨rfl, hy, hr⟩ := hv
        obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
        have t := ih _ (by rw [← hn]; exact Nat.lt_succ_self _) rfl hx fun l hl => all l (List.mem_cons_of_mem _ hl)
        have fixed : ∀ vs : List ℝ, numbers [r] vs = numbers [r] [] := fun vs => funext fun j => by
          cases j with
          | zero => exact Term.reads_value (ok := fun _ => false) (fun _ h => by cases h) r hr
          | succ j => rfl
        refine ⟨t.integrable, ?_, (insertAt_length _ _ _).trans t.length, t.good⟩
        show over k _ [] + total f ls [] = _ + pointed f v (insertAt i _ x.staying) ys + _
        rw [pointed_insert _ hy t.length, still fixed, t.value]; ring
      · cases h
    · rename_i k ws ls fs
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
      have t := ih _ (by rw [← hn]; exact Nat.lt_succ_self _) rfl hx fun l hl => all l (List.mem_cons_of_mem _ hl)
      refine ⟨t.integrable, ?_, t.length, t.good⟩
      show over k _ [] + total f ls [] = _ + _ + (over k _ [] + summed x.failing []) * _
      rw [still (g := numbers [] []) fun vs => rfl, t.value]; ring
    · cases h

theorem sorted_sums {ys : List Term} (hf : Tame f) {ls : List Leaf} {fs : List Fate} {x : Sorted} (h : sorted s ys ls fs = some x)
    (all : ∀ l ∈ ls, Settled f l) : Sums f s ys ls x := sorted_all hf _ rfl h all
end
#qsym_check_axioms sorted_sums

/-! The law that is shown. -/

/-- The weights are not negative by their forms. -/
def Program.nonneg : Program → Bool
  | .point _ _ | .void => true
  | .scale w e | .draw w e => w.sure [] && e.nonneg
  | .choose _ a b | .add a b => a.nonneg && b.nonneg
  | .undefined => false

theorem Program.positive : ∀ {e : Program}, e.nonneg = true → e.Positive
  | .point _ _, _ | .void, _ => trivial
  | .scale _ _, h | .draw _ _, h => ⟨fun _ => Piece.sure_spec (Bool.and_eq_true_iff.1 h).1 fun _ h => absurd h List.not_mem_nil, positive (Bool.and_eq_true_iff.1 h).2⟩
  | .choose _ _ _, h | .add _ _, h => ⟨positive (Bool.and_eq_true_iff.1 h).1, positive (Bool.and_eq_true_iff.1 h).2⟩
  | .undefined, h => absurd h Bool.false_ne_true

/-- The density that is shown, at a number. -/
def seen (y : Option Piece) (z : ℝ) : ℝ := y.elim 0 fun y => y.denote [z]

/-- The points that have a mass. -/
def visible (bs : List (Term × Term)) : List (Term × Term) := bs.filter fun b => decide (b.1 ≠ .zero)

/-- At almost all numbers the integrals with a factor are the density that is shown. -/
def Found (c : Term) (ds : List (ℕ × Piece)) (y : Option Piece) : Prop := ∀ᵐ z : ℝ, c.denote [] * summed ds [z] = seen y z

/-- The masses of the points, with a factor in front of the integrals. -/
def Weighed (c : Term) : List (List (ℕ × Piece)) → List (Term × Term) → Prop
  | [], [] => True
  | p :: ps, b :: bs => c.denote [] * summed p [] = b.1.denote [] ∧ Weighed c ps bs
  | _, _ => False

section
variable {f : Label → (ℕ → ℝ) → ℝ} {s : Label}

/-- What the shown points add up to. -/
def spots (f : Label → (ℕ → ℝ) → ℝ) (s : Label) : List (Term × Term) → ℝ
  | [] => 0
  | b :: bs => b.1.denote [] * f s (numbers [b.2] []) + spots f s bs

private theorem spots_visible : ∀ bs : List (Term × Term), spots f s (visible bs) = spots f s bs
  | [] => rfl
  | b :: bs => by
    unfold visible
    rw [List.filter_cons]
    split_ifs with h
    · exact congrArg (_ + ·) (spots_visible bs)
    · have z : b.1 = .zero := by simpa using h
      show spots f s (visible bs) = b.1.denote [] * _ + spots f s bs
      rw [spots_visible bs, z, show Term.denote [] .zero = 0 from rfl, zero_mul, zero_add]

private theorem weighed_value {c : Term} : ∀ {ps : List (List (ℕ × Piece))} {bs : List (Term × Term)}, Weighed c ps bs →
    c.denote [] * pointed f s ps (bs.map Prod.snd) = spots f s bs
  | [], [], _ => mul_zero _
  | p :: ps, b :: bs, h => by
    show c.denote [] * (summed p [] * _ + pointed f s ps (bs.map Prod.snd)) = b.1.denote [] * _ + spots f s bs
    rw [← h.1, ← weighed_value h.2]; ring

private theorem points_test (bs : List (Term × Term)) : (points s bs).test f [] = some (spots f s bs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    show Value.add (Value.mul (some _) (some _)) ((points s bs).test f []) = _
    rw [ih]; rfl

/-- What the leaves add up to, by the law that is shown. -/
theorem shown_total (hf : Tame f) {ls : List Leaf} {bs : List (Term × Term)} {fs : List Fate} {x : Sorted} (hs : sorted s (bs.map Prod.snd) ls fs = some x) (all : ∀ l ∈ ls, Settled f l)
    {c : Term} {y : Option Piece} (hy : Found c x.moving y) (hb : Weighed c x.staying bs) : Integrable (fun z => seen y z * single f s z) ∧
      c.denote [] * total f ls [] = (∫ z, seen y z * single f s z) + spots f s bs + c.denote [] * summed x.failing [] * f [] (numbers [] []) := by
  have S := sorted_sums (s := s) hf hs all
  have same : (fun z => c.denote [] * (summed x.moving [z] * single f s z)) =ᵐ[volume] fun z => seen y z * single f s z := by
    filter_upwards [hy] with z h
    rw [← mul_assoc, h]
  refine ⟨(S.integrable.const_mul _).congr same, ?_⟩
  rw [S.value, mul_add, mul_add, ← integral_const_mul, integral_congr_ae same, weighed_value hb]; ring

/-- The leaves of a program with a mass. -/
theorem settled_leaves {e : Program} (pos : e.nonneg = true) {M : ℝ} (mass : e.test one [] = some M) (hf : Mild f) : ∀ l ∈ e.leaves, Settled f l := fun l hl =>
  have p := weigh_nonneg (Program.positive pos) l hl
  have g := (Program.settled (Program.positive pos) mass mild_one).2 l hl
  ⟨p, g, good_test hf p g⟩

/-- Density comparisons only test against bounded functions. A continuation
    can integrate these against draws of finite mass even on unbounded supports.
    Moment calculations still use `Reads`, with its larger class of tests. -/
def MildReads {α : Type} (make : Label → (ℕ → ℝ) → α) (d : Option (D α)) (e : Program) (cs : List ℝ) : Prop :=
  ∀ (t : α → Option ℝ) (F : Label → (ℕ → ℝ) → ℝ), Mild F → (∀ v x, t (make v x) = some (F v x)) → Obs d t (e.test F cs)

theorem Reads.mild {α : Type} {make : Label → (ℕ → ℝ) → α} {d : Option (D α)} {e : Program} {cs : List ℝ}
    (h : Reads make d e cs) : MildReads make d e cs :=
  fun t F hf => h t F hf.tame
#qsym_check_axioms Reads.mild

/-- The tests of a program, by the law that is shown. -/
theorem density_tests {α : Type} {make : Label → (ℕ → ℝ) → α} {d : Option (D α)} {e : Program} (hd : MildReads make d e []) (pos : e.nonneg = true) {M : ℝ} (hM : massValue d = some M)
    {bs : List (Term × Term)} {fs : List Fate} {x : Sorted} (hs : sorted s (bs.map Prod.snd) e.leaves fs = some x) {c : Term} {y : Option Piece}
    (hy : Found c x.moving y) (hb : Weighed c x.staying bs)
    {t : α → Option ℝ} (ht : ∀ v x, t (make v x) = some (f v x)) (hf : Mild f) :
    ∃ u, (d.bind fun a => integrate a t) = some u ∧ c.denote [] * u = (∫ z, seen y z * single f s z) + spots f s bs + c.denote [] * summed x.failing [] * f [] (numbers [] []) ∧
      (shown s y (visible bs)).test f [] = some ((∫ z, seen y z * single f s z) + spots f s bs) := by
  have mass : e.test one [] = some M := (hd (fun _ => some 1) one mild_one fun _ _ => rfl).symm.trans hM
  obtain ⟨v, -⟩ := Program.settled (Program.positive pos) mass hf
  obtain ⟨i, value⟩ := shown_total (s := s) hf.tame hs (settled_leaves pos mass hf) hy hb
  refine ⟨_, (hd t f hf ht).trans v, value, ?_⟩
  · rw [← spots_visible bs]
    cases y with
    | none =>
      show (points s (visible bs)).test f [] = _
      rw [points_test]; simp [seen]
    | some y =>
      show Value.add (partialIntegral volume fun z => Value.mul (some (y.denote [z])) (some (f s (numbers [.atom 0] [z])))) ((points s (visible bs)).test f []) = _
      rw [points_test, show (partialIntegral volume fun z => Value.mul (some (y.denote [z])) (some (f s (numbers [.atom 0] [z])))) = some (∫ z, y.denote [z] * single f s z) from
        Convolution.partial_of_integrable i]; rfl
end
#qsym_check_axioms density_tests

/-- The integrals for the density exist at almost all numbers. -/
theorem sorted_good {α : Type} {make : Label → (ℕ → ℝ) → α} {d : Option (D α)} {e : Program} (hd : MildReads make d e []) (pos : e.nonneg = true) {M : ℝ} (hM : massValue d = some M)
    {s : Label} {ys : List Term} {fs : List Fate} {x : Sorted} (hs : sorted s ys e.leaves fs = some x) : ∀ᵐ z, ∀ p ∈ x.moving, Good p.1 p.2.denote [z] := by
  have mass : e.test one [] = some M := (hd (fun _ => some 1) one mild_one fun _ _ => rfl).symm.trans hM
  exact (sorted_sums mild_one.tame hs (settled_leaves pos mass mild_one)).good

/-! Reports on numbers, and on marked ones. -/

section
variable {e : Program} {bs : List (Term × Term)} {fs : List Fate} {x : Sorted} {y : Option Piece} {c p : Term} {M : ℝ}

private theorem mass_nonneg {α : Type} {make : Label → (ℕ → ℝ) → α} {d : Option (D α)} (hd : MildReads make d e []) (pos : e.nonneg = true) (hM : massValue d = some M) : 0 ≤ M := by
  have mass : e.test one [] = some M := (hd (fun _ => some 1) one mild_one fun _ _ => rfl).symm.trans hM
  obtain ⟨v, -⟩ := Program.settled (Program.positive pos) mass mild_one
  rw [Option.some.inj (mass.symm.trans v)]
  refine List.sum_nonneg fun r hr => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hr
  exact integral_nonneg fun v => mul_nonneg (weigh_nonneg (Program.positive pos) l hl _) zero_le_one

private theorem normal_factor (h : 0 ≤ M) (hc : c.denote [] * M = 1) : 0 < M ∧ M⁻¹ = c.denote [] :=
  have m : M ≠ 0 := fun m => by simp [m] at hc
  ⟨h.lt_of_ne' m, (eq_inv_of_mul_eq_one_left hc).symm⟩

private theorem numbers_mild {f : ℝ → ℝ} (hf : Measurable f) (hb : ∃ C, ∀ x, ‖f x‖ ≤ C) : Mild fun v x => f (number v x) :=
  ⟨fun _ => hf.comp (measurable_pi_apply 0), hb.imp fun _ h _ x => h (x 0)⟩

private theorem flagged_mild {f : D ℝ → ℝ} (hf : Measurable fun x => f (.dirac x)) (hb : ∃ C, ∀ x, ‖f (.dirac x)‖ ≤ C) : Mild fun v x => f (flagged number v x) where
  measurable v := by
    cases v with
    | nil => exact (measurable_const : Measurable fun _ : ℕ → ℝ => f .zero)
    | cons a v => exact hf.comp (measurable_pi_apply 0)
  bounded := by
    obtain ⟨C, hC⟩ := hb
    refine ⟨max C |f .zero|, fun v x => ?_⟩
    cases v with
    | nil => exact le_max_right _ _
    | cons a v => exact (hC (x 0)).trans (le_max_left _ _)

/-- A test of a program whose results are numbers. -/
private theorem plain_test {d : Option (D ℝ)} (hd : MildReads number d e []) (pos : e.nonneg = true) (hM : massValue d = some M)
    (hs : sorted [] (bs.map Prod.snd) e.leaves fs = some x) (none_ : x.failing = [])
    (hy : Found c x.moving y) (hb : Weighed c x.staying bs)
    {f : ℝ → ℝ} (hf : Measurable f) (bounded : ∃ C, ∀ x, ‖f x‖ ≤ C) :
    ∃ u, (d.bind fun a => integrate a fun x => some (f x)) = some u ∧ ((some (Uniform.Sweep.law y (visible bs))).bind fun a => integrate a fun x => some (f x)) = some (c.denote [] * u) := by
  obtain ⟨u, h1, h2, h3⟩ := density_tests hd pos hM hs hy hb (t := fun x => some (f x)) (fun _ _ => rfl) (numbers_mild hf bounded)
  refine ⟨u, h1, (reads_law y (visible bs) _ _ (numbers_mild hf bounded).tame fun _ _ => rfl).trans (h3.trans (congrArg some ?_))⟩
  rw [h2, none_]; simp [summed]

theorem density_report {d : Option (D ℝ)} (hd : MildReads number d e []) (pos : e.nonneg = true) (hM : massValue d = some M)
    (hs : sorted [] (bs.map Prod.snd) e.leaves fs = some x) (none_ : x.failing = [])
    (hy : Found c x.moving y) (hb : Weighed c x.staying bs)
    (hc : c.denote [] * M = 1) : BoundedNormalized d (some (Uniform.Sweep.law y (visible bs))) := by
  obtain ⟨m, e⟩ := normal_factor (mass_nonneg hd pos hM) hc
  refine ⟨M, m, hM, fun f hf bounded => ?_⟩
  obtain ⟨u, h1, h2⟩ := plain_test hd pos hM hs none_ hy hb hf bounded
  rw [integrate_scaleValue, h1, h2, e]; rfl

theorem density_raw {d : Option (D ℝ)} (hd : MildReads number d e []) (pos : e.nonneg = true) (hM : massValue d = some M)
    (hs : sorted [] (bs.map Prod.snd) e.leaves fs = some x) (none_ : x.failing = [])
    (hy : Found c x.moving y) (hb : Weighed c x.staying bs)
    (hc : c.denote [] = 1) : BoundedEq d (some (Uniform.Sweep.law y (visible bs))) := fun f hf bounded => by
  obtain ⟨u, h1, h2⟩ := plain_test hd pos hM hs none_ hy hb hf bounded
  rw [h1, h2, hc, one_mul]

private theorem marked_test {d : Option (D (D ℝ))} (hd : MildReads (flagged number) d e []) (pos : e.nonneg = true) (hM : massValue d = some M)
    (hs : sorted [(false, 0)] (bs.map Prod.snd) e.leaves fs = some x)
    (hy : Found c x.moving y) (hb : Weighed c x.staying bs)
    (hp : c.denote [] * summed x.failing [] = p.denote [])
    {f : D ℝ → ℝ} (hf : Measurable fun x => f (.dirac x)) (bounded : ∃ C, ∀ x, ‖f (.dirac x)‖ ≤ C) :
    ∃ u, (d.bind fun a => integrate a fun x => some (f x)) = some u ∧
      ((withFailure (some (Uniform.Sweep.law y (visible bs))) (p.denote [])).bind fun a => integrate a fun x => some (f x)) = some (c.denote [] * u) := by
  obtain ⟨u, h1, h2, h3⟩ := density_tests hd pos hM hs hy hb (t := fun x => some (f x)) (fun _ _ => rfl) (flagged_mild hf bounded)
  refine ⟨u, h1, (reads_failing y (visible bs) p _ _ (flagged_mild hf bounded).tame fun _ _ => rfl).trans ?_⟩
  show Value.add ((shown [(false, 0)] y (visible bs)).test _ []) (Value.mul (some (p.denote [])) (some _)) = _
  rw [h3, h2, hp]; rfl

theorem marked_density_report {d : Option (D (D ℝ))} (hd : MildReads (flagged number) d e []) (pos : e.nonneg = true) (hM : massValue d = some M)
    (hs : sorted [(false, 0)] (bs.map Prod.snd) e.leaves fs = some x)
    (hy : Found c x.moving y) (hb : Weighed c x.staying bs)
    (hp : c.denote [] * summed x.failing [] = p.denote []) (hc : c.denote [] * M = 1) :
    MarkedBoundedNormalized d (withFailure (some (Uniform.Sweep.law y (visible bs))) (p.denote [])) := by
  obtain ⟨m, e⟩ := normal_factor (mass_nonneg hd pos hM) hc
  refine ⟨M, m, hM, fun f hf bounded => ?_⟩
  obtain ⟨u, h1, h2⟩ := marked_test hd pos hM hs hy hb hp hf bounded
  rw [integrate_scaleValue, h1, h2, e]; rfl

theorem marked_density_raw {d : Option (D (D ℝ))} (hd : MildReads (flagged number) d e []) (pos : e.nonneg = true) (hM : massValue d = some M)
    (hs : sorted [(false, 0)] (bs.map Prod.snd) e.leaves fs = some x)
    (hy : Found c x.moving y) (hb : Weighed c x.staying bs)
    (hp : c.denote [] * summed x.failing [] = p.denote []) (hc : c.denote [] = 1) :
    MarkedBoundedEq d (withFailure (some (Uniform.Sweep.law y (visible bs))) (p.denote [])) := fun f hf bounded => by
  obtain ⟨u, h1, h2⟩ := marked_test hd pos hM hs hy hb hp hf bounded
  rw [h1, h2, hc, one_mul]
end
#qsym_check_axioms density_report
#qsym_check_axioms density_raw
#qsym_check_axioms marked_density_report
#qsym_check_axioms marked_density_raw

end QSym.Distribution.Cylinder
