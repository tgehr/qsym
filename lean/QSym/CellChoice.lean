import QSym.CellMean

/-!
Laws of programs with finitely many results, such as the truth value of a
comparison between two draws. The share of every result is the integral of the
weights that lead to it.
-/
set_option linter.unusedSectionVars false
noncomputable section
namespace QSym.Distribution.Cells
open MeasureTheory Set RealTerm
variable [Values] [Knowledge] [Sound]
open Cylinder

/-- A result with its share of the mass, and how this is found. -/
structure Share where
  w : Term
  v : Label
  Ts : List Tree
  N : Option Names

/-- The weights of the leaves with this label, and the other leaves. -/
def sift (v : Label) : List Leaf → List (ℕ × Piece) × List Leaf
  | [] => ([], [])
  | l :: ls => bif decide (l.v = v) then ((l.k, factors .atom l.ws) :: (sift v ls).1, (sift v ls).2) else ((sift v ls).1, l :: (sift v ls).2)

/-- The leaves have these results, and the integrals times a factor are the shares. -/
def shared (hs : List Fact) (c : Term) : List Leaf → List Share → Bool
  | ls, [] => ls.isEmpty
  | ls, s :: ss => weighs hs c (sift s.v ls).1 s.Ts s.N s.w && shared hs c (sift s.v ls).2 ss

/-- Tests of a law are those of a program whose results `make` puts together, if
they are defined everywhere: a law of real numbers has a test on all of them. -/
def Meets {α : Type} (make : Label → (ℕ → ℝ) → α) (d : Option (D α)) (e : Program) (cs : List ℝ) : Prop :=
  ∀ (t : α → Option ℝ) (F : Label → (ℕ → ℝ) → ℝ), (∀ y, ∃ u, t y = some u) → Tame F → (∀ v x, t (make v x) = some (F v x)) → Obs d t (e.test F cs)

theorem mass_met {α : Type} {make : Label → (ℕ → ℝ) → α} {d : Option (D α)} {e : Program} (hd : Meets make d e []) (pos : e.nonneg = true) {ns ks : List Note} {M : Term} {W : Mass} (h : W.shows (known ns) e M = true) :
    Massive d M (W.facts M ns ks) := mass_shown (hd (fun _ => some 1) one (fun _ => ⟨_, rfl⟩) mild_one.tame fun _ _ => rfl) pos h

/-! Tests that only depend on the label. -/

private theorem leaf_constant (g : Label → ℝ) (l : Leaf) : over l.k (l.value fun v _ => g v) [] = over l.k (factors .atom l.ws).denote [] * g l.v := by
  unfold over
  rw [← integral_mul_const]
  refine integral_congr_ae (.of_forall fun u => ?_)
  show weigh l.ws _ * g l.v = (factors .atom l.ws).denote _ * g l.v
  rw [factors_value fun _ => rfl]

private theorem sift_total (g : Label → ℝ) (v : Label) : ∀ ls : List Leaf, total (fun v _ => g v) ls [] = summed (sift v ls).1 [] * g v + total (fun v _ => g v) (sift v ls).2 []
  | [] => by simp [sift, summed, total]
  | l :: ls => by
    have here : total (fun v _ => g v) (l :: ls) [] = over l.k (factors .atom l.ws).denote [] * g l.v + total (fun v _ => g v) ls [] := congrArg (· + _) (leaf_constant g l)
    unfold sift
    rw [here, sift_total g v ls]
    cases h : decide (l.v = v) with
    | true =>
      rw [of_decide_eq_true h]
      show _ = (over l.k (factors .atom l.ws).denote [] + summed (sift v ls).1 []) * g v + total (fun v _ => g v) (sift v ls).2 []
      ring
    | false =>
      show _ = summed (sift v ls).1 [] * g v + (over l.k (l.value fun v _ => g v) [] + total _ (sift v ls).2 [])
      rw [leaf_constant]; ring

/-- What a test of the shares adds up to. -/
def spent (g : Label → ℝ) : List Share → ℝ
  | [] => 0
  | s :: ss => s.w.denote [] * g s.v + spent g ss

theorem shared_total {hs : List Fact} (k : ∀ f ∈ hs, Fact.holds [] f) {c : Term} (g : Label → ℝ) : ∀ {ss : List Share} {ls : List Leaf}, shared hs c ls ss = true →
    c.denote [] * total (fun v _ => g v) ls [] = spent g ss
  | [], ls, h => by
    rw [List.isEmpty_iff.1 h]; exact mul_zero _
  | s :: ss, ls, h => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    show _ = s.w.denote [] * g s.v + spent g ss
    rw [sift_total g s.v ls, mul_add, ← mul_assoc, (weighs_spec k h1).1, shared_total k g h2]

private theorem test_label {F G : Label → ℝ} : ∀ {e : Program} {xs : List ℝ}, (∀ l ∈ e.leaves, F l.v = G l.v) → e.test (fun v _ => F v) xs = e.test (fun v _ => G v) xs
  | .point v rs, _, h => congrArg some (h _ (List.mem_singleton.2 rfl))
  | .void, _, _ => rfl
  | .scale w e, xs, h => congrArg (Value.mul _) (test_label (e := e) fun l hl => h (l.times w) (List.mem_map_of_mem hl))
  | .choose c a b, xs, h => by
    show (if c.holds xs = true then a.test _ xs else b.test _ xs) = if c.holds xs = true then a.test _ xs else b.test _ xs
    rw [test_label (e := a) fun l hl => h (l.times (Cylinder.when c)) (List.mem_append_left _ (List.mem_map_of_mem hl)), test_label (e := b) fun l hl => h (l.times (Cylinder.when (.not c))) (List.mem_append_right _ (List.mem_map_of_mem hl))]
  | .add a b, xs, h => congrArg₂ Value.add (test_label (e := a) fun l hl => h _ (List.mem_append_left _ hl)) (test_label (e := b) fun l hl => h _ (List.mem_append_right _ hl))
  | .draw w e, xs, h => by
    show partialIntegral volume _ = partialIntegral volume _
    congr 1
    exact funext fun x => congrArg (Value.mul _) (test_label (e := e) fun l hl => h (l.drawn w) (List.mem_map_of_mem hl))
  | .undefined, _, _ => rfl

/-- There are finitely many labels, so that every test of them is bounded. -/
theorem label_test {e : Program} (pos : e.nonneg = true) {M : ℝ} (mass : e.test one [] = some M) (g : Label → ℝ) : e.test (fun v _ => g v) [] = some (total (fun v _ => g v) e.leaves []) := by
  let G : Label → ℝ := fun v => if ∃ l ∈ e.leaves, l.v = v then g v else 0
  have same : ∀ l ∈ e.leaves, g l.v = G l.v := fun l hl => (if_pos ⟨l, hl, rfl⟩).symm
  have mild : Mild fun v _ => G v := ⟨fun _ => measurable_const, (e.leaves.map fun l => |g l.v|).sum, fun v _ => by
    show |if ∃ l ∈ e.leaves, l.v = v then g v else 0| ≤ _
    have pos : ∀ x ∈ e.leaves.map fun l => |g l.v|, 0 ≤ x := fun x hx => by obtain ⟨l, _, rfl⟩ := List.mem_map.1 hx; exact abs_nonneg _
    split_ifs with h
    · obtain ⟨l, hl, rfl⟩ := h
      exact List.single_le_sum pos _ (List.mem_map_of_mem (f := fun l : Leaf => |g l.v|) hl)
    · rw [abs_zero]; exact List.sum_nonneg pos⟩
  rw [test_label same, (Program.settled (Program.positive pos) mass mild).1]
  refine congrArg some (congrArg List.sum (List.map_congr_left fun l hl => ?_))
  rw [leaf_constant, leaf_constant, same l hl]

/-! The laws. -/

section
variable {α : Type} (make : Label → α)

/-- A point with its share, as it is written. -/
def placed_ (s : Share) : D α := bif s.w.is .one then .dirac (make s.v) else .scale (s.w.denote []) (.dirac (make s.v))
def listed : D α → List Share → D α
  | d, [] => d
  | d, s :: ss => listed (.add d (placed_ make s)) ss
/-- The points that have a share. -/
def chosen (ss : List Share) : D α := match ss.filter fun s => !s.w.is .zero with
  | [] => .zero
  | s :: ss => listed make (placed_ make s) ss

private theorem placed_test (s : Share) (t : α → ℝ) : integrate (placed_ make s) (fun x => some (t x)) = some (s.w.denote [] * t (make s.v)) := by
  unfold placed_
  cases h : s.w.is .one with
  | true =>
    rw [Term.is_spec h]
    show some (t (make s.v)) = some (1 * t (make s.v))
    rw [one_mul]
  | false => rfl

private theorem listed_test (t : α → ℝ) : ∀ {ss : List Share} {d : D α} {u : ℝ}, integrate d (fun x => some (t x)) = some u →
    integrate (listed make d ss) (fun x => some (t x)) = some (u + spent (fun v => t (make v)) ss)
  | [], d, u, h => h.trans (congrArg some (add_zero u).symm)
  | s :: ss, d, u, h => by
    refine (listed_test t (ss := ss) (d := .add d (placed_ make s)) (u := u + s.w.denote [] * t (make s.v)) ?_).trans (congrArg some (add_assoc _ _ _))
    show Value.add (integrate d _) (integrate (placed_ make s) _) = _
    rw [h, placed_test]; rfl

private theorem spent_visible (g : Label → ℝ) : ∀ ss : List Share, spent g (ss.filter fun s => !s.w.is .zero) = spent g ss
  | [] => rfl
  | s :: ss => by
    rw [List.filter_cons]
    split_ifs with h
    · exact congrArg (_ + ·) (spent_visible g ss)
    · have z : s.w = .zero := Term.is_spec (by simpa using h)
      show spent g (ss.filter _) = s.w.denote [] * _ + spent g ss
      rw [spent_visible g ss, z, show Term.denote [] .zero = 0 from rfl, zero_mul, zero_add]

theorem chosen_test (ss : List Share) (t : α → ℝ) : integrate (chosen make ss) (fun x => some (t x)) = some (spent (fun v => t (make v)) ss) := by
  rw [← spent_visible]
  unfold chosen
  split
  · rename_i h; rw [h]; rfl
  · rename_i s _ h; rw [h]; exact listed_test make t (placed_test make s t)
end

section
variable {α : Type} {make : Label → α} {d : Option (D α)} {e : Program} {M c p v w : Term} {hs : List Fact} {ss : List Share} {f : Share} {N N' : Option Names}

private theorem constant_tame' (g : Label → ℝ) : Tame fun v _ => g v := ⟨fun _ => measurable_const, fun v _ => ⟨|g v|, fun _ _ => le_rfl⟩⟩

/-- A test that has a value for every label, by the shares. -/
private theorem share_test (m : Massive d M hs) (w : massValue d = e.test one []) (pos : e.nonneg = true) (h : shared hs c e.leaves ss = true) {t : α → Option ℝ} {g : Label → ℝ} (ht : Obs d t (e.test (fun v _ => g v) [])) :
    ∃ u, (d.bind fun a => integrate a t) = some u ∧ c.denote [] * u = spent g ss :=
  ⟨_, ht.trans (label_test pos (w.symm.trans m.1) g), shared_total m.2 g h⟩

private theorem Meets.mass {make' : Label → (ℕ → ℝ) → α} (hd : Meets make' d e []) : massValue d = e.test one [] := hd (fun _ => some 1) one (fun _ => ⟨_, rfl⟩) mild_one.tame fun _ _ => rfl
private theorem Meets.test {make' : Label → (ℕ → ℝ) → α} (hd : Meets make' d e []) (t : α → ℝ) {g : Label → ℝ} (ht : ∀ v x, t (make' v x) = g v) : Obs d (fun x => some (t x)) (e.test (fun v _ => g v) []) :=
  hd _ _ (fun _ => ⟨_, rfl⟩) (constant_tame' g) fun v x => congrArg some (ht v x)
private theorem reads_mass {make' : Label → (ℕ → ℝ) → α} (hd : Reads make' d e []) : massValue d = e.test one [] := hd (fun _ => some 1) one mild_one.tame fun _ _ => rfl

private theorem unit_factor (k : ∀ f ∈ hs, Fact.holds [] f) (hM : M.evident hs .above = true) (hc : (c.times M).agrees hs N .one = true) : 0 < M.denote [] ∧ (M.denote [])⁻¹ = c.denote [] := by
  have one : c.denote [] * M.denote [] = 1 := by rw [← Term.times_value]; exact Term.agrees_value k hc
  exact ⟨Term.evident_spec (g := .above) k hM, (eq_inv_of_mul_eq_one_left one).symm⟩

theorem choice (m : Massive d M hs) (hd : Meets (fun v _ => make v) d e []) (pos : e.nonneg = true) (h : shared hs c e.leaves ss = true) (hM : M.evident hs .above = true) (hc : (c.times M).agrees hs N .one = true) :
    Normalized d (some (chosen make ss)) := by
  obtain ⟨p, i⟩ := unit_factor m.2 hM hc
  refine ⟨_, p, m.1, fun t => ?_⟩
  obtain ⟨u, h1, h2⟩ := share_test m hd.mass pos h (hd.test t fun _ _ => rfl)
  rw [integrate_scaleValue, h1, i]
  exact (congrArg some h2).trans (chosen_test make ss t).symm

theorem choice_raw (m : Massive d M hs) (hd : Meets (fun v _ => make v) d e []) (pos : e.nonneg = true) (h : shared hs .one e.leaves ss = true) : TotalEq d (some (chosen make ss)) := fun t => by
  obtain ⟨u, h1, h2⟩ := share_test m hd.mass pos h (hd.test t fun _ _ => rfl)
  rw [h1]
  exact (congrArg some ((one_mul u).symm.trans h2)).trans (chosen_test make ss t).symm

/-! Marked results. The failures come last, or there are none. -/

private theorem spent_append (g : Label → ℝ) (f : Share) : ∀ ss : List Share, spent g (ss ++ [f]) = spent g ss + f.w.denote [] * g f.v
  | [] => (add_comm _ _)
  | _ :: ss => (congrArg (_ + ·) (spent_append g f ss)).trans (add_assoc _ _ _).symm

private theorem failure_test (a : D α) (q : ℝ) (t : D α → ℝ) : ((withFailure (some a) q).bind fun b => integrate b fun x => some (t x)) =
    Value.add (integrate a fun x => some (t (.dirac x))) (some (q * t .zero)) := by
  unfold withFailure
  rw [integrate_addValue, MixtureObservation.bind_test (some a) _ _]; rfl

/-- The label of a success is not empty. -/
def marks (ss : List Share) : Bool := ss.all fun s => !s.v.isEmpty

private theorem marked_test {t : D α → ℝ} : ∀ {ss : List Share}, marks ss = true → spent (fun v => t (flagged (fun v _ => make v) v fun _ => 0)) ss = spent (fun v => t (.dirac (make v))) ss
  | [], _ => rfl
  | s :: ss, h => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    have h1 : (!s.v.isEmpty) = true := h1
    show s.w.denote [] * t (flagged _ s.v _) + _ = s.w.denote [] * t _ + _
    rw [marked_test h2]
    cases hv : s.v with
    | nil => rw [hv] at h1; cases h1
    | cons a v => rfl

private theorem marked_shares (hm : (marks ss && f.v.isEmpty) = true) (t : D α → ℝ) :
    ((withFailure (some (chosen make ss)) (f.w.denote [])).bind fun b => integrate b fun x => some (t x)) = some (spent (fun v => t (flagged (fun v _ => make v) v fun _ => 0)) (ss ++ [f])) := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hm
  rw [failure_test, chosen_test make ss fun x => t (.dirac x), spent_append, marked_test h1, List.isEmpty_iff.1 h2]; rfl

variable {d : Option (D (D α))}

private theorem flagged_constant (t : D α → ℝ) (v : Label) (x : ℕ → ℝ) : t (flagged (fun v _ => make v) v x) = t (flagged (fun v _ => make v) v fun _ => 0) := by cases v <;> rfl

theorem marked_choice (m : Massive d M hs) (hd : Reads (flagged fun v _ => make v) d e []) (pos : e.nonneg = true) (hm : (marks ss && f.v.isEmpty) = true) (h : shared hs c e.leaves (ss ++ [f]) = true)
    (hM : M.evident hs .above = true) (hc : (c.times M).agrees hs N .one = true) : Normalized d (withFailure (some (chosen make ss)) (f.w.denote [])) := by
  obtain ⟨p, i⟩ := unit_factor m.2 hM hc
  refine ⟨_, p, m.1, fun t => ?_⟩
  obtain ⟨u, h1, h2⟩ := share_test m (reads_mass hd) pos h (hd (fun x => some (t x)) _ (constant_tame' fun v => t (flagged (fun v _ => make v) v fun _ => 0)) fun v x => congrArg some (flagged_constant t v x))
  rw [integrate_scaleValue, h1, i]
  exact (congrArg some h2).trans (marked_shares hm t).symm

theorem marked_choice_raw (m : Massive d M hs) (hd : Reads (flagged fun v _ => make v) d e []) (pos : e.nonneg = true) (hm : (marks ss && f.v.isEmpty) = true) (h : shared hs .one e.leaves (ss ++ [f]) = true) :
    TotalEq d (withFailure (some (chosen make ss)) (f.w.denote [])) := fun t => by
  obtain ⟨u, h1, h2⟩ := share_test m (reads_mass hd) pos h (hd (fun x => some (t x)) _ (constant_tame' fun v => t (flagged (fun v _ => make v) v fun _ => 0)) fun v x => congrArg some (flagged_constant t v x))
  rw [h1]
  exact (congrArg some ((one_mul u).symm.trans h2)).trans (marked_shares hm t).symm
end

/-! Means. -/

/-- The values of a score at the results, times the shares. -/
def dot : List Share → List Term → Term
  | s :: ss, x :: xs => (s.w.times x).plus (dot ss xs)
  | _, _ => .zero
def amount : List Share → Term
  | [] => .zero
  | s :: ss => s.w.plus (amount ss)

section
variable {α : Type} {make : Label → α} {e : Program} {M c K w v : Term} {hs : List Fact} {ss : List Share} {f : Share} {N N' : Option Names} {score : α → ℝ} {xs : List Term}

private theorem dot_value : ∀ {ss : List Share} {xs : List Term}, (ss.map fun s => score (make s.v)) = xs.map (Term.denote []) → (dot ss xs).denote [] = spent (fun v => score (make v)) ss
  | [], [], _ => rfl
  | s :: ss, x :: xs, h => by
    obtain ⟨h1, h2⟩ := List.cons.inj h
    show ((s.w.times x).plus (dot ss xs)).denote [] = s.w.denote [] * score (make s.v) + spent _ ss
    rw [Term.plus_value, Term.times_value, dot_value h2, ← h1]
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

private theorem amount_value : ∀ ss : List Share, (amount ss).denote [] = spent (fun _ => 1) ss
  | [] => rfl
  | s :: ss => by
    show (s.w.plus (amount ss)).denote [] = s.w.denote [] * 1 + spent _ ss
    rw [Term.plus_value, amount_value ss, mul_one]

theorem choice_mean {d : Option (D α)} (m : Massive d M hs) (hd : Meets (fun v _ => make v) d e []) (pos : e.nonneg = true) (h : shared hs c e.leaves ss = true) (hM : M.evident hs .above = true) (hc : (c.times M).agrees hs N .one = true)
    (hx : (ss.map fun s => score (make s.v)) = xs.map (Term.denote [])) (hv : (dot ss xs).agrees hs N' v = true) : ConditionalMean d score (v.denote []) := by
  obtain ⟨p, i⟩ := unit_factor m.2 hM hc
  obtain ⟨u, h1, h2⟩ := share_test m hd.mass pos h (hd.test score fun _ _ => rfl)
  refine ⟨_, p, m.1, h1.trans (congrArg some ?_)⟩
  rw [← Term.agrees_value m.2 hv, dot_value hx, ← h2, ← i, mul_inv_cancel_left₀ (ne_of_gt p)]

theorem choice_moment {d : Option (D α)} (m : Massive d M hs) (hd : Meets (fun v _ => make v) d e []) (pos : e.nonneg = true) (h : shared hs .one e.leaves ss = true)
    (hx : (ss.map fun s => score (make s.v)) = xs.map (Term.denote [])) (hv : (dot ss xs).agrees hs N' v = true) : RawIntegral d score (v.denote []) := by
  obtain ⟨u, h1, h2⟩ := share_test m hd.mass pos h (hd.test score fun _ _ => rfl)
  refine h1.trans (congrArg some ?_)
  rw [← Term.agrees_value m.2 hv, dot_value hx, ← h2]; exact (one_mul u).symm

/-! Marked results have the mean of the successes. -/

private theorem success_tests (d : Option (D (D α))) (f : α → ℝ) : ((bindValue d (some some)).bind fun a => integrate a fun x => some (f x)) =
    d.bind fun a => integrate a fun b => integrate b fun x => some (f x) := MixtureObservation.bind_test d some _

/-- Failures count nothing. -/
private def passed (g : Label → ℝ) : Label → ℝ
  | [] => 0
  | v => g v

private theorem passed_test (score : α → ℝ) (v : Label) (x : ℕ → ℝ) : (integrate (flagged (fun v _ => make v) v x) fun y => some (score y)) = some (passed (fun v => score (make v)) v) := by cases v <;> rfl

private theorem passed_spent (g : Label → ℝ) (hm : (marks ss && f.v.isEmpty) = true) : spent (passed g) (ss ++ [f]) = spent g ss := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hm
  rw [spent_append, List.isEmpty_iff.1 h2, show passed g [] = 0 from rfl, mul_zero, add_zero]
  clear hm h2
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h1
    have h1 : (!s.v.isEmpty) = true := h1
    show s.w.denote [] * passed g s.v + _ = s.w.denote [] * g s.v + _
    rw [ih h2]
    cases hv : s.v with
    | nil => rw [hv] at h1; cases h1
    | cons a v => rfl

private theorem success_test {d : Option (D (D α))} (m : Massive d M hs) (hd : Reads (flagged fun v _ => make v) d e []) (pos : e.nonneg = true) (hm : (marks ss && f.v.isEmpty) = true) (h : shared hs c e.leaves (ss ++ [f]) = true) (score : α → ℝ) :
    ∃ u, ((bindValue d (some some)).bind fun a => integrate a fun x => some (score x)) = some u ∧ c.denote [] * u = spent (fun v => score (make v)) ss := by
  obtain ⟨u, h1, h2⟩ := share_test m (reads_mass hd) pos h (hd (fun b => integrate b fun y => some (score y)) _ (constant_tame' (passed fun v => score (make v))) (passed_test score))
  exact ⟨u, (success_tests d score).trans h1, h2.trans (passed_spent _ hm)⟩

theorem marked_choice_mean {d : Option (D (D α))} (m : Massive d M hs) (hd : Reads (flagged fun v _ => make v) d e []) (pos : e.nonneg = true) (hm : (marks ss && f.v.isEmpty) = true) (h : shared hs c e.leaves (ss ++ [f]) = true)
    (hM : M.evident hs .above = true) (hc : (c.times M).agrees hs N .one = true) (hx : (ss.map fun s => score (make s.v)) = xs.map (Term.denote [])) (hw : ((amount ss).agrees hs N₁ K && (dot ss xs).agrees hs N₂ w) = true) (hv : ratio hs K w N' v = true) :
    ConditionalMean (bindValue d (some some)) score (v.denote []) := by
  obtain ⟨p, i⟩ := unit_factor m.2 hM hc
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 hw
  obtain ⟨q, r⟩ := ratio_value m.2 hv
  obtain ⟨u, h1, h2⟩ := success_test m hd pos hm h score
  obtain ⟨u', h1', h2'⟩ := success_test m hd pos hm h fun _ => 1
  have back : ∀ {x y : ℝ}, c.denote [] * x = y → x = M.denote [] * y := fun e => by rw [← e, ← i, mul_inv_cancel_left₀ (ne_of_gt p)]
  refine ⟨M.denote [] * K.denote [], mul_pos p q, h1'.trans (congrArg some ?_), h1.trans (congrArg some ?_)⟩
  · rw [back h2', ← amount_value, Term.agrees_value m.2 a]
  · rw [back h2, ← dot_value hx, Term.agrees_value m.2 b, r, mul_assoc]

theorem marked_choice_moment {d : Option (D (D α))} (m : Massive d M hs) (hd : Reads (flagged fun v _ => make v) d e []) (pos : e.nonneg = true) (hm : (marks ss && f.v.isEmpty) = true) (h : shared hs .one e.leaves (ss ++ [f]) = true)
    (hx : (ss.map fun s => score (make s.v)) = xs.map (Term.denote [])) (hv : (dot ss xs).agrees hs N' v = true) : RawIntegral (bindValue d (some some)) score (v.denote []) := by
  obtain ⟨u, h1, h2⟩ := success_test m hd pos hm h score
  refine h1.trans (congrArg some ?_)
  rw [← Term.agrees_value m.2 hv, dot_value hx, ← h2]; exact (one_mul u).symm
end
#qsym_check_axioms choice_mean
#qsym_check_axioms choice_moment
#qsym_check_axioms marked_choice_mean
#qsym_check_axioms marked_choice_moment
#qsym_check_axioms choice
#qsym_check_axioms choice_raw
#qsym_check_axioms marked_choice
#qsym_check_axioms marked_choice_raw

end QSym.Distribution.Cells
