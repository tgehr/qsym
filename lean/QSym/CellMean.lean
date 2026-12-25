import QSym.CellGrid

/-!
Means of the results of programs. A result can have both signs, but the
integral of the results exists. So the antiderivatives of a tree find it.
-/
set_option linter.unusedSectionVars false
noncomputable section
namespace QSym.Distribution.Cells
open MeasureTheory Set RealTerm
variable [Values] [Knowledge] [Sound]
open Cylinder

/-- The results of the leaves that are kept, times the weights. Each leaf has one of them. -/
def results (keep : Label → Bool) : List Leaf → Option (List (ℕ × Piece))
  | [] => some []
  | l :: ls => if keep l.v then match l.rs with
      | [r] => (results keep ls).map ((l.k, .mul (.term r) (factors .atom l.ws)) :: ·)
      | _ => none
    else results keep ls

/-- The weights of the leaves that are kept. -/
def remaining (keep : Label → Bool) : List Leaf → List (ℕ × Piece)
  | [] => []
  | l :: ls => if keep l.v then (l.k, factors .atom l.ws) :: remaining keep ls else remaining keep ls

private theorem own_factors (ws : List (ℕ × Piece)) (vs : List ℝ) : (factors .atom ws).denote vs = weigh ws vs := factors_value (fun _ => rfl) ws

theorem results_spec {keep : Label → Bool} : ∀ {ls : List Leaf} {ds : List (ℕ × Piece)}, results keep ls = some ds → (∀ l ∈ ls, Good l.k (l.value (kept keep (some 0))) []) →
    total (kept keep (some 0)) ls [] = summed ds [] ∧ ∀ d ∈ ds, Good d.1 d.2.denote []
  | [], ds, h, _ => by cases h; exact ⟨rfl, fun _ h => absurd h List.not_mem_nil⟩
  | l :: ls, ds, h, g => by
    unfold results at h
    have value : total (kept keep (some 0)) (l :: ls) [] = over l.k (l.value (kept keep (some 0))) [] + total (kept keep (some 0)) ls [] := rfl
    split_ifs at h with k
    · split at h
      · rename_i r hr
        obtain ⟨ds, h', rfl⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨i, j⟩ := results_spec h' fun m hm => g m (List.mem_cons_of_mem _ hm)
        have same : l.value (kept keep (some 0)) = (Piece.mul (.term r) (factors .atom l.ws)).denote := funext fun vs => by
          show weigh l.ws vs * kept keep (some 0) l.v (numbers l.rs vs) = r.denote vs * (factors .atom l.ws).denote vs
          rw [own_factors, hr, mul_comm]; unfold kept; rw [if_pos k]; rfl
        rw [value, i, same]
        refine ⟨rfl, fun d hd => ?_⟩
        rcases List.mem_cons.1 hd with rfl | hd
        · exact same ▸ g l (List.mem_cons_self ..)
        · exact j d hd
      · cases h
    · obtain ⟨i, j⟩ := results_spec h fun m hm => g m (List.mem_cons_of_mem _ hm)
      rw [value, i, show over l.k (l.value (kept keep (some 0))) [] = 0 from ?_, zero_add]
      · exact ⟨rfl, j⟩
      · refine integral_eq_zero_of_ae (.of_forall fun u => ?_)
        show weigh l.ws _ * kept keep (some 0) l.v _ = 0
        unfold kept
        rw [if_neg k, mul_zero]

theorem remaining_total (keep : Label → Bool) : ∀ ls : List Leaf, total (kept keep none) ls [] = summed (remaining keep ls) []
  | [] => rfl
  | l :: ls => by
    show over l.k (l.value (kept keep none)) [] + total (kept keep none) ls [] = _
    rw [remaining_total keep ls, show remaining keep (l :: ls) = if keep l.v then (l.k, factors .atom l.ws) :: remaining keep ls else remaining keep ls from rfl]
    split_ifs with k
    · show _ = over l.k _ [] + summed (remaining keep ls) []
      congr 1
      refine integral_congr_ae (.of_forall fun u => ?_)
      show weigh l.ws _ * kept keep none l.v _ = (factors .atom l.ws).denote _
      rw [own_factors]; unfold kept; rw [if_pos k, mul_one]
    · rw [show over l.k (l.value (kept keep none)) [] = 0 from ?_, zero_add]
      refine integral_eq_zero_of_ae (.of_forall fun u => ?_)
      show weigh l.ws _ * kept keep none l.v _ = 0
      unfold kept
      rw [if_neg k, mul_zero]

/-- The integral of the results is this number. -/
def brings (hs : List Fact) (keep : Label → Bool) (e : Program) (Ts : List Tree) (N : Option Names) (v : Term) : Bool :=
  match (results keep e.leaves).bind fun ds => values hs ds Ts with
  | some s => s.agrees hs N v
  | none => false

theorem brings_value {hs : List Fact} (k : ∀ f ∈ hs, Fact.holds [] f) {keep : Label → Bool} {e : Program} {Ts : List Tree} {N : Option Names} {v : Term}
    (g : ∀ l ∈ e.leaves, Good l.k (l.value (kept keep (some 0))) []) (h : brings hs keep e Ts N v = true) : total (kept keep (some 0)) e.leaves [] = v.denote [] := by
  unfold brings at h
  split at h
  · rename_i s hs
    obtain ⟨ds, hd, hs⟩ := Option.bind_eq_some_iff.1 hs
    obtain ⟨t, g⟩ := results_spec hd g
    rw [t, (values_spec k (fun d hd => .inr (g d hd)) hs).1, Term.agrees_value k h]
  · cases h

section
variable {e : Program} {M v w : Term} {Us : List Tree} {N N' : Option Names} {hs : List Fact} {E : Evidence}

private theorem kept_slow (keep : Label → Bool) : Slow true (kept keep (some 0)) ∧ Slow true (kept keep none) := by
  have one : ∀ x : ℕ → ℝ, (1 : ℝ) ≤ 1 + |x 0| := fun x => le_add_of_nonneg_right (abs_nonneg _)
  refine ⟨⟨(kept_tame keep _).measurable, 1, fun v x => ?_⟩, (kept_tame keep _).measurable, 1, fun v x => ?_⟩
  · show |if keep v = true then x 0 else 0| ≤ 1 * (1 + |x 0|)
    rw [one_mul]; split
    · exact le_add_of_nonneg_left zero_le_one
    · rw [abs_zero]; exact zero_le_one.trans (one x)
  · show |if keep v = true then (1 : ℝ) else 0| ≤ 1 * (1 + |x 0|)
    rw [one_mul]; split
    · rw [abs_one]; exact one x
    · rw [abs_zero]; exact zero_le_one.trans (one x)

/-- The integral of the result. -/
private theorem first_test {α : Type} {make : Label → (ℕ → ℝ) → α} {d : Option (D α)} (k : ∀ f ∈ hs, Fact.holds [] f) (hd : Reads make d e []) (pos : e.nonneg = true) (c : E.shows true e = true) {keep : Label → Bool}
    (hw : brings hs keep e Us N w = true) {t : α → Option ℝ} (ht : ∀ v x, t (make v x) = some (kept keep (some 0) v x)) : (d.bind fun a => integrate a t) = some (w.denote []) := by
  obtain ⟨f, g⟩ := exist (Program.positive pos) (kept_slow keep).1 c
  exact ((hd t _ (kept_tame _ _) ht).trans (Program.test_total e [] f)).trans (congrArg some (brings_value k g hw))

/-- A mean is a quotient by a positive number, by its form or by a comparison. -/
def ratio (hs : List Fact) (M w : Term) (N : Option Names) (v : Term) : Bool := M.evident hs .above && (v.is (.div w M) || (M.times v).agrees hs N w)

theorem ratio_value (k : ∀ f ∈ hs, Fact.holds [] f) (hv : ratio hs M w N' v = true) : 0 < M.denote [] ∧ w.denote [] = M.denote [] * v.denote [] := by
  obtain ⟨p, a⟩ := Bool.and_eq_true_iff.1 hv
  have p := Term.evident_spec (g := .above) k p
  refine ⟨p, (Bool.or_eq_true_iff.1 a).elim (fun a => ?_) fun a => by rw [← Term.agrees_value k a, Term.times_value]⟩
  rw [Term.is_spec a]; exact (mul_div_cancel₀ _ (ne_of_gt p)).symm

theorem mean {d : Option (D ℝ)} (m : Massive d M hs) (hd : Reads number d e []) (pos : e.nonneg = true) (c : E.shows true e = true) (hw : brings hs everyone e Us N w = true)
    (hv : ratio hs M w N' v = true) : ConditionalMean d (fun x => x) (v.denote []) := by
  obtain ⟨p, q⟩ := ratio_value m.2 hv
  exact ⟨_, p, m.1, q ▸ first_test m.2 hd pos c hw fun _ _ => rfl⟩

theorem moment {d : Option (D ℝ)} (k : ∀ f ∈ hs, Fact.holds [] f) (hd : Reads number d e []) (pos : e.nonneg = true) (c : E.shows true e = true) (hw : brings hs everyone e Us N w = true) :
    RawIntegral d (fun x => x) (w.denote []) := first_test k hd pos c hw fun _ _ => rfl

private theorem success_tests (d : Option (D (D ℝ))) (f : ℝ → ℝ) : ((bindValue d (some some)).bind fun a => integrate a fun x => some (f x)) =
    d.bind fun a => integrate a fun b => integrate b fun x => some (f x) := MixtureObservation.bind_test d some _

/-- The mass of the successes is this number, and these are facts. -/
def Kept (e : Program) (M : Term) (hs : List Fact) : Prop := summed (remaining succeeds e.leaves) [] = M.denote [] ∧ ∀ f ∈ hs, Fact.holds [] f

theorem kept_value {ns ks : List Note} {W : Weight} (h : W.shows (known ns) (remaining succeeds e.leaves) M = true) : Kept e M (signed W.positive M ns ks) := Weight.spec h ks

theorem marked_mean {d : Option (D (D ℝ))} (m : Kept e M hs) (hd : Reads (flagged number) d e []) (pos : e.nonneg = true) (c : E.shows true e = true)
    (hw : brings hs succeeds e Us N w = true) (hv : ratio hs M w N' v = true) : ConditionalMean (bindValue d (some some)) (fun x => x) (v.denote []) := by
  obtain ⟨p, q⟩ := ratio_value m.2 hv
  refine ⟨_, p, (success_tests d fun _ => 1).trans ?_, (success_tests d fun x => x).trans (q ▸ first_test m.2 hd pos c hw fun v x => by cases v <;> rfl)⟩
  exact ((hd _ (kept succeeds none) (kept_tame _ _) fun v x => by cases v <;> rfl).trans (Program.test_total e [] (exist (Program.positive pos) (kept_slow succeeds).2 c).1)).trans
    (congrArg some ((remaining_total succeeds _).trans m.1))

theorem marked_moment {d : Option (D (D ℝ))} (k : ∀ f ∈ hs, Fact.holds [] f) (hd : Reads (flagged number) d e []) (pos : e.nonneg = true) (c : E.shows true e = true)
    (hw : brings hs succeeds e Us N w = true) : RawIntegral (bindValue d (some some)) (fun x => x) (w.denote []) :=
  (success_tests d fun x => x).trans (first_test k hd pos c hw fun v x => by cases v <;> rfl)
end
#qsym_check_axioms mean
#qsym_check_axioms moment
#qsym_check_axioms marked_mean
#qsym_check_axioms marked_moment

/-! By the density. It can be known where the integral of the results over the draws is not elementary. -/

/-- The points, times their masses. -/
def located : List (Term × Term) → Term
  | [] => .zero
  | b :: bs => (b.1.times b.2).plus (located bs)

/-- The integral of a number with the density that is shown, and the points. -/
def centred (hs : List Fact) (y : Option Piece) (T : Tree) (bs : List (Term × Term)) : Option Term := match y with
  | none => some (located bs)
  | some y => (T.value (.mul (.term (.atom 0)) y) 1 hs none none).map fun v => v.plus (located bs)

private theorem good_one {h : List ℝ → ℝ} {xs : List ℝ} (i : Integrable fun y => h (y :: xs)) : Good 1 h xs ∧ over 1 h xs = ∫ y, h (y :: xs) := by
  have same : (fun v : Fin 1 → ℝ => h (List.ofFn v ++ xs)) = (fun y => h (y :: xs)) ∘ MeasurableEquiv.funUnique (Fin 1) ℝ := funext fun v => by
    show h _ = h (v default :: xs)
    rw [List.ofFn_succ, List.ofFn_zero]; rfl
  have g : Good 1 h xs := by
    unfold Good; rw [same]
    exact ((volume_preserving_funUnique (Fin 1) ℝ).integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 i
  exact ⟨g, (peel g).2.2.trans (integral_congr_ae (.of_forall fun y => over_zero h _))⟩

private theorem centred_value {hs : List Fact} (k : ∀ f ∈ hs, Fact.holds [] f) {y : Option Piece} {T : Tree} {bs : List (Term × Term)} {v : Term} (i : Integrable fun z => seen y z * z)
    (h : centred hs y T bs = some v) : v.denote [] = (∫ z, seen y z * z) + (located bs).denote [] := by
  cases y with
  | none =>
    cases h
    rw [show (∫ z, seen none z * z) = 0 from (integral_congr_ae (.of_forall fun z => zero_mul z)).trans (integral_zero ℝ ℝ), zero_add]
  | some y =>
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 h
    have same : (fun z => (Piece.mul (.term (.atom 0)) y).denote [z]) = fun z => seen (some y) z * z := funext fun z => mul_comm z _
    obtain ⟨g, o⟩ := good_one (h := (Piece.mul (.term (.atom 0)) y).denote) (xs := []) (same ▸ i)
    rw [Term.plus_value, ← (Tree.total hu (.inr g) k).2, o, same]

private theorem located_value {keep : Label → Bool} {s : Label} (ks : keep s = true) : ∀ bs : List (Term × Term), spots (kept keep (some 0)) s bs = (located bs).denote []
  | [] => rfl
  | b :: bs => by
    show b.1.denote [] * kept keep (some 0) s (numbers [b.2] []) + spots _ s bs = ((b.1.times b.2).plus (located bs)).denote []
    rw [located_value ks bs, Term.plus_value, Term.times_value, show kept keep (some 0) s (numbers [b.2] []) = b.2.denote [] from if_pos ks]

section
variable {e : Program} {bs : List (Term × Term)} {fs : List Fate} {x : Sorted} {y : Option Piece} {c K M v w : Term} {N N' : Option Names}
  {hs : List Fact} {G : Grid} {ts : List (List Tree × Option Names)} {E : Evidence} {T : Tree} {s : Label} {keep : Label → Bool}

private theorem spread_total (k : ∀ f ∈ hs, Fact.holds [] f) (pos : e.nonneg = true) {m : ℝ} (mass : e.test one [] = some m) (ev : E.shows true e = true) (h : sorted s (bs.map Prod.snd) e.leaves fs = some x)
    (ks : keep s = true) (lost : keep [] = false ∨ x.failing = []) (hy : dense hs c x.moving y G = true) (hb : massive hs c x.staying ts bs = true) (hw : ((centred hs y T bs).any fun u => u.agrees hs N v) = true) :
    c.denote [] * total (kept keep (some 0)) e.leaves [] = v.denote [] := by
  have good := (exist (Program.positive pos) (kept_slow keep).1 ev).2
  have masses := (Program.settled (Program.positive pos) mass mild_one).2
  have dense_ := dense_spec k (sorted_sums mild_one.tame h (settled_leaves pos mass mild_one)).good hy
  obtain ⟨i, e⟩ := shown_total (s := s) (kept_tame keep _) h (fun l hl => ⟨weigh_nonneg (Program.positive pos) l hl, masses l hl, good l hl⟩) dense_ (massive_spec k hb)
  have id : ∀ z, single (kept keep (some 0)) s z = z := fun z => if_pos ks
  simp only [id] at i e
  cases hu : centred hs y T bs with
  | none => rw [hu] at hw; cases hw
  | some u =>
    rw [hu] at hw
    rw [← Term.agrees_value k (show u.agrees hs N v = true from hw), centred_value k i hu, e, located_value ks]
    rcases lost with l | l
    · rw [show kept keep (some 0) [] (numbers [] []) = 0 from if_neg (by rw [l]; exact Bool.false_ne_true), mul_zero, add_zero]
    · rw [l]; simp [summed]

private theorem raw_test {α : Type} {make : Label → (ℕ → ℝ) → α} {d : Option (D α)} (hd : Reads make d e []) (pos : e.nonneg = true) (ev : E.shows true e = true) {t : α → Option ℝ}
    (ht : ∀ v x, t (make v x) = some (kept keep (some 0) v x)) : (d.bind fun a => integrate a t) = some (total (kept keep (some 0)) e.leaves []) :=
  (hd t _ (kept_tame _ _) ht).trans (Program.test_total e [] (exist (Program.positive pos) (kept_slow keep).1 ev).1)

private theorem mass_test {α : Type} {make : Label → (ℕ → ℝ) → α} {d : Option (D α)} (m : Massive d M hs) (hd : Reads make d e []) : e.test one [] = some (M.denote []) :=
  (hd (fun _ => some 1) one mild_one.tame fun _ _ => rfl).symm.trans m.1

theorem spread_moment {d : Option (D ℝ)} (m : Massive d M hs) (hd : Reads number d e []) (pos : e.nonneg = true) (ev : E.shows true e = true) (h : sorted [] (bs.map Prod.snd) e.leaves fs = some x) (none_ : x.failing = [])
    (hy : dense hs .one x.moving y G = true) (hb : massive hs .one x.staying ts bs = true) (hw : ((centred hs y T bs).any fun u => u.agrees hs N v) = true) : RawIntegral d (fun x => x) (v.denote []) :=
  (raw_test (keep := everyone) hd pos ev fun _ _ => rfl).trans (congrArg some ((one_mul _).symm.trans (spread_total (keep := everyone) m.2 pos (mass_test m hd) ev h rfl (.inr none_) hy hb hw)))

theorem spread_mean {d : Option (D ℝ)} (m : Massive d M hs) (hd : Reads number d e []) (pos : e.nonneg = true) (ev : E.shows true e = true) (h : sorted [] (bs.map Prod.snd) e.leaves fs = some x) (none_ : x.failing = [])
    (hy : dense hs c x.moving y G = true) (hb : massive hs c x.staying ts bs = true) (hw : ((centred hs y T bs).any fun u => u.agrees hs N v) = true) (hM : M.evident hs .above = true) (hc : (c.times M).agrees hs N' .one = true) :
    ConditionalMean d (fun x => x) (v.denote []) := by
  have one : c.denote [] * M.denote [] = 1 := by rw [← Term.times_value]; exact Term.agrees_value m.2 hc
  refine ⟨_, Term.evident_spec (g := .above) m.2 hM, m.1, (raw_test (keep := everyone) hd pos ev fun _ _ => rfl).trans (congrArg some ?_)⟩
  rw [← spread_total (keep := everyone) m.2 pos (mass_test m hd) ev h rfl (.inr none_) hy hb hw, ← mul_assoc, mul_comm (M.denote []), one, one_mul]

theorem marked_spread_moment {d : Option (D (D ℝ))} (m : Massive d M hs) (hd : Reads (flagged number) d e []) (pos : e.nonneg = true) (ev : E.shows true e = true) (h : sorted [(false, 0)] (bs.map Prod.snd) e.leaves fs = some x)
    (hy : dense hs .one x.moving y G = true) (hb : massive hs .one x.staying ts bs = true) (hw : ((centred hs y T bs).any fun u => u.agrees hs N v) = true) : RawIntegral (bindValue d (some some)) (fun x => x) (v.denote []) :=
  (success_tests d fun x => x).trans ((raw_test (keep := succeeds) hd pos ev fun v x => by cases v <;> rfl).trans
    (congrArg some ((one_mul _).symm.trans (spread_total (keep := succeeds) m.2 pos (mass_test m hd) ev h rfl (.inl rfl) hy hb hw))))

theorem marked_spread_mean {d : Option (D (D ℝ))} (m : Massive d M hs) (hd : Reads (flagged number) d e []) (pos : e.nonneg = true) (ev : E.shows true e = true) (h : sorted [(false, 0)] (bs.map Prod.snd) e.leaves fs = some x)
    (hy : dense hs c x.moving y G = true) (hb : massive hs c x.staying ts bs = true) (hw : ((centred hs y T bs).any fun u => u.agrees hs N w) = true)
    {t : List Tree × Option Names} (hK : weighs hs c (remaining succeeds e.leaves) t.1 t.2 K = true) (hc : (c.evident hs .above && K.evident hs .above) = true) (hv : (K.times v).agrees hs N' w = true) :
    ConditionalMean (bindValue d (some some)) (fun x => x) (v.denote []) := by
  obtain ⟨hc, hk⟩ := Bool.and_eq_true_iff.1 hc
  have pc : 0 < c.denote [] := Term.evident_spec (g := .above) m.2 hc
  have pk : 0 < K.denote [] := Term.evident_spec (g := .above) m.2 hk
  have mass := (weighs_spec m.2 hK).1
  have r : 0 < summed (remaining succeeds e.leaves) [] := pos_of_mul_pos_right (mass.symm ▸ pk) pc.le
  refine ⟨_, r, (success_tests d fun _ => 1).trans ?_, (success_tests d fun x => x).trans ((raw_test (keep := succeeds) hd pos ev fun v x => by cases v <;> rfl).trans (congrArg some ?_))⟩
  · exact ((hd _ (kept succeeds none) (kept_tame _ _) fun v x => by cases v <;> rfl).trans (Program.test_total e [] (exist (Program.positive pos) (kept_slow succeeds).2 ev).1)).trans
      (congrArg some (remaining_total succeeds _))
  · refine mul_left_cancel₀ (ne_of_gt pc) ?_
    rw [spread_total (keep := succeeds) m.2 pos (mass_test m hd) ev h rfl (.inl rfl) hy hb hw, ← Term.agrees_value m.2 hv, Term.times_value, ← mass, mul_assoc]
end
#qsym_check_axioms spread_mean
#qsym_check_axioms spread_moment
#qsym_check_axioms marked_spread_mean
#qsym_check_axioms marked_spread_moment

end QSym.Distribution.Cells
