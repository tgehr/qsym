import QSym.CellGrid

/-!
Means of the results of programs. A result can have both signs, but the
integral of the results exists. So the antiderivatives of a tree find it.
-/
noncomputable section
namespace QSym.Distribution.Cells
open MeasureTheory Set RealTerm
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

private theorem quotient (k : ∀ f ∈ hs, Fact.holds [] f) (hv : ratio hs M w N' v = true) : 0 < M.denote [] ∧ w.denote [] = M.denote [] * v.denote [] := by
  obtain ⟨p, a⟩ := Bool.and_eq_true_iff.1 hv
  have p := Term.evident_spec (g := .above) k p
  refine ⟨p, (Bool.or_eq_true_iff.1 a).elim (fun a => ?_) fun a => by rw [← Term.agrees_value k a, Term.times_value]⟩
  rw [Term.is_spec a]; exact (mul_div_cancel₀ _ (ne_of_gt p)).symm

theorem mean {d : Option (D ℝ)} (m : Massive d M hs) (hd : Reads number d e []) (pos : e.nonneg = true) (c : E.shows true e = true) (hw : brings hs everyone e Us N w = true)
    (hv : ratio hs M w N' v = true) : ConditionalMean d (fun x => x) (v.denote []) := by
  obtain ⟨p, q⟩ := quotient m.2 hv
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
  obtain ⟨p, q⟩ := quotient m.2 hv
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

end QSym.Distribution.Cells
