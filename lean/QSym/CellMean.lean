import QSym.CellGrid

/-!
Means of the results of programs whose draws are bounded. The part of a result
that is not negative and that of its negation are integrated by trees, as the
weights are.
-/
noncomputable section
namespace QSym.Distribution.Cells
open MeasureTheory Set RealTerm
open Cylinder

/-- A result where it is not negative, or its negation where it is not positive, times the weights. -/
def half (up : Bool) (r : Term) (ws : List (ℕ × Piece)) : Piece :=
  .mask (if up then .le .zero r else .le r .zero) (.mul (.term (if up then r else r.negate)) (factors .atom ws))

/-- These functions for the leaves that are kept. Each has one result. -/
def halves (keep : Label → Bool) (up : Bool) : List Leaf → Option (List (ℕ × Piece))
  | [] => some []
  | l :: ls => if keep l.v then match l.rs with
      | [r] => (halves keep up ls).map ((l.k, half up r l.ws) :: ·)
      | _ => none
    else halves keep up ls

/-- The weights of the leaves that are kept. -/
def remaining (keep : Label → Bool) : List Leaf → List (ℕ × Piece)
  | [] => []
  | l :: ls => if keep l.v then (l.k, factors .atom l.ws) :: remaining keep ls else remaining keep ls

private theorem own_factors (ws : List (ℕ × Piece)) (vs : List ℝ) : (factors .atom ws).denote vs = weigh ws vs := factors_value (fun _ => rfl) ws

private theorem half_value (r : Term) (ws : List (ℕ × Piece)) (vs : List ℝ) : (half true r ws).denote vs - (half false r ws).denote vs = weigh ws vs * r.denote vs := by
  show (if decide ((0 : ℝ) ≤ r.denote vs) = true then r.denote vs * _ else 0) - (if decide (r.denote vs ≤ (0 : ℝ)) = true then r.negate.denote vs * _ else 0) = _
  rw [own_factors, Term.negate_value]
  simp only [decide_eq_true_eq]
  split_ifs with h k k
  · rw [le_antisymm k h]; ring
  · ring
  · ring
  · exact absurd (le_of_not_le h) k

theorem halves_nonneg {keep : Label → Bool} {up : Bool} : ∀ {ls : List Leaf} {ps : List (ℕ × Piece)}, halves keep up ls = some ps →
    (∀ d ∈ remaining keep ls, ∀ xs, 0 ≤ d.2.denote xs) → ∀ d ∈ ps, ∀ xs, 0 ≤ d.2.denote xs
  | [], ps, h, _ => by cases h; exact fun _ hd => absurd hd List.not_mem_nil
  | l :: ls, ps, h, n => by
    unfold halves at h
    unfold remaining at n
    split_ifs at h n with k
    · split at h
      · rename_i r hr
        obtain ⟨ps, h', rfl⟩ := Option.map_eq_some_iff.1 h
        intro d hd xs
        rcases List.mem_cons.1 hd with rfl | hd
        · have w := n _ (List.mem_cons_self ..) xs
          cases up with
          | true =>
            show 0 ≤ if decide ((0 : ℝ) ≤ r.denote xs) = true then r.denote xs * _ else 0
            simp only [decide_eq_true_eq]
            split_ifs with h
            · exact mul_nonneg h w
            · exact le_rfl
          | false =>
            show 0 ≤ if decide (r.denote xs ≤ (0 : ℝ)) = true then r.negate.denote xs * _ else 0
            rw [Term.negate_value]; simp only [decide_eq_true_eq]
            split_ifs with h
            · exact mul_nonneg (neg_nonneg.2 h) w
            · exact le_rfl
        · exact halves_nonneg h' (fun d hd => n d (List.mem_cons_of_mem _ hd)) d hd xs
      · cases h
    · exact halves_nonneg h n

theorem halves_total {keep : Label → Bool} : ∀ {ls : List Leaf} {ps qs : List (ℕ × Piece)}, halves keep true ls = some ps → halves keep false ls = some qs →
    (∀ d ∈ ps, Good d.1 d.2.denote []) → (∀ d ∈ qs, Good d.1 d.2.denote []) → total (kept keep (some 0)) ls [] = summed ps [] - summed qs []
  | [], ps, qs, hp, hq, _, _ => by cases hp; cases hq; simp [total, summed]
  | l :: ls, ps, qs, hp, hq, gp, gq => by
    unfold halves at hp hq
    have value : total (kept keep (some 0)) (l :: ls) [] = over l.k (l.value (kept keep (some 0))) [] + total (kept keep (some 0)) ls [] := rfl
    split_ifs at hp hq with k
    · split at hp
      · rename_i r hr
        rw [hr] at hq
        obtain ⟨ps, hp', rfl⟩ := Option.map_eq_some_iff.1 hp
        obtain ⟨qs, hq', rfl⟩ := Option.map_eq_some_iff.1 hq
        have rest := halves_total hp' hq' (fun d hd => gp d (List.mem_cons_of_mem _ hd)) fun d hd => gq d (List.mem_cons_of_mem _ hd)
        have here : over l.k (l.value (kept keep (some 0))) [] = over l.k (half true r l.ws).denote [] - over l.k (half false r l.ws).denote [] := by
          have g1 : Good l.k (half true r l.ws).denote [] := gp (l.k, half true r l.ws) (List.mem_cons_self ..)
          have g2 : Good l.k (half false r l.ws).denote [] := gq (l.k, half false r l.ws) (List.mem_cons_self ..)
          refine Eq.trans ?_ (integral_sub g1 g2)
          refine integral_congr_ae (.of_forall fun u => ?_)
          show weigh l.ws _ * kept keep (some 0) l.v (numbers l.rs _) = _
          refine Eq.trans ?_ (half_value r l.ws _).symm
          rw [hr]
          unfold kept
          rw [if_pos k]; rfl
        rw [value, here, rest]
        show _ = over _ _ [] + summed ps [] - (over _ _ [] + summed qs [])
        ring
      · cases hp
    · rw [value, halves_total hp hq gp gq, show over l.k (l.value (kept keep (some 0))) [] = 0 from ?_, zero_add]
      unfold over
      refine integral_eq_zero_of_ae (.of_forall fun u => ?_)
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

/-- How a mean is found: trees for the results that are not negative, for the others, and the functions in the comparison. -/
structure Halves where
  Ts : List Tree
  Us : List Tree
  N : Option Names

/-- The integral of the results is this number. -/
def Halves.shows (hs : List Fact) (keep : Label → Bool) (e : Program) (v : Term) (H : Halves) : Bool := match halves keep true e.leaves, halves keep false e.leaves with
  | some ps, some qs => nonnegative (remaining keep e.leaves) && match values hs ps H.Ts, values hs qs H.Us with
    | some a, some b => (a.minus b).agrees hs H.N v
    | _, _ => false
  | _, _ => false

theorem Halves.value {hs : List Fact} (k : ∀ f ∈ hs, Fact.holds [] f) {keep : Label → Bool} {e : Program} {v : Term} {H : Halves} (h : H.shows hs keep e v = true) :
    total (kept keep (some 0)) e.leaves [] = v.denote [] := by
  unfold shows at h
  split at h
  · rename_i ps qs hp hq
    obtain ⟨n, h⟩ := Bool.and_eq_true_iff.1 h
    have n := nonnegative_spec n
    split at h
    · rename_i a b ha hb
      obtain ⟨u1, g1⟩ := values_spec k (halves_nonneg hp n) ha
      obtain ⟨u2, g2⟩ := values_spec k (halves_nonneg hq n) hb
      rw [halves_total hp hq g1 g2, u1, u2, ← Term.minus_value]; exact Term.agrees_value k h
    · cases h
  · cases h

/-- The mass of the results that are kept. -/
def stays (hs : List Fact) (keep : Label → Bool) (e : Program) (S : Term) (Ts : List Tree) (N : Option Names) : Bool :=
  S.evident hs .above && weighs hs .one (remaining keep e.leaves) Ts N S

theorem stays_value {hs : List Fact} (k : ∀ f ∈ hs, Fact.holds [] f) {keep : Label → Bool} {e : Program} {S : Term} {Ts : List Tree} {N : Option Names} (h : stays hs keep e S Ts N = true) :
    0 < S.denote [] ∧ total (kept keep none) e.leaves [] = S.denote [] := by
  obtain ⟨p, h⟩ := Bool.and_eq_true_iff.1 h
  have w := (weighs_spec k h).1
  rw [show Term.denote [] .one = 1 from rfl, one_mul] at w
  exact ⟨Term.evident_spec (g := .above) k p, (remaining_total keep _).trans w⟩

section
variable {e : Program} {S v w : Term} {H : Halves} {Ts : List Tree} {N N' : Option Names} {ns : List Note}

private theorem mean_test {α : Type} {make : Label → (ℕ → ℝ) → α} {d : Option (D α)} (hd : Reads make d e []) (c : e.compact = true) {keep : Label → Bool}
    (hs : stays (known ns) keep e S Ts N = true) (hw : H.shows (known ns) keep e w = true) (hv : (S.times v).agrees (known ns) N' w = true) {t t' : α → Option ℝ}
    (ht : ∀ v x, t (make v x) = some (kept keep none v x)) (ht' : ∀ v x, t' (make v x) = some (kept keep (some 0) v x)) :
    ∃ z : ℝ, 0 < z ∧ (d.bind fun a => integrate a t) = some z ∧ (d.bind fun a => integrate a t') = some (z * v.denote []) := by
  obtain ⟨p, m⟩ := stays_value (known_holds ns) hs
  refine ⟨S.denote [], p, ((hd t _ (kept_tame _ _) ht).trans (Program.observed (kept_tame _ _) c [])).trans (congrArg some m), ((hd t' _ (kept_tame _ _) ht').trans (Program.observed (kept_tame _ _) c [])).trans (congrArg some ?_)⟩
  rw [Halves.value (known_holds ns) hw, ← Term.agrees_value (known_holds ns) hv, Term.times_value]

theorem mean {d : Option (D ℝ)} (hd : Reads number d e []) (c : e.compact = true) (hs : stays (known ns) everyone e S Ts N = true) (hw : H.shows (known ns) everyone e w = true)
    (hv : (S.times v).agrees (known ns) N' w = true) : ConditionalMean d (fun x => x) (v.denote []) :=
  mean_test hd c hs hw hv (fun _ _ => rfl) fun _ _ => rfl

theorem moment {d : Option (D ℝ)} (hd : Reads number d e []) (c : e.compact = true) (hw : H.shows (known ns) everyone e w = true) : RawIntegral d (fun x => x) (w.denote []) :=
  ((hd _ _ (kept_tame everyone (some 0)) fun _ _ => rfl).trans (Program.observed (kept_tame _ _) c [])).trans (congrArg some (Halves.value (known_holds ns) hw))

private theorem success_tests (d : Option (D (D ℝ))) (f : ℝ → ℝ) : ((bindValue d (some some)).bind fun a => integrate a fun x => some (f x)) =
    d.bind fun a => integrate a fun b => integrate b fun x => some (f x) := MixtureObservation.bind_test d some _

theorem marked_mean {d : Option (D (D ℝ))} (hd : Reads (flagged number) d e []) (c : e.compact = true) (hs : stays (known ns) succeeds e S Ts N = true)
    (hw : H.shows (known ns) succeeds e w = true) (hv : (S.times v).agrees (known ns) N' w = true) : ConditionalMean (bindValue d (some some)) (fun x => x) (v.denote []) := by
  obtain ⟨z, hz, h1, h2⟩ := mean_test hd c hs hw hv (t := fun b => integrate b fun _ => some 1) (t' := fun b => integrate b fun x => some x)
    (fun v x => by cases v <;> rfl) (fun v x => by cases v <;> rfl)
  exact ⟨z, hz, (success_tests d fun _ => 1).trans h1, (success_tests d fun x => x).trans h2⟩

theorem marked_moment {d : Option (D (D ℝ))} (hd : Reads (flagged number) d e []) (c : e.compact = true) (hw : H.shows (known ns) succeeds e w = true) :
    RawIntegral (bindValue d (some some)) (fun x => x) (w.denote []) :=
  (success_tests d fun x => x).trans (((hd _ _ (kept_tame succeeds (some 0)) fun v x => by cases v <;> rfl).trans (Program.observed (kept_tame _ _) c [])).trans
    (congrArg some (Halves.value (known_holds ns) hw)))
end
#qsym_check_axioms mean
#qsym_check_axioms moment
#qsym_check_axioms marked_mean
#qsym_check_axioms marked_moment

end QSym.Distribution.Cells
