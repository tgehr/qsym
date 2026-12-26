import QSym.IndexedProduct
import QSym.RowLoop
import QSym.SourceLaw

/-! Laws of rows of independent entries (`Source.fill`), and rows as values. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace QSym.Distribution.Rows
open RealTerm Cylinder MeasureTheory Function
variable {α β γ : Type}

/-- The mean of a function of a row if the entries behind `j`, of which there are `r`, are still to be drawn. -/
def mean (p : ℕ → D β) : ℕ → ℕ → ((ℕ → β) → ℝ) → (ℕ → β) → ℝ
  | 0, _, f, ω => f ω
  | r + 1, j, f, ω => (integrate (p j) fun v => some (mean p r (j+1) f (update ω j v))).getD 0
def whole (z : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | r + 1, j => z j * whole z r (j+1)

section
variable [MeasurableSpace β] {all exact : Bool} {E : ℕ → Source β} {z : ℕ → ℝ} {p : ℕ → D β} {n : ℕ} {P : Type} [MeasurableSpace P]

theorem whole_fits (h : ∀ j, j < n → Fits exact (z j)) : ∀ r j, j + r = n → Fits exact (whole z r j)
  | 0, _, _ => .one
  | r + 1, j, e => (h j (by omega)).mul (whole_fits h r (j+1) (by omega))

private theorem written (j : ℕ) : Measurable fun x : (P × (ℕ → β)) × β => (x.1.1, update x.1.2 j x.2) :=
  (measurable_fst.comp measurable_fst).prodMk (measurable_update'.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
private theorem at_place (x : P) (ω : ℕ → β) (j : ℕ) : Measurable fun v : β => (x, update ω j v) := measurable_const.prodMk (measurable_update ω)

theorem mean_fine (h : ∀ j, j < n → (E j).Has all (z j) (some (p j))) {f : P × (ℕ → β) → ℝ} (hf : Fine all f) : ∀ r j, j + r = n → Fine all fun x : P × (ℕ → β) => mean p r j (fun ω => f (x.1, ω)) x.2
  | 0, _, _ => hf
  | r + 1, j, e => (h j (by omega)).closes _ (fun x : (P × (ℕ → β)) × β => mean p r (j+1) (fun ω => f (x.1.1, ω)) (update x.1.2 j x.2)) ((mean_fine h hf r (j+1) (by omega)).comp (written j))

theorem spec (h : ∀ j, j < n → (E j).Has all (z j) (some (p j))) {f : P × (ℕ → β) → ℝ} (hf : Fine all f) (c : ℝ) (x : P) : ∀ r j, j + r = n →
    (∀ u ω, value E u r j (fun ω => c * f (x, ω)) ω = c * (whole z r j * mean p r j (fun ω => f (x, ω)) ω)) ∧ ∀ u, Valued E u r j fun ω => c * f (x, ω)
  | 0, _, _ => ⟨fun _ _ => congrArg (c * ·) (one_mul _).symm, fun _ => trivial⟩
  | r + 1, j, e => by
    obtain ⟨v, w⟩ := spec h hf c x r (j+1) (by omega)
    have H := h j (by omega)
    have g (ω : ℕ → β) : Fine all fun v => mean p r (j+1) (fun ω => f (x, ω)) (update ω j v) := (mean_fine h hf r (j+1) (by omega)).comp (at_place x ω j)
    have here (u : ℝ) (ω : ℕ → β) : (E j).test (fun v => value E u r (j+1) (fun ω => c * f (x, ω)) (update ω j v)) u = some (c * whole z (r+1) j * mean p (r+1) j (fun ω => f (x, ω)) ω) := by
      simp_rw [v u, ← mul_assoc]
      obtain ⟨y, hy, -, t⟩ := H.scaled (g ω) (c * whole z r (j+1)) u
      have hy : integrate (p j) (fun v => some (mean p r (j+1) (fun ω => f (x, ω)) (update ω j v))) = some y := hy
      rw [t]
      refine congrArg some ?_
      show _ = c * (z j * whole z r (j+1)) * (integrate (p j) _).getD 0
      rw [hy]
      show z j * (c * whole z r (j+1) * y) = c * (z j * whole z r (j+1)) * y
      ring
    refine ⟨fun u ω => ?_, fun u => ⟨w u, fun ω => ⟨?_, _, here u ω⟩⟩⟩
    · show Option.getD _ 0 = _
      rw [here]; exact mul_assoc _ _ _
    · simp_rw [v u, ← mul_assoc]; exact H.tame _ ((g ω).scaled _) u

theorem mean_one (h : ∀ j, j < n → massValue (some (p j)) = some 1) : ∀ r j, j + r = n → ∀ ω, mean p r j (fun _ => 1) ω = 1
  | 0, _, _, _ => rfl
  | r + 1, j, e, ω => by
    show Option.getD (integrate (p j) fun v => some (mean p r (j+1) (fun _ => 1) (update ω j v))) 0 = 1
    simp_rw [mean_one h r (j+1) (by omega)]
    exact congrArg (Option.getD · 0) (h j (by omega))

/-- The product of the laws has these means. -/
theorem product_test (h : ∀ j, j < n → (E j).Has all (z j) (some (p j))) {out : List β → α} {T : α → Option ℝ} {f : P × (ℕ → β) → ℝ} (hf : Fine all f) {c : ℝ} {x : P} (hT : ∀ ω, T (out (first n ω)) = some (c * f (x, ω))) :
    ∀ r j, j + r = n → ∀ ω, (IndependentProduct.extend p out r (first j ω)).bind (fun e => integrate e T) = some (c * mean p r j (fun ω => f (x, ω)) ω)
  | 0, j, e, ω => by obtain rfl : j = n := e; exact hT ω
  | r + 1, j, e, ω => by
    show (bind (p (first j ω).length) _).bind _ = _
    rw [integrate_bind, first_length]
    have next (v : β) : (IndependentProduct.extend p out r (first j ω ++ [v])).bind (fun e => integrate e T) = some (c * mean p r (j+1) (fun ω => f (x, ω)) (update ω j v)) := by
      rw [← first_next]; exact product_test h hf hT r (j+1) (by omega) _
    simp_rw [next]
    obtain ⟨y, hy, -⟩ := (h j (by omega)).test _ ((mean_fine h hf r (j+1) (by omega)).comp (at_place x ω j)) 0
    have hy : integrate (p j) (fun v => some (mean p r (j+1) (fun ω => f (x, ω)) (update ω j v))) = some y := hy
    refine (integrate_scale_test_defined _ c _ ⟨y, hy⟩).trans ?_
    show _ = some (c * Option.getD (integrate _ _) 0)
    rw [hy]; rfl

/-- What is said of the values for some entries `ω` is said of a source with these values. -/
private theorem filled [MeasurableSpace γ] {make : List β → γ} {S : Source γ} (ω : ℕ → β) (tame : ∀ (f : γ → ℝ) (u : ℝ), Valued E u n 0 (fun ω => f (make (first n ω))) → S.tame f u)
    (values : ∀ (f : γ → ℝ) (u : ℝ), S.test f u = some (value E u n 0 (fun ω => f (make (first n ω))) ω)) (m : Measurable fun ω : ℕ → β => make (first n ω)) (h : ∀ j, j < n → (E j).Law all exact (some (p j))) :
    S.Law all exact (IndependentProduct.independent n p make) := by
  have h' := fun j hj => (h j hj).2
  choose! z hz using h'
  have H := fun j hj => (hz j hj).2
  have test {P : Type} [MeasurableSpace P] {f : P × γ → ℝ} (hf : Fine all f) (x : P) : ((IndependentProduct.independent n p make).bind fun a => integrate a fun v => some (f (x, v))) = some (mean p n 0 (fun ω => f (x, make (first n ω))) ω) := by
    have hf : Fine all fun y : P × (ℕ → β) => f (y.1, make (first n y.2)) := hf.comp (measurable_fst.prodMk (m.comp measurable_snd))
    have e := product_test (out := make) (T := fun v => some (f (x, v))) H hf (c := 1) (x := x) (fun ω => congrArg some (one_mul _).symm) n 0 (Nat.zero_add n) ω
    exact e.trans (congrArg some (one_mul _))
  have part {f : γ → ℝ} (hf : Fine all f) : Fine all fun y : Unit × γ => f y.2 := hf.comp measurable_snd
  refine ⟨fun e => ?_, whole z n 0, whole_fits (fun j hj => (hz j hj).1) n 0 (Nat.zero_add n), fun f hf u => tame f u ?_, fun f hf u => ?_, fun P _ f hf => ?_⟩
  · exact (test (part (.constant 1)) ()).trans (congrArg some (mean_one (fun j hj => (h j hj).1 e) n 0 (Nat.zero_add n) ω))
  · have hf : Fine all fun y : Unit × (ℕ → β) => f (make (first n y.2)) := hf.comp (m.comp measurable_snd)
    have w := (spec H hf 1 () n 0 (Nat.zero_add n)).2 u
    simp_rw [one_mul] at w
    exact w
  · refine ⟨_, test (part hf) (), ?_⟩
    have hf : Fine all fun y : Unit × (ℕ → β) => f (make (first n y.2)) := hf.comp (m.comp measurable_snd)
    have v := (spec H hf 1 () n 0 (Nat.zero_add n)).1 u ω
    simp_rw [one_mul] at v
    exact (values f u).trans (congrArg some v)
  · have hf' : Fine all fun y : P × (ℕ → β) => f (y.1, make (first n y.2)) := hf.comp (measurable_fst.prodMk (m.comp measurable_snd))
    refine (congrArg (Fine all) (funext fun x => ?_)).mpr ((mean_fine H hf' n 0 (Nat.zero_add n)).comp (measurable_id.prodMk (measurable_const (a := ω))))
    exact congrArg (Option.getD · 0) (test hf x)
/-- The law of a row is the product of those of the entries. -/
theorem Source.Law.fill [Nonempty β] [MeasurableSpace γ] {make : List β → γ} (m : Measurable fun ω : ℕ → β => make (Rows.first n ω)) (h : ∀ j, j < n → (E j).Law all exact (some (p j))) :
    (Source.fill n E make).Law all exact (IndependentProduct.independent n p make) := filled (fun _ => Classical.choice inferInstance) (fun _ _ h => h) (fun _ _ => rfl) m h
end

section
variable {E : ℕ → Source γ} {u : ℝ} (p : γ → β)
/-- Functions of a part of the entries. -/
private theorem value_through : ∀ r j (F : (ℕ → β) → ℝ) (ω : ℕ → γ), value E u r j (fun ω => F fun i => p (ω i)) ω = value (fun j => (E j).through p) u r j F fun i => p (ω i)
  | 0, _, _, _ => rfl
  | r + 1, j, F, ω => by
    show Option.getD ((E j).test (fun v => value E u r (j+1) _ (update ω j v)) u) 0 = Option.getD ((E j).test (fun v => value (fun j => (E j).through p) u r (j+1) F (update (fun i => p (ω i)) j (p v))) u) 0
    refine congrArg (fun f => Option.getD ((E j).test f u) 0) (funext fun v => (value_through r (j+1) F _).trans ?_)
    exact congrArg (value _ u r (j+1) F) (funext fun i => apply_update (fun _ => p) ω j v i)
private theorem valued_through : ∀ r j (F : (ℕ → β) → ℝ), Valued (fun j => (E j).through p) u r j F → Valued E u r j fun ω => F fun i => p (ω i)
  | 0, _, _, _ => trivial
  | r + 1, j, F, h => by
    refine ⟨valued_through r (j+1) F h.1, fun ω => ?_⟩
    have e : (fun v => value E u r (j+1) (fun ω => F fun i => p (ω i)) (update ω j v)) = fun v => value (fun j => (E j).through p) u r (j+1) F (update (fun i => p (ω i)) j (p v)) := funext fun v => (value_through p r (j+1) F _).trans
      (congrArg (value _ u r (j+1) F) (funext fun i => apply_update (fun _ => p) ω j v i))
    rw [e]; exact h.2 fun i => p (ω i)
/-- The law of a row of parts of the entries. -/
theorem Source.Law.fill_of [Nonempty γ] [MeasurableSpace β] {δ : Type} [MeasurableSpace δ] {all exact : Bool} {n : ℕ} {q : ℕ → D β} {make : List β → δ} (m : Measurable fun ω : ℕ → β => make (Rows.first n ω)) (h : ∀ j, j < n → ((E j).through p).Law all exact (some (q j))) :
    (Source.fill n E fun xs => make (xs.map p)).Law all exact (IndependentProduct.independent n q make) := by
  have e (f : δ → ℝ) : (fun ω : ℕ → γ => f (make ((Rows.first n ω).map p))) = fun ω => (fun ω : ℕ → β => f (make (Rows.first n ω))) fun i => p (ω i) := funext fun ω => congrArg (fun xs => f (make xs)) List.map_map
  refine filled (fun _ => p (Classical.choice inferInstance)) (fun f u h => ?_) (fun f u => ?_) m h
  · show Valued E u n 0 fun ω => f (make ((Rows.first n ω).map p))
    rw [e]; exact valued_through p n 0 _ h
  · show some (value E u n 0 (fun ω => f (make ((Rows.first n ω).map p))) _) = _
    rw [e]; exact congrArg some (value_through p n 0 (fun ω => f (make (Rows.first n ω))) _)
end

/-! Rows as values. -/

/-- A row as a value: its length, and what stands at every place. -/
abbrev Row (β : Type) := ℕ × (Fin 1 → ℕ → Option β)
def row (xs : List β) : Row β := (xs.length, entries xs)

theorem row_first (n : ℕ) (ω : ℕ → β) : row (first n ω) = (n, entries (first n ω)) := by
  unfold row
  rw [first_length]
/-- The law of the rows is that of their entries, with the length. -/
theorem Spelled.row {n : ℕ} {p : ℕ → D β} : Spelled (IndependentProduct.independent n p entries) (fun r => (n, r)) (IndependentProduct.independent n p Rows.row) := fun T => by
  rw [← IndependentProduct.independent_bind n p entries Rows.row (fun r => some (.dirac (n, r))) fun xs h => by subst h; rfl]
  exact MixtureObservation.bind_test _ _ _

/-- What can be missing: a set is measurable if it is so without that. -/
instance optional [MeasurableSpace β] : MeasurableSpace (Option β) := MeasurableSpace.map some inferInstance
theorem measurable_some [MeasurableSpace β] : Measurable (some : β → Option β) := fun _ h => h

theorem measurable_entries [MeasurableSpace β] (n : ℕ) : Measurable fun ω : ℕ → β => entries (first n ω) := by
  refine measurable_pi_iff.2 fun k => ?_
  obtain rfl : k = 0 := Subsingleton.elim k 0
  refine measurable_pi_iff.2 fun i => ?_
  show Measurable fun ω : ℕ → β => (first n ω)[i]?
  simp_rw [first_get]
  split_ifs
  · exact measurable_some.comp (measurable_pi_apply i)
  · exact measurable_const

section
variable {Ω : Type} [MeasurableSpace Ω] [MeasurableSpace γ]
theorem measurable_nil : Measurable fun _ : Ω => (![] : Fin 0 → γ) := measurable_const
theorem measurable_cons {k : ℕ} {f : Ω → γ} {g : Ω → Fin k → γ} (hf : Measurable f) (hg : Measurable g) : Measurable fun x => Matrix.vecCons (f x) (g x) := by
  refine measurable_pi_iff.2 fun i => ?_
  refine Fin.cases hf (fun i => ?_) i
  exact (measurable_pi_apply i).comp hg
end

theorem measurable_entries_of [MeasurableSpace β] [MeasurableSpace γ] {p : γ → β} (hp : Measurable p) (n : ℕ) : Measurable fun ω : ℕ → γ => entries ((first n ω).map p) := by
  refine (congrArg Measurable (funext fun ω => congrArg entries List.map_map)).mpr ((measurable_entries n).comp ?_)
  exact measurable_pi_iff.2 fun i => hp.comp (measurable_pi_apply i)

/-! Means. -/

section
private theorem const_value {E : ℕ → Source β} {z : ℕ → ℝ} {n : ℕ} (h : ∀ j, j < n → ∀ c u, (E j).tame (fun _ => c) u ∧ (E j).test (fun _ => c) u = some (c * z j)) (c : ℝ) :
    ∀ r j, j + r = n → (∀ u ω, value E u r j (fun _ => c) ω = c * whole z r j) ∧ ∀ u, Valued E u r j fun _ => c
  | 0, _, _ => ⟨fun _ _ => (mul_one c).symm, fun _ => trivial⟩
  | r + 1, j, e => by
    obtain ⟨v, w⟩ := const_value h c r (j+1) (by omega)
    have here (u : ℝ) (ω : ℕ → β) : (E j).test (fun v => value E u r (j+1) (fun _ => c) (update ω j v)) u = some (c * whole z (r+1) j) := by
      simp_rw [v u]
      exact (h j (by omega) _ u).2.trans (congrArg some (by show c * whole z r (j+1) * z j = c * (z j * whole z r (j+1)); ring))
    refine ⟨fun u ω => ?_, fun u => ⟨w u, fun ω => ⟨?_, _, here u ω⟩⟩⟩
    · show Option.getD _ 0 = _
      rw [here]; rfl
    · simp_rw [v u]; exact (h j (by omega) _ u).1

private theorem place_value {E : ℕ → Source β} {z : ℕ → ℝ} {n i : ℕ} (hi : i < n) (h : ∀ j, j < n → ∀ c u, (E j).tame (fun _ => c) u ∧ (E j).test (fun _ => c) u = some (c * z j)) {g : β → ℝ} {m : ℝ} (tame : ∀ c u, (E i).tame (fun v => c * g v) u)
    (H : ∀ c u, (E i).test (fun v => c * g v) u = some (c * (z i * m))) (c : ℝ) :
    ∀ r j, j + r = n → (∀ u ω, value E u r j (fun ω => c * g (ω i)) ω = c * whole z r j * if j ≤ i then m else g (ω i)) ∧ ∀ u, Valued E u r j fun ω => c * g (ω i)
  | 0, j, e => ⟨fun u ω => by rw [if_neg (by omega)]; exact congrArg (· * g (ω i)) (mul_one c).symm, fun _ => trivial⟩
  | r + 1, j, e => by
    obtain ⟨v, w⟩ := place_value hi h tame H c r (j+1) (by omega)
    have here (u : ℝ) (ω : ℕ → β) : (E j).tame (fun x => value E u r (j+1) (fun ω => c * g (ω i)) (update ω j x)) u ∧
        (E j).test (fun x => value E u r (j+1) (fun ω => c * g (ω i)) (update ω j x)) u = some (c * whole z (r+1) j * if j ≤ i then m else g (ω i)) := by
      simp_rw [v u]
      rcases lt_trichotomy j i with a | rfl | a
      · simp_rw [if_pos (Nat.succ_le_of_lt a), if_pos a.le]
        exact ⟨(h j (by omega) _ u).1, (h j (by omega) _ u).2.trans (congrArg some (by show c * whole z r (j+1) * m * z j = c * (z j * whole z r (j+1)) * m; ring))⟩
      · simp_rw [if_neg (Nat.not_succ_le_self j), if_pos le_rfl, update_self]
        exact ⟨tame _ u, (H _ u).trans (congrArg some (by show c * whole z r (j+1) * (z j * m) = c * (z j * whole z r (j+1)) * m; ring))⟩
      · simp_rw [if_neg (show ¬ j + 1 ≤ i by omega), if_neg (Nat.not_le.2 a), update_of_ne a.ne]
        exact ⟨(h j (by omega) _ u).1, (h j (by omega) _ u).2.trans (congrArg some (by show c * whole z r (j+1) * g (ω i) * z j = c * (z j * whole z r (j+1)) * g (ω i); ring))⟩
    refine ⟨fun u ω => ?_, fun u => ⟨w u, fun ω => ⟨(here u ω).1, _, (here u ω).2⟩⟩⟩
    show Option.getD _ 0 = _
    rw [(here u ω).2]; rfl

/-- What stands at a place, as a number. -/
def place (g : β → ℝ) (i : ℕ) (r : Row β) : ℝ := ((r.2 0 i).map g).getD 0
theorem place_first (g : β → ℝ) {i n : ℕ} (hi : i < n) (l : ℕ) (ω : ℕ → β) : place g i (l, entries (first n ω)) = g (ω i) := by
  show ((first n ω)[i]?.map g).getD 0 = _
  rw [first_get, if_pos hi]; rfl
theorem place_first_of (p : γ → β) (g : β → ℝ) {i n : ℕ} (hi : i < n) (l : ℕ) (ω : ℕ → γ) : place g i (l, entries ((first n ω).map p)) = g (p (ω i)) :=
  (congrArg (fun xs => place g i (l, entries xs)) List.map_map).trans (place_first g hi l fun i => p (ω i))

variable [Nonempty β] {n : ℕ} {E : ℕ → Source β} {exact : Bool} {g : β → ℝ} {m : ℕ → ℝ} {make : List β → γ}

theorem Source.Mass.fill {z : ℕ → ℝ} (h : ∀ j, j < n → (E j).Mass exact (z j)) : (Source.fill n E make).Mass exact (whole z n 0) := by
  refine ⟨whole_fits (fun j hj => (h j hj).1) n 0 (Nat.zero_add n), fun c u => ?_⟩
  obtain ⟨v, w⟩ := const_value (E := E) (fun j hj => (h j hj).2) c n 0 (Nat.zero_add n)
  exact ⟨w u, congrArg some (v u _)⟩
theorem masses (h : ∀ j, j < n → ∃ z, (E j).Mass exact z) : ∃ z, (Source.fill n E make).Mass exact z := by
  choose! z hz using h
  exact ⟨_, .fill hz⟩
/-- The mean at a place is that of the entry. -/
theorem Source.Mean.fill {i : ℕ} (hi : i < n) {t : γ → ℝ} (ht : ∀ ω : ℕ → β, t (make (Rows.first n ω)) = g (ω i)) (h : ∀ j, j < n → (E j).Mean exact g (m j)) : (Source.fill n E make).Mean exact t (m i) := by
  choose! z hz H using h
  refine ⟨whole z n 0, .fill hz, fun c u => ?_⟩
  obtain ⟨v, w⟩ := place_value hi (fun j hj => (hz j hj).2) (fun c u => (H i hi c u).1) (fun c u => (H i hi c u).2) c n 0 (Nat.zero_add n)
  have e : (fun ω : ℕ → β => c * t (make (Rows.first n ω))) = fun ω => c * g (ω i) := funext fun ω => by rw [ht]
  refine ⟨?_, congrArg some ?_⟩
  · show Valued E u n 0 fun ω => c * t (make (Rows.first n ω))
    rw [e]; exact w u
  · show value E u n 0 (fun ω => c * t (make (Rows.first n ω))) _ = _
    rw [e, v u, if_pos (Nat.zero_le i), mul_assoc]
end
#qsym_check_axioms Source.Law.fill
#qsym_check_axioms Source.Law.fill_of
#qsym_check_axioms measurable_entries_of
#qsym_check_axioms place_first_of
#qsym_check_axioms Source.Mean.fill
#qsym_check_axioms masses
#qsym_check_axioms Spelled.row
#qsym_check_axioms measurable_entries
#qsym_check_axioms measurable_cons
#qsym_check_axioms place_first
end QSym.Distribution.Rows
