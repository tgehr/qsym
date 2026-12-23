import QSym.RecursionLinear

/-! Several weights at once. Each weight of a list has a finite combination of
point masses with the moment one for it and zero for the others, as the tests
that a natural is 0, is 1 and is at least 2 have the point masses at 0, 1 and
2, and as 1 and x have δ(0) and δ(1)-δ(0). Where the moment of each kernel of a
call, for each of the weights, is at every point the combination of its
moments at these by the weights of the point, the moments of the unfolding
read the results of the calls through their moments for the weights alone:
these are the recursion on tuples of moments whose rows are the moments of the
unfolding at the combinations of these with given moments. -/

namespace QSym.Recursion
open Distribution

variable {α β γ δ : Type}

/-- A sum of products as it is written, without a zero at its end. -/
noncomputable def combine : List (Option ℝ × Option ℝ) → Option ℝ
  | [] => some 0
  | [p] => Value.mul p.1 p.2
  | p :: q :: l => Value.add (Value.mul p.1 p.2) (combine (q :: l))

theorem combine_cons (p : Option ℝ × Option ℝ) {l : List (Option ℝ × Option ℝ)} (hl : l ≠ []) :
    combine (p :: l) = Value.add (Value.mul p.1 p.2) (combine l) := by
  cases l with
  | nil => exact (hl rfl).elim
  | cons q l => rfl

theorem combine_none {ι : Type} (s : ι → Option ℝ) : ∀ (l : List ι), l ≠ [] →
    combine (l.map fun i => (none, s i)) = none
  | [], h => (h rfl).elim
  | [_], _ => rfl
  | i :: j :: l, _ => by
    show Value.add (Value.mul none (s i)) (combine ((j :: l).map fun i => (none, s i))) = none
    rfl

theorem combine_add {ι : Type} (f g : ι → ℝ) (s : ι → Option ℝ) : ∀ (l : List ι),
    combine (l.map fun i => (some (f i + g i), s i)) =
      Value.add (combine (l.map fun i => (some (f i), s i))) (combine (l.map fun i => (some (g i), s i)))
  | [] => by simp [combine, Value.add]
  | [i] => by
    show Value.mul (some (f i + g i)) (s i) = Value.add (Value.mul (some (f i)) (s i)) (Value.mul (some (g i)) (s i))
    cases s i <;> simp [Value.add, Value.mul, add_mul]
  | i :: j :: l => by
    have h := combine_add f g s (j :: l)
    show Value.add (Value.mul (some (f i + g i)) (s i)) (combine ((j :: l).map fun i => (some (f i + g i), s i))) =
      Value.add (Value.add (Value.mul (some (f i)) (s i)) (combine ((j :: l).map fun i => (some (f i), s i))))
        (Value.add (Value.mul (some (g i)) (s i)) (combine ((j :: l).map fun i => (some (g i), s i))))
    rw [h]
    cases s i <;> cases combine ((j :: l).map fun i => (some (f i), s i)) <;>
      cases combine ((j :: l).map fun i => (some (g i), s i)) <;> simp [Value.add, Value.mul]; ring

theorem combine_scale {ι : Type} (r : ℝ) (f : ι → ℝ) (s : ι → Option ℝ) : ∀ (l : List ι),
    combine (l.map fun i => (some (r * f i), s i)) = Value.mul (some r) (combine (l.map fun i => (some (f i), s i)))
  | [] => by simp [combine, Value.mul]
  | [i] => by
    show Value.mul (some (r * f i)) (s i) = Value.mul (some r) (Value.mul (some (f i)) (s i))
    cases s i <;> simp [Value.mul, mul_assoc]
  | i :: j :: l => by
    have h := combine_scale r f s (j :: l)
    show Value.add (Value.mul (some (r * f i)) (s i)) (combine ((j :: l).map fun i => (some (r * f i), s i))) =
      Value.mul (some r) (Value.add (Value.mul (some (f i)) (s i)) (combine ((j :: l).map fun i => (some (f i), s i))))
    rw [h]
    cases s i <;> cases combine ((j :: l).map fun i => (some (f i), s i)) <;>
      simp [Value.add, Value.mul, mul_add, mul_assoc]

/-- A weight and its combination of point masses. -/
abbrev Mark (β : Type) := (β → Option ℝ) × Option (D β)

/-- A property of all elements of a list, as a chain of conjunctions. -/
def Every {ι : Type} (P : ι → Prop) : List ι → Prop
  | [] => True
  | i :: l => P i ∧ Every P l

theorem every_mem {ι : Type} {P : ι → Prop} : ∀ {l : List ι}, Every P l → ∀ i ∈ l, P i
  | [], _, _, h => absurd h (List.not_mem_nil)
  | j :: l, ⟨hj, hl⟩, i, h => by
    rcases List.mem_cons.mp h with h | h
    · subst h; exact hj
    · exact every_mem hl i h

/-- A finite combination of point masses that is there. -/
def Combined (d : Option (D β)) : Prop := ∃ e, d = some e ∧ Atoms e

theorem points_dirac (x : β) : Combined (diracValue (some x)) := ⟨_, rfl, .dirac x⟩

theorem points_scale {r : Option ℝ} {s : ℝ} (hr : r = some s) {d : Option (D β)} (h : Combined d) : Combined (scaleValue r d) := by
  obtain ⟨e, he, ha⟩ := h
  subst hr he; exact ⟨_, rfl, .scale s ha⟩

theorem points_add {d e : Option (D β)} (hd : Combined d) (he : Combined e) : Combined (addValue d e) := by
  obtain ⟨a, ha, ga⟩ := hd
  obtain ⟨b, hb, gb⟩ := he
  subst ha hb; exact ⟨_, rfl, .add ga gb⟩

/-- The weights are there at every point, and so are their combinations. -/
def Marks (l : List (Mark β)) : Prop := Every (fun m => (∀ a, ∃ r, m.1 a = some r) ∧ Combined m.2) l

/-- The moments of a presentation for the weights, as a tuple. -/
noncomputable def moments : (l : List (Mark β)) → Option (D β) → Option (Fin l.length → ℝ)
  | [], _ => Tensor.nilValue
  | m :: l, d => Tensor.consValue (momentValue m.1 d) (moments l d)

/-- The combinations of the weights with given moments. -/
noncomputable def spread (v : ℕ → Option ℝ) : List (Mark β) → ℕ → Option (D β)
  | [], _ => zeroValue
  | [m], i => scaleValue (v i) m.2
  | m :: m' :: l, i => addValue (scaleValue (v i) m.2) (spread v (m' :: l) (i+1))

/-- A function of points that is the combination of given values by the
weights of the point. -/
def Spans (l : List (Mark β)) (M : β → Option ℝ) (c : Mark β → Option ℝ) : Prop :=
  ∀ a, M a = combine (l.map fun m => (m.1 a, c m))

/-- The sections of a table of tuples of moments. -/
noncomputable def table (l : List (Mark β)) {n : ℕ} (V : α → Option (Fin n → ℝ)) : α → Option (D β) :=
  fun y => spread (fun i => Tensor.getValue (V y) (some i)) l 0

theorem spread_atoms (v : ℕ → Option ℝ) : ∀ (l : List (Mark β)) (i : ℕ), l ≠ [] → Marks l → AtomsValue (spread v l i)
  | [], _, h, _ => (h rfl).elim
  | [m], i, _, hl => by
    intro e he
    obtain ⟨d, hd, ha⟩ := hl.1.2
    cases hv : v i with
    | none => simp [spread, scaleValue, hv] at he
    | some r =>
      simp [spread, scaleValue, hd, hv] at he
      subst he; exact .scale r ha
  | m :: m' :: l, i, _, hl => by
    intro e he
    obtain ⟨d, hd, ha⟩ := hl.1.2
    have hr := spread_atoms v (m' :: l) (i+1) (by simp) hl.2
    change addValue (scaleValue (v i) m.2) (spread v (m' :: l) (i+1)) = some e at he
    cases hv : v i with
    | none => rw [hv] at he; exact Option.noConfusion he
    | some r =>
      cases hs : spread v (m' :: l) (i+1) with
      | none => rw [hv, hs, hd] at he; exact Option.noConfusion he
      | some e' =>
        rw [hv, hs, hd] at he
        cases he
        exact .add (.scale r ha) (hr e' hs)

/-- The moment of the sections for a weight: the combination of its moments
at the marks by the given ones. -/
theorem spread_moment (u : β → Option ℝ) (v : ℕ → Option ℝ) : ∀ (l : List (Mark β)) (i : ℕ), l ≠ [] →
    momentValue u (spread v l i) = combine ((l.zipIdx i).map fun m => (v m.2, momentValue u m.1.2))
  | [], _, h => (h rfl).elim
  | [m], i, _ => by
    show momentValue u (scaleValue (v i) m.2) = Value.mul (v i) (momentValue u m.2)
    rw [moment_scale]
  | m :: m' :: l, i, _ => by
    show momentValue u (addValue (scaleValue (v i) m.2) (spread v (m' :: l) (i+1))) =
      Value.add (Value.mul (v i) (momentValue u m.2)) (combine (((m' :: l).zipIdx (i+1)).map fun m => (v m.2, momentValue u m.1.2)))
    rw [moment_add, moment_scale, spread_moment u v (m' :: l) (i+1) (by simp)]

/-- A weight whose moment is one at the mark with this number and zero at the
others. -/
def Row (u : β → Option ℝ) (i : ℕ) : List (Mark β) → ℕ → Prop
  | [], _ => True
  | m :: l, j => momentValue u m.2 = some (if j = i then 1 else 0) ∧ Row u i l (j+1)

/-- Each weight has the moment one at its own mark and zero at the others. -/
def Rows (l : List (Mark β)) : List (Mark β) → ℕ → Prop
  | [], _ => True
  | m :: r, i => Row m.1 i l 0 ∧ Rows l r (i+1)

theorem row_combine (u : β → Option ℝ) (x : ℕ → ℝ) (i : ℕ) : ∀ (l : List (Mark β)) (j : ℕ), l ≠ [] → Row u i l j →
    combine ((l.zipIdx j).map fun m => (some (x m.2), momentValue u m.1.2)) = some (if j ≤ i ∧ i < j + l.length then x i else 0)
  | [], _, h, _ => (h rfl).elim
  | [m], j, _, ⟨hm, _⟩ => by
    show Value.mul (some (x j)) (momentValue u m.2) = _
    rw [hm]
    by_cases h : j = i
    · subst h; simp [Value.mul]
    · have h' : ¬ (j ≤ i ∧ i < j + 1) := by omega
      simp [Value.mul, h, h']
  | m :: m' :: l, j, _, ⟨hm, hr⟩ => by
    have hrest := row_combine u x i (m' :: l) (j+1) (by simp) hr
    show Value.add (Value.mul (some (x j)) (momentValue u m.2)) (combine (((m' :: l).zipIdx (j+1)).map fun m => (some (x m.2), momentValue u m.1.2))) = _
    rw [hrest, hm]
    by_cases h : j = i
    · subst h
      have h1 : ¬ (j + 1 ≤ j ∧ j < j + 1 + (m' :: l).length) := by omega
      have h2 : j ≤ j ∧ j < j + (m :: m' :: l).length := ⟨le_rfl, by simp⟩
      rw [if_neg h1, if_pos h2]; simp [Value.add, Value.mul]
    · by_cases h1 : j + 1 ≤ i ∧ i < j + 1 + (m' :: l).length
      · have h2 : j ≤ i ∧ i < j + (m :: m' :: l).length := by
          refine ⟨by omega, ?_⟩
          have := h1.2; simp only [List.length_cons] at this ⊢; omega
        rw [if_pos h1, if_pos h2, if_neg h]; simp [Value.add, Value.mul]
      · have h2 : ¬ (j ≤ i ∧ i < j + (m :: m' :: l).length) := by
          intro h2; apply h1; refine ⟨by omega, ?_⟩
          have := h2.2; simp only [List.length_cons] at this ⊢; omega
        rw [if_neg h1, if_neg h2, if_neg h]; simp [Value.add, Value.mul]

theorem moments_none : ∀ (l : List (Mark β)), l ≠ [] → moments l none = none
  | [], h => (h rfl).elim
  | _ :: _, _ => rfl

theorem moments_some (d : Option (D β)) : ∀ (r : List (Mark β)) (f : ℕ → ℝ) (i : ℕ),
    (∀ (k : ℕ) (h : k < r.length), momentValue (r[k]).1 d = some (f (i + k))) →
      moments r d = some (fun k => f (i + k.val))
  | [], f, i, _ => congrArg some (funext fun k => k.elim0)
  | m :: r, f, i, h => by
    have h0 := h 0 (by simp)
    have hr := moments_some d r f (i+1) (fun k hk => by
      have := h (k+1) (by simp only [List.length_cons]; omega)
      rw [show i + 1 + k = i + (k + 1) by omega]; exact this)
    show Tensor.consValue (momentValue m.1 d) (moments r d) = _
    have h0' : momentValue m.1 d = some (f (i + 0)) := h0
    rw [h0', hr]
    refine congrArg some (funext fun k => ?_)
    refine Fin.cases ?_ (fun k => ?_) k
    · rfl
    · show f (i + 1 + k.val) = f (i + (k.val + 1))
      rw [show i + 1 + k.val = i + (k.val + 1) by omega]

theorem rows_get (l : List (Mark β)) : ∀ (r : List (Mark β)) (i : ℕ), Rows l r i →
    ∀ (k : ℕ) (h : k < r.length), Row (r[k]).1 (i + k) l 0
  | [], _, _, _, h => absurd h (by simp)
  | m :: r, i, ⟨h0, hr⟩, 0, _ => h0
  | m :: r, i, ⟨h0, hr⟩, k+1, h => by
    have := rows_get l r (i+1) hr k (by simp only [List.length_cons] at h; omega)
    rw [show i + 1 + k = i + (k + 1) by omega] at this; exact this

/-- The moments of the sections of a tuple are the tuple. -/
theorem moments_table (l : List (Mark β)) (hne : l ≠ []) (hr : Rows l l 0) (V : Option (Fin l.length → ℝ)) :
    moments l (spread (fun i => Tensor.getValue V (some i)) l 0) = V := by
  cases V with
  | none =>
    have h : spread (fun i => Tensor.getValue (none : Option (Fin l.length → ℝ)) (some i)) l 0 = none := by
      cases l with
      | nil => exact (hne rfl).elim
      | cons m l => cases l <;> rfl
    rw [h, moments_none l hne]
  | some v =>
    let x : ℕ → ℝ := fun i => if h : i < l.length then v ⟨i, h⟩ else 0
    have hx : ∀ (r : List (Mark β)) (j : ℕ), j + r.length ≤ l.length →
        (r.zipIdx j).map (fun m => (Tensor.getValue (some v) (some m.2), (0 : ℕ))) =
          (r.zipIdx j).map (fun m => (some (x m.2), (0 : ℕ))) := by
      intro r j h
      refine List.map_congr_left (fun m hm => ?_)
      have hj := List.mem_zipIdx hm
      have : m.2 < l.length := by omega
      simp [Tensor.getValue, x, this]
    have hv : ∀ u : β → Option ℝ, momentValue u (spread (fun i => Tensor.getValue (some v) (some i)) l 0) =
        combine ((l.zipIdx 0).map fun m => (some (x m.2), momentValue u m.1.2)) := by
      intro u
      rw [spread_moment u _ l 0 hne]
      refine congrArg combine (List.map_congr_left (fun m hm => ?_))
      have hj := List.mem_zipIdx hm
      have : m.2 < l.length := by omega
      simp [Tensor.getValue, x, this]
    have h := moments_some (spread (fun i => Tensor.getValue (some v) (some i)) l 0) l x 0 (fun k hk => by
      rw [hv, row_combine _ x (0 + k) l 0 hne (rows_get l l 0 hr k hk)]
      rw [if_pos ⟨by omega, by omega⟩])
    rw [h]
    refine congrArg some (funext fun k => ?_)
    simp [x]

theorem moments_total {l : List (Mark β)} (hl : Marks l) {d : D β} (hd : Atoms d) : ∃ f, moments l (some d) = some f := by
  induction l with
  | nil => exact ⟨_, rfl⟩
  | cons m l ih =>
    obtain ⟨r, hr⟩ := atoms_moment m.1 hl.1.1 hd
    obtain ⟨f, hf⟩ := ih hl.2
    exact ⟨Fin.cases r f, by show Tensor.consValue (momentValue m.1 (some d)) (moments l (some d)) = _; rw [hr, hf]; rfl⟩

theorem moments_injective : ∀ {l : List (Mark β)} (_ : Marks l) {d d' : D β} (_ : Atoms d) (_ : Atoms d'),
    moments l (some d) = moments l (some d') → ∀ m ∈ l, momentValue m.1 (some d) = momentValue m.1 (some d')
  | [], _, _, _, _, _, _, _, h => absurd h (List.not_mem_nil)
  | m :: l, hl, d, d', hd, hd', h, k, hk => by
    obtain ⟨r, hr⟩ := atoms_moment m.1 hl.1.1 hd
    obtain ⟨r', hr'⟩ := atoms_moment m.1 hl.1.1 hd'
    obtain ⟨f, hf⟩ := moments_total (l := l) hl.2 hd
    obtain ⟨f', hf'⟩ := moments_total (l := l) hl.2 hd'
    change Tensor.consValue (momentValue m.1 (some d)) (moments l (some d)) =
      Tensor.consValue (momentValue m.1 (some d')) (moments l (some d')) at h
    rw [hr, hf, hr', hf'] at h
    have h' : (Fin.cases r f : Fin (l.length+1) → ℝ) = Fin.cases r' f' := Option.some.inj h
    rcases List.mem_cons.mp hk with e | hk
    · subst e; rw [hr, hr']; exact congrArg some (congrFun h' 0)
    · refine moments_injective hl.2 hd hd' ?_ k hk
      rw [hf, hf']; exact congrArg some (funext fun i => congrFun h' i.succ)

theorem moments_congr : ∀ {l : List (Mark β)} {d d' : Option (D β)},
    (∀ m ∈ l, momentValue m.1 d = momentValue m.1 d') → moments l d = moments l d'
  | [], _, _, _ => rfl
  | m :: l, d, d', h => by
    show Tensor.consValue (momentValue m.1 d) (moments l d) = Tensor.consValue (momentValue m.1 d') (moments l d')
    rw [h m (List.mem_cons_self), moments_congr (l := l) (fun k hk => h k (List.mem_cons_of_mem _ hk))]

/-- Presentations with the same tuple of moments are there together. -/
theorem moments_values {l : List (Mark β)} (hne : l ≠ []) (hl : Marks l) {d d' : Option (D β)}
    (hd : AtomsValue d) (hd' : AtomsValue d') (h : moments l d = moments l d') :
    (d = none ∧ d' = none) ∨ ∃ e e', d = some e ∧ d' = some e' ∧ Atoms e ∧ Atoms e' ∧
      ∀ m ∈ l, momentValue m.1 (some e) = momentValue m.1 (some e') := by
  cases d with
  | none =>
    cases d' with
    | none => exact .inl ⟨rfl, rfl⟩
    | some e' =>
      obtain ⟨f, hf⟩ := moments_total hl (hd' e' rfl)
      rw [moments_none l hne, hf] at h; exact Option.noConfusion h
  | some e =>
    cases d' with
    | none =>
      obtain ⟨f, hf⟩ := moments_total hl (hd e rfl)
      rw [moments_none l hne, hf] at h; exact Option.noConfusion h
    | some e' => exact .inr ⟨e, e', rfl, rfl, hd e rfl, hd' e' rfl, moments_injective hl (hd e rfl) (hd' e' rfl) h⟩

/-- A composition with a finite combination of point masses through a kernel
whose moments are combinations by the weights of its point. -/
theorem moment_bind_span {l : List (Mark β)} (hl : Marks l) (u : δ → Option ℝ) {d : D β} (hd : Atoms d)
    (K : β → Option (D δ)) {M : β → Option ℝ} {c : Mark β → Option ℝ} (hK : ∀ a, momentValue u (K a) = M a) (hM : Spans l M c) :
    momentValue u (Distribution.bind d K) = combine (l.map fun m => (momentValue m.1 (some d), c m)) := by
  -- The moments of a combination of point masses for the weights, as numbers.
  have total : ∀ {e : D β}, Atoms e → ∃ f : Mark β → ℝ, ∀ m ∈ l, momentValue m.1 (some e) = some (f m) := fun {e} he =>
    ⟨fun m => (momentValue m.1 (some e)).getD 0, fun m hm => by
      obtain ⟨r, hr⟩ := atoms_moment m.1 (every_mem hl m hm).1 he
      show momentValue m.1 (some e) = some ((momentValue m.1 (some e)).getD 0)
      rw [hr]; rfl⟩
  induction hd with
  | dirac x =>
    show momentValue u (K x) = _
    rw [hK, hM x]
    refine congrArg combine (List.map_congr_left (fun m _ => ?_))
    rw [show some (Presentation.dirac x) = diracValue (some x) from rfl, moment_dirac]
  | @add a b ha hb ia ib =>
    show momentValue u (addValue _ _) = _
    obtain ⟨f, hf⟩ := total ha
    obtain ⟨g, hg⟩ := total hb
    rw [moment_add, ia, ib]
    rw [List.map_congr_left (g := fun m => (some (f m), c m)) (fun m hm => by rw [hf m hm]),
      List.map_congr_left (l := l) (f := fun m => (momentValue m.1 (some b), c m)) (g := fun m => (some (g m), c m)) (fun m hm => by show (momentValue m.1 (some b), c m) = _; rw [hg m hm]),
      ← combine_add f g (fun m => c m) l]
    refine congrArg combine (List.map_congr_left (fun m hm => ?_))
    have h : momentValue m.1 (some (.add a b)) = Value.add (momentValue m.1 (some a)) (momentValue m.1 (some b)) :=
      moment_add m.1 (some a) (some b)
    rw [h, hf m hm, hg m hm]; rfl
  | @scale r a ha ih =>
    show momentValue u (scaleValue _ _) = _
    obtain ⟨f, hf⟩ := total ha
    rw [moment_scale, ih, List.map_congr_left (g := fun m => (some (f m), c m)) (fun m hm => by rw [hf m hm]),
      ← combine_scale r f (fun m => c m) l]
    refine congrArg combine (List.map_congr_left (fun m hm => ?_))
    have h : momentValue m.1 (some (.scale r a)) = Value.mul (some r) (momentValue m.1 (some a)) :=
      moment_scale m.1 (some r) (some a)
    rw [h, hf m hm]; rfl

/-- The compositions of a draw read the recursion through its moments for the
weights: their sources read no calls, or each is a call through a kernel whose
moments are combinations of those of its compositions with the marks. -/
inductive Draw.Span (l : List (Mark β)) : {γ : Type} → (γ → Option ℝ) → Draw α β γ → Prop
  | dirac {γ : Type} {u : γ → Option ℝ} (v : α → Option γ) : Draw.Span l u (.dirac v)
  | const {γ : Type} {u : γ → Option ℝ} (d : α → Option (D γ)) (h : ∀ x, AtomsValue (d x)) : Draw.Span l u (.const d h)
  | call {u : β → Option ℝ} (a : α → Option α) (h : u ∈ l.map Prod.fst) : Draw.Span l u (.call a)
  | fail {γ : Type} {u : γ → Option ℝ} : Draw.Span l u .fail
  | add {γ : Type} {u : γ → Option ℝ} {p q : Draw α β γ} : Draw.Span l u p → Draw.Span l u q → Draw.Span l u (.add p q)
  | scale {γ : Type} {u : γ → Option ℝ} {r : α → Option ℝ} {p : Draw α β γ} : Draw.Span l u p → Draw.Span l u (.scale r p)
  | branch {γ : Type} {u : γ → Option ℝ} {t : α → Option Bool} {p q : Draw α β γ} :
      Draw.Span l u p → Draw.Span l u q → Draw.Span l u (.branch t p q)
  | bind_fixed {γ δ : Type} {u : δ → Option ℝ} {p : Draw α β γ} {k : γ → Draw α β δ} :
      (∀ a, Draw.Span l u (k a)) → (∀ g g' x, p.eval g x = p.eval g' x) → Draw.Span l u (.bind p k)
  | bind_call {δ : Type} {u : δ → Option ℝ} {arg : α → Option α} {k : β → Draw α β δ} :
      (∀ a, Draw.Span l u (k a)) →
      (∀ (V : α → Option (Fin l.length → ℝ)) x, Spans l (fun a => momentValue u ((k a).eval (table l V) x))
        (fun m => momentValue u (bindValue m.2 (some fun a => (k a).eval (table l V) x)))) →
      Draw.Span l u (.bind (.call arg) k)

/-- The moment of such a draw reads the results of the calls through their
moments for the weights only. -/
theorem span_local {l : List (Mark β)} (hne : l ≠ []) (hl : Marks l) (hr : Rows l l 0) {γ : Type}
    {u : γ → Option ℝ} {p : Draw α β γ} (h : p.Span l u) :
    ∀ {g g' : α → Option (D β)}, (∀ y, AtomsValue (g y)) → (∀ y, AtomsValue (g' y)) →
      (∀ y, moments l (g y) = moments l (g' y)) → ∀ x, momentValue u (p.eval g x) = momentValue u (p.eval g' x) := by
  induction h with
  | dirac v => intros; rfl
  | const d h => intros; rfl
  | @call u a h =>
    intro g g' hg hg' he x
    show momentValue u ((a x).bind g) = momentValue u ((a x).bind g')
    cases a x with
    | none => rfl
    | some y =>
      show momentValue u (g y) = momentValue u (g' y)
      obtain ⟨m, hm, hu⟩ := List.mem_map.mp h
      subst hu
      rcases moments_values hne hl (hg y) (hg' y) (he y) with ⟨h1, h2⟩ | ⟨e, e', h1, h2, _, _, h3⟩
      · rw [h1, h2]
      · rw [h1, h2]; exact h3 m hm
  | fail => intros; rfl
  | add _ _ ip iq =>
    intro g g' hg hg' he x
    show momentValue _ (addValue _ _) = momentValue _ (addValue _ _)
    rw [moment_add, moment_add, ip hg hg' he x, iq hg hg' he x]
  | scale _ ip =>
    intro g g' hg hg' he x
    show momentValue _ (scaleValue _ _) = momentValue _ (scaleValue _ _)
    rw [moment_scale, moment_scale, ip hg hg' he x]
  | @branch _ u t p q _ _ ip iq =>
    intro g g' hg hg' he x
    show momentValue u ((t x).bind _) = momentValue u ((t x).bind _)
    cases t x with
    | none => rfl
    | some b =>
      cases b
      · exact iq hg hg' he x
      · exact ip hg hg' he x
  | @bind_fixed _ _ u p k _ hs ik =>
    intro g g' hg hg' he x
    show momentValue u (bindValue (p.eval g x) _) = momentValue u (bindValue (p.eval g' x) _)
    rw [← hs g g' x]
    cases h1 : p.eval g x with
    | none => rfl
    | some d => exact moment_bind_congr u (atoms_eval g hg x p d h1) (fun a => ik a hg hg' he x)
  | @bind_call _ u arg k _ hs ik =>
    intro g g' hg hg' he x
    show momentValue u (bindValue ((arg x).bind g) _) = momentValue u (bindValue ((arg x).bind g') _)
    cases arg x with
    | none => rfl
    | some y =>
      -- The kernel reads the results at the sections of their moments.
      let V : α → Option (Fin l.length → ℝ) := fun y => moments l (g y)
      have hV : ∀ y, AtomsValue (table l V y) := fun y => spread_atoms _ l 0 hne hl
      have hT : ∀ y, moments l (table l V y) = V y := fun y => moments_table l hne hr (V y)
      have hKg : ∀ a, momentValue u ((k a).eval g x) = momentValue u ((k a).eval (table l V) x) :=
        fun a => ik a hg hV (fun y => (hT y).symm) x
      have hKg' : ∀ a, momentValue u ((k a).eval g' x) = momentValue u ((k a).eval (table l V) x) :=
        fun a => ik a hg' hV (fun y => ((he y).symm.trans (hT y).symm)) x
      show momentValue u (bindValue (g y) _) = momentValue u (bindValue (g' y) _)
      rcases moments_values hne hl (hg y) (hg' y) (he y) with ⟨h1, h2⟩ | ⟨e, e', h1, h2, ae, ae', h3⟩
      · rw [h1, h2]; rfl
      · rw [h1, h2]
        show momentValue u (Distribution.bind e _) = momentValue u (Distribution.bind e' _)
        rw [moment_bind_span hl u ae _ hKg (hs V x), moment_bind_span hl u ae' _ hKg' (hs V x)]
        exact congrArg combine (List.map_congr_left (fun m hm => by rw [h3 m hm]))

/-- The tuples of moments of a recursion that draws, where its compositions
read it through them, are the recursion on tuples whose rows are the moments
of its unfolding at the sections of given tuples. -/
theorem fixed_draw_moments (p : Draw α β β) (F : (α → Option (D β)) → Option (α → Option (D β)))
    (hF : ∀ g, (∀ y, AtomsValue (g y)) → F g = some (fun x => p.eval g x)) (l : List (Mark β)) (hne : l ≠ [])
    (hl : Marks l) (hr : Rows l l 0) (hp : Every (fun m => p.Span l m.1) l)
    (R : (α → Option (Fin l.length → ℝ)) → α → Option (Fin l.length → ℝ))
    (hR : (some fun V => some fun x => moments l ((F (table l V)).bind (fun k => k x)) :
        Option ((α → Option (Fin l.length → ℝ)) → Option (α → Option (Fin l.length → ℝ)))) = some fun V => some fun x => R V x)
    (a : Option α) :
    moments l ((fixedValue (some F)).bind (fun H => a.bind H)) =
      (fixedValue (some fun V => some (R V))).bind (fun H => a.bind H) := by
  have hstep : ∀ n, iterate F (n+1) = fun x => p.eval (iterate F n) x := draw_step p F hF
  have hT : ∀ (V : α → Option (Fin l.length → ℝ)) y, AtomsValue (table l V y) := fun V y => spread_atoms _ l 0 hne hl
  have hrow : ∀ V x, R V x = moments l (p.eval (table l V) x) := by
    intro V x
    have h' : (some fun x => R V x : Option (α → Option (Fin l.length → ℝ))) =
        some fun x => moments l ((F (table l V)).bind (fun k => k x)) := by
      have := congrFun (Option.some.inj hR) V
      exact this.symm
    have hx := congrFun (Option.some.inj h') x
    rw [hx, hF _ (hT V)]
    rfl
  have hiter : ∀ n, iterate (fun V => some (R V)) n = fun x => moments l (iterate F n x) := by
    intro n
    induction n with
    | zero => exact funext fun _ => (moments_none l hne).symm
    | succ n ih =>
      funext x
      show (some (R (iterate (fun V => some (R V)) n))).bind (fun k => k x) = moments l (iterate F (n+1) x)
      rw [ih, Option.some_bind, hrow, hstep n]
      refine moments_congr (fun m hm => span_local hne hl hr (every_mem hp m hm) (hT _) (draw_iterates p F hF n).1 ?_ x)
      exact fun y => moments_table l hne hr _
  have hfix : fixedValue (some fun V => some (R V)) =
      (fixedValue (some F)).map (fun H x => moments l (H x)) := by
    show some (fun x => settle (fun n => iterate (fun V => some (R V)) n x)) =
      some (fun x => moments l (settle (fun n => iterate F n x)))
    refine congrArg some (funext fun x => ?_)
    have h : (fun n => iterate (fun V => some (R V)) n x) = fun n => moments l (iterate F n x) :=
      funext fun n => congrFun (hiter n) x
    rw [h]
    exact settle_observe (moments l) (moments_none l hne) _ (draw_keeps p F hF x)
  rw [hfix]
  cases hv : fixedValue (some F) with
  | none => exact moments_none l hne
  | some H => cases a with
    | none => exact moments_none l hne
    | some x => rfl

theorem combine_entries (d : D β) (s : Mark β → Option ℝ) : ∀ (r : List (Mark β)) (n i : ℕ) (f : Fin n → ℝ),
    (∀ (k : ℕ) (h : k < r.length), ∃ h' : i + k < n, momentValue (r[k]).1 (some d) = some (f ⟨i + k, h'⟩)) →
      combine (r.map fun m => (momentValue m.1 (some d), s m)) =
        combine ((r.zipIdx i).map fun m => (Tensor.getValue (some f) (some m.2), s m.1))
  | [], _, _, _, _ => rfl
  | [m], n, i, f, h => by
    obtain ⟨h', h0⟩ := h 0 (by simp)
    show Value.mul (momentValue m.1 (some d)) (s m) = Value.mul (Tensor.getValue (some f) (some i)) (s m)
    have h0' : momentValue m.1 (some d) = some (f ⟨i, h'⟩) := h0
    have h1 : i < n := h'
    rw [h0']; simp [Tensor.getValue, h1]
  | m :: m' :: r, n, i, f, h => by
    obtain ⟨h', h0⟩ := h 0 (by simp)
    have h0' : momentValue m.1 (some d) = some (f ⟨i, h'⟩) := h0
    have h1 : i < n := h'
    have hr := combine_entries d s (m' :: r) n (i+1) f (fun k hk => by
      obtain ⟨h2, h3⟩ := h (k+1) (by simp only [List.length_cons] at hk ⊢; omega)
      refine ⟨by omega, ?_⟩
      have h3' : momentValue ((m' :: r)[k]).1 (some d) = some (f ⟨i + (k+1), h2⟩) := h3
      rw [h3']; congr 2; exact Fin.ext (by simp; omega))
    show Value.add (Value.mul (momentValue m.1 (some d)) (s m)) (combine ((m' :: r).map fun m => (momentValue m.1 (some d), s m))) =
      Value.add (Value.mul (Tensor.getValue (some f) (some i)) (s m)) (combine (((m' :: r).zipIdx (i+1)).map fun m => (Tensor.getValue (some f) (some m.2), s m.1)))
    rw [hr, h0']; simp [Tensor.getValue, h1]

theorem bind_points {d : D β} (hd : Atoms d) : Distribution.bind d (fun x => diracValue (some x)) = some d := by
  induction hd with
  | dirac x => rfl
  | add _ _ ia ib => show addValue _ _ = _; rw [ia, ib]; rfl
  | scale r _ ih => show scaleValue (some r) _ = _; rw [ih]; rfl

theorem moments_entry {l : List (Mark β)} (hl : Marks l) {d : D β} (hd : Atoms d) {f : Fin l.length → ℝ}
    (hf : moments l (some d) = some f) (k : ℕ) (hk : k < l.length) :
    momentValue (l[k]).1 (some d) = some (f ⟨k, hk⟩) := by
  let g : ℕ → ℝ := fun k => if h : k < l.length then (momentValue (l[k]).1 (some d)).getD 0 else 0
  have hg : ∀ (k : ℕ) (h : k < l.length), momentValue (l[k]).1 (some d) = some (g (0 + k)) := by
    intro k h
    obtain ⟨r, hr⟩ := atoms_moment (l[k]).1 (every_mem hl _ (List.getElem_mem h)).1 hd
    simp [g, h, hr]
  have h := moments_some (some d) l g 0 hg
  rw [hf] at h
  have h' := congrFun (Option.some.inj h) ⟨k, hk⟩
  rw [hg k hk, h']

/-- The moment of such a recursion for a weight that is the combination of its
moments at the marks by the weights, through the solved recursion on tuples. -/
theorem fixed_draw_span (p : Draw α β β) (F : (α → Option (D β)) → Option (α → Option (D β)))
    (hF : ∀ g, (∀ y, AtomsValue (g y)) → F g = some (fun x => p.eval g x)) (w : β → Option ℝ)
    (l : List (Mark β)) (hne : l ≠ []) (hl : Marks l) (hr : Rows l l 0) (hw : Spans l w (fun m => momentValue w m.2))
    (hp : Every (fun m => p.Span l m.1) l)
    (R : (α → Option (Fin l.length → ℝ)) → α → Option (Fin l.length → ℝ))
    (hR : (some fun V => some fun x => moments l ((F (table l V)).bind (fun k => k x)) :
        Option ((α → Option (Fin l.length → ℝ)) → Option (α → Option (Fin l.length → ℝ)))) = some fun V => some fun x => R V x)
    (a : Option α) :
    momentValue w ((fixedValue (some F)).bind (fun H => a.bind H)) =
      combine ((l.zipIdx 0).map fun m =>
        (Tensor.getValue ((fixedValue (some fun V => some (R V))).bind (fun H => a.bind H)) (some m.2), momentValue w m.1.2)) := by
  rw [← fixed_draw_moments p F hF l hne hl hr hp R hR a]
  have hd := fixed_draw_atoms p F hF a
  cases h : (fixedValue (some F)).bind (fun H => a.bind H) with
  | none =>
    rw [moments_none l hne]
    show none = _
    refine Eq.symm ?_
    have := combine_none (fun m : Mark β × ℕ => momentValue w m.1.2) (l.zipIdx 0) (by simpa using hne)
    exact this
  | some d =>
    have ad := hd d h
    obtain ⟨f, hf⟩ := moments_total hl ad
    rw [hf]
    have hid := moment_bind_span hl w ad (fun x => diracValue (some x)) (M := w) (fun x => moment_dirac w x) hw
    rw [bind_points ad] at hid
    rw [hid]
    exact combine_entries d (fun m => momentValue w m.2) l l.length 0 f (fun k hk =>
      ⟨by omega, by rw [moments_entry hl ad hf k hk]; congr 2; exact Fin.ext (by simp)⟩)

theorem pick_combine (x : ℕ → ℝ) (j : ℕ) (f : Mark β → Option ℝ × Option ℝ) : ∀ (r : List (Mark β)) (i : ℕ), r ≠ [] →
    (∀ (k : ℕ) (h : k < r.length), f (r[k]) = (some (if i + k = j then 1 else 0), some (x (i + k)))) →
      combine (r.map f) = some (if i ≤ j ∧ j < i + r.length then x j else 0)
  | [], _, h, _ => (h rfl).elim
  | [m], i, _, h => by
    have h0 : f m = (some (if i = j then 1 else 0), some (x i)) := h 0 (by simp)
    show Value.mul (f m).1 (f m).2 = _
    rw [h0]
    by_cases e : i = j
    · subst e; simp [Value.mul]
    · have e' : ¬ (i ≤ j ∧ j < i + 1) := by omega
      simp [Value.mul, e, e']
  | m :: m' :: r, i, _, h => by
    have h0 : f m = (some (if i = j then 1 else 0), some (x i)) := h 0 (by simp)
    have hr := pick_combine x j f (m' :: r) (i+1) (by simp) (fun k hk => by
      have h1 := h (k+1) (by simp only [List.length_cons] at hk ⊢; omega)
      rw [show i + 1 + k = i + (k + 1) by omega]; exact h1)
    show Value.add (Value.mul (f m).1 (f m).2) (combine ((m' :: r).map f)) = _
    rw [hr, h0]
    by_cases e : i = j
    · subst e
      have h1 : ¬ (i + 1 ≤ i ∧ i < i + 1 + (m' :: r).length) := by omega
      have h2 : i ≤ i ∧ i < i + (m :: m' :: r).length := ⟨le_rfl, by simp⟩
      rw [if_neg h1, if_pos h2]; simp [Value.add, Value.mul]
    · by_cases h1 : i + 1 ≤ j ∧ j < i + 1 + (m' :: r).length
      · have h2 : i ≤ j ∧ j < i + (m :: m' :: r).length := by
          refine ⟨by omega, ?_⟩
          have := h1.2; simp only [List.length_cons] at this ⊢; omega
        rw [if_pos h1, if_pos h2, if_neg e]; simp [Value.add, Value.mul]
      · have h2 : ¬ (i ≤ j ∧ j < i + (m :: m' :: r).length) := by
          intro h2; apply h1; refine ⟨by omega, ?_⟩
          have := h2.2; simp only [List.length_cons] at this ⊢; omega
        rw [if_neg h1, if_neg h2, if_neg e]; simp [Value.add, Value.mul]

theorem row_get {u : β → Option ℝ} {i : ℕ} : ∀ {l : List (Mark β)} {j : ℕ}, Row u i l j →
    ∀ (k : ℕ) (h : k < l.length), momentValue u (l[k]).2 = some (if j + k = i then 1 else 0)
  | [], _, _, _, h => absurd h (by simp)
  | m :: l, j, ⟨h0, _⟩, 0, _ => h0
  | m :: l, j, ⟨_, hr⟩, k+1, h => by
    have h1 := row_get hr k (by simp only [List.length_cons] at h; omega)
    rw [show j + 1 + k = j + (k + 1) by omega] at h1; exact h1

/-- Values that are there at all the marks, or at none, are at the point of a
mark that is a point mass the combination of them by the weights of it. -/
theorem spans_point {l : List (Mark β)} (hne : l ≠ []) (hr : Rows l l 0) {c : Mark β → Option ℝ}
    (hM : (∀ m ∈ l, c m = none) ∨ ∀ m ∈ l, ∃ r, c m = some r) (j : ℕ) (hj : j < l.length) {q : β}
    (hq : (l[j]).2 = diracValue (some q)) : c (l[j]) = combine (l.map fun m => (m.1 q, c m)) := by
  have hw : ∀ (k : ℕ) (h : k < l.length), (l[k]).1 q = some (if k = j then 1 else 0) := fun k h => by
    have h1 := row_get (rows_get l l 0 hr k h) j hj
    rw [hq, moment_dirac] at h1
    rw [h1]
    by_cases e : k = j
    · subst e; simp
    · have e' : ¬ (0 + j = 0 + k) := by omega
      rw [if_neg e', if_neg e]
  rcases hM with hM | hM
  · rw [hM _ (List.getElem_mem hj)]
    have h1 : l.map (fun m => (m.1 q, c m)) = l.map (fun m => (m.1 q, (none : Option ℝ))) :=
      List.map_congr_left (fun m hm => by rw [hM m hm])
    rw [h1]
    have hn : ∀ z : Option ℝ, Value.mul z none = none := fun z => by cases z <;> rfl
    cases l with
    | nil => exact (hne rfl).elim
    | cons m l =>
      cases l with
      | nil => show none = Value.mul _ none; rw [hn]
      | cons m' l => show none = Value.add (Value.mul _ none) _; rw [hn]; rfl
  · let x : ℕ → ℝ := fun k => if h : k < l.length then (c (l[k])).getD 0 else 0
    have hx : ∀ (k : ℕ) (h : k < l.length), c (l[k]) = some (x k) := fun k h => by
      obtain ⟨r, hr'⟩ := hM _ (List.getElem_mem h)
      simp [x, h, hr']
    rw [pick_combine x j (fun m => (m.1 q, c m)) l 0 hne (fun k h => by
      show ((l[k]).1 q, c (l[k])) = _
      rw [hw k h, hx k h]; simp), if_pos ⟨by omega, by omega⟩]
    exact hx j hj

/-- So at every natural, where the marks are the point masses at the naturals up
to `t` and the values from there on are such combinations. -/
theorem spans_first {l : List (Mark ℕ)} (hne : l ≠ []) (hr : Rows l l 0) {M : ℕ → Option ℝ} {c : Mark ℕ → Option ℝ} (t : ℕ)
    (hp : l.map Prod.snd = (List.range (t+1)).map (fun j => diracValue (some j)))
    (hc : ∀ (w : ℕ → Option ℝ) (j : ℕ), c (w, diracValue (some j)) = M j)
    (hM : (∀ m ∈ l, c m = none) ∨ ∀ m ∈ l, ∃ r, c m = some r)
    (tail : ∀ y, M (y + t) = combine (l.map fun m => (m.1 (y + t), c m))) : Spans l M c := by
  intro a
  by_cases h : a < t
  · have hlen : l.length = t + 1 := by have := congrArg List.length hp; simpa using this
    have ha : a < l.length := by omega
    have hq : (l[a]).2 = diracValue (some a) := by
      have h1 : (l.map Prod.snd)[a]'(by simpa using ha) = diracValue (some a) := by simp [hp]
      simpa using h1
    have h2 := spans_point hne hr hM a ha hq
    have h3 : c (l[a]) = M a := by
      have h4 := hc (l[a]).1 a
      rw [← hq] at h4; exact h4
    rw [h3] at h2; exact h2
  · have h1 := tail (a - t)
    rw [Nat.sub_add_cancel (by omega)] at h1; exact h1

theorem moment_there {w : β → Option ℝ} (hw : ∀ x, ∃ r, w x = some r) {d : Option (D β)} (hd : AtomsValue d) :
    (d = none ∧ momentValue w d = none) ∨ ∃ r, momentValue w d = some r := by
  cases d with
  | none => exact .inl ⟨rfl, rfl⟩
  | some e => exact .inr (atoms_moment w hw (hd e rfl))

/-- A weight that is there everywhere, combined so from a natural on. -/
theorem weight_first {l : List (Mark ℕ)} (hne : l ≠ []) (hl : Marks l) (hr : Rows l l 0) {w : ℕ → Option ℝ} (t : ℕ)
    (hp : l.map Prod.snd = (List.range (t+1)).map (fun j => diracValue (some j))) (hw : ∀ a, ∃ r, w a = some r)
    (tail : ∀ y, w (y + t) = combine (l.map fun m => (m.1 (y + t), momentValue w m.2))) :
    Spans l w (fun m => momentValue w m.2) :=
  spans_first hne hr t hp (fun _ j => moment_dirac w j) (.inr fun m hm => by
    obtain ⟨e, he, ha⟩ := (every_mem hl m hm).2
    rw [he]; exact atoms_moment w hw ha) tail

/-- A composition of a call through a kernel that is there at all the points or
at none, whose moments from a natural on are combinations of those at the
points. -/
theorem Draw.Span.bind_first {l : List (Mark ℕ)} {u : δ → Option ℝ} {arg : α → Option α} {k : ℕ → Draw α ℕ δ}
    (hk : ∀ a, Draw.Span l u (k a)) (hne : l ≠ []) (hl : Marks l) (hr : Rows l l 0) (hu : ∀ a, ∃ r, u a = some r) (t : ℕ)
    (hp : l.map Prod.snd = (List.range (t+1)).map (fun j => diracValue (some j)))
    (there : ∀ (V : α → Option (Fin l.length → ℝ)) x, Every (fun j => Binding.definedValue ((k j).eval (table l V) x) =
      Binding.definedValue ((k 0).eval (table l V) x)) (List.range (t+1)))
    (tail : ∀ (V : α → Option (Fin l.length → ℝ)) x y, momentValue u ((k (y + t)).eval (table l V) x) =
      combine (l.map fun m => (m.1 (y + t), momentValue u (bindValue m.2 (some fun a => (k a).eval (table l V) x))))) :
    Draw.Span l u (.bind (.call arg) k) := by
  refine .bind_call hk (fun V x => ?_)
  have hd : ∀ a, AtomsValue ((k a).eval (table l V) x) := fun a => atoms_eval _ (fun y => spread_atoms _ l 0 hne hl) x _
  have ht := every_mem (there V x)
  -- The kernel at the point of each mark.
  have hat : ∀ m ∈ l, ∃ j ∈ List.range (t+1), bindValue m.2 (some fun a => (k a).eval (table l V) x) = (k j).eval (table l V) x := by
    intro m hm
    have h1 : m.2 ∈ (List.range (t+1)).map (fun j => (diracValue (some j) : Option (D ℕ))) := by
      rw [← hp]; exact List.mem_map_of_mem hm
    obtain ⟨j, hj, he⟩ := List.mem_map.mp h1
    exact ⟨j, hj, by rw [← he]; rfl⟩
  refine spans_first (M := fun a => momentValue u ((k a).eval (table l V) x)) hne hr t hp (fun _ _ => rfl) ?_ (tail V x)
  rcases moment_there hu (hd 0) with ⟨h0, _⟩ | ⟨r, h0⟩
  · refine .inl (fun m hm => ?_)
    obtain ⟨j, hj, he⟩ := hat m hm
    have h1 := ht j hj
    rw [h0] at h1
    show momentValue u (bindValue m.2 (some fun a => (k a).eval (table l V) x)) = none
    rw [he]
    cases h2 : (k j).eval (table l V) x with
    | none => rfl
    | some e => rw [h2] at h1; simp [Binding.definedValue] at h1
  · refine .inr (fun m hm => ?_)
    obtain ⟨j, hj, he⟩ := hat m hm
    have h1 := ht j hj
    show ∃ r, momentValue u (bindValue m.2 (some fun a => (k a).eval (table l V) x)) = some r
    rw [he]
    rcases moment_there hu (hd j) with ⟨h2, _⟩ | h2
    · exfalso
      cases h3 : (k 0).eval (table l V) x with
      | none => rw [h3] at h0; exact Option.noConfusion h0
      | some e => rw [h2, h3] at h1; simp [Binding.definedValue] at h1
    · exact h2

/-- Functions that agree at a sum, read as the argument of an application. -/
theorem bind_sum {f g : ℕ → Option ℝ} (y t : ℕ) (h : (Functions.addN.apply (some y) (some t)).bind f =
    (Functions.addN.apply (some y) (some t)).bind g) : f (y + t) = g (y + t) := by
  have e : Functions.addN.apply (some y) (some t) = some (y + t) := by simp [Function2.apply, Functions.addN]
  rw [e] at h; exact h

theorem vector_none {P : (Fin 0 → γ) → Prop} (h : P Fin.elim0) : ∀ p, P p := fun p => by
  have e : p = Fin.elim0 := funext fun i => i.elim0
  rw [e]; exact h

theorem vector_all {n : ℕ} {P : (Fin (n+1) → γ) → Prop} (h : ∀ (x : γ) (r : Fin n → γ), P (Fin.cases x r)) : ∀ p, P p :=
  fun p => by
    have e : (Fin.cases (p 0) (fun i => p i.succ) : Fin (n+1) → γ) = p := funext fun i => Fin.cases rfl (fun _ => rfl) i
    have h' := h (p 0) (fun i => p i.succ)
    rwa [e] at h'

theorem boolean_all {P : Bool → Prop} (no : P false) (yes : P true) : ∀ b, P b := fun b => by
  cases b
  · exact no
  · exact yes

theorem unit_none {P : Unit → Prop} (h : P ()) : ∀ p, P p := fun _ => h

theorem pair_all {P : γ × δ → Prop} (h : ∀ x y, P (x, y)) : ∀ p, P p := fun p => h p.1 p.2

theorem every_nil {ι : Type} {P : ι → Prop} : Every P [] := trivial

theorem every_cons {ι : Type} {P : ι → Prop} {i : ι} {l : List ι} (h : P i) (hl : Every P l) : Every P (i :: l) := ⟨h, hl⟩

theorem row_nil {u : β → Option ℝ} {i j : ℕ} : Row u i [] j := trivial

theorem row_one {u : β → Option ℝ} {i j : ℕ} {m : Mark β} {l : List (Mark β)} (h : momentValue u m.2 = some 1) (e : j = i)
    (hl : Row u i l (j+1)) : Row u i (m :: l) j := ⟨by rw [h, if_pos e], hl⟩

theorem row_zero {u : β → Option ℝ} {i j : ℕ} {m : Mark β} {l : List (Mark β)} (h : momentValue u m.2 = some 0) (e : j ≠ i)
    (hl : Row u i l (j+1)) : Row u i (m :: l) j := ⟨by rw [h, if_neg e], hl⟩

theorem rows_nil {l : List (Mark β)} {i : ℕ} : Rows l [] i := trivial

theorem rows_cons {l r : List (Mark β)} {m : Mark β} {i : ℕ} (h : Row m.1 i l 0) (hr : Rows l r (i+1)) :
    Rows l (m :: r) i := ⟨h, hr⟩

theorem mark_mem (l : List (Mark β)) (i : ℕ) (h : i < l.length) : (l[i]).1 ∈ l.map Prod.fst :=
  List.mem_map.mpr ⟨l[i], List.getElem_mem h, rfl⟩

end QSym.Recursion
