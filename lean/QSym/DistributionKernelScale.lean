import QSym.DistributionKernelEquivalence

/-! A recursive distribution whose kernel scales every draw by one weight,
`μ d. δ(0) + bind d (λ n. q·δ(n+1))`, is the recursive distribution that scales
the composition instead, `μ d. δ(0) + q·bind d (λ n. δ(n+1))`, where `0 ≤ q`:
the two are different presentations, but at every round of their unfoldings
they present the same weights and visits, which is all that the limit reads.
Where `q` is missing or negative both are missing, since the seed is an atom
that the kernel reads in the second round. -/
noncomputable section
namespace QSym.Distribution.Atomic
open scoped ENNReal Classical

variable {α β : Type}

/-- The weights and visits of a composition: the weights of each atom spread
over the weights that its kernel presents there, and the visits of the
kernel at each visited atom. -/
def bindModel (m : Model α) (k : α → Model β) : Model β :=
  (fun y => ∑' a, m.1 a * (k a).1 y, ⋃ a ∈ m.2, (k a).2)

theorem Represents.zero_of_not_visited {d : D α} {w : Weights α} (h : Represents d w) {a : α}
    (ha : a ∉ visited d) : w a = 0 := by
  revert ha
  induction h with
  | zero => intro _; rfl
  | dirac b =>
    intro ha
    have hb : a ≠ b := by simpa using ha
    simp [atom, hb]
  | add _ _ ih jh =>
    intro ha
    rw [visited_add, Set.mem_union, not_or] at ha
    simp [ih ha.1, jh ha.2]
  | scale _ _ ih =>
    intro ha
    rw [visited_scale] at ha
    simp [ih ha]

theorem Represents.unique {d : D α} {w v : Weights α} (h : Represents d w) (g : Represents d v) : w = v := by
  induction h generalizing v with
  | zero => cases g; rfl
  | dirac a => cases g; rfl
  | add _ _ ih jh => cases g with | add gd ge => rw [ih gd, jh ge]
  | scale _ _ ih => cases g with | scale _ gd => rw [ih gd]

theorem Presents.unique {d : D α} {m n : Model α} (hm : Presents d m) (hn : Presents d n) : m = n :=
  Prod.ext (hm.1.unique hn.1) (hm.2.symm.trans hn.2)

theorem PresentsValue.unique {v : Option (D α)} {m n : Model α} (hm : PresentsValue v m)
    (hn : PresentsValue v n) : m = n := by
  obtain ⟨d, rfl, pd⟩ := hm
  obtain ⟨e, he, pe⟩ := hn
  cases Option.some.inj he
  exact pd.unique pe

private theorem add_models (u v : Option (D α)) (m : Model α) :
    PresentsValue (addValue u v) m ↔ ∃ a b, PresentsValue u a ∧ PresentsValue v b ∧ sumModel a b = m := by
  cases u with
  | none => simp [PresentsValue, add_none_left]
  | some d =>
    cases v with
    | none => simp [PresentsValue, add_none_right]
    | some e =>
      change PresentsValue (some (.add d e)) m ↔ _
      simp only [PresentsValue, Option.some.injEq, exists_eq_left']
      constructor
      · rcases m with ⟨w, live⟩
        rintro ⟨rep, visits⟩
        cases rep with
        | add hl hr =>
          exact ⟨(_, visited d), (_, visited e), ⟨hl, rfl⟩, ⟨hr, rfl⟩,
            Prod.ext rfl ((visited_add _ _).symm.trans visits)⟩
      · rintro ⟨a, b, ha, hb, rfl⟩; exact presents_sum ha hb

private theorem scale_models (q : Option ℝ) (u : Option (D α)) (m : Model α) :
    PresentsValue (scaleValue q u) m ↔ ∃ r a, q = some r ∧ 0 ≤ r ∧ PresentsValue u a ∧ scaleModel (ENNReal.ofReal r) a = m := by
  cases q with
  | none => simp [PresentsValue, scaleValue]
  | some r =>
    cases u with
    | none => simp [PresentsValue, scale_none_right]
    | some d =>
      change PresentsValue (some (.scale r d)) m ↔ _
      simp only [PresentsValue, Option.some.injEq, exists_eq_left']
      constructor
      · rcases m with ⟨w, live⟩
        rintro ⟨rep, visits⟩
        cases rep with
        | scale hr hd =>
          exact ⟨r, (_, visited d), rfl, hr, ⟨hd, rfl⟩, Prod.ext rfl ((visited_scale _ _).symm.trans visits)⟩
      · rintro ⟨_, a, rfl, hr, hd, rfl⟩; exact presents_scale hd hr

/-- Two choices of the models of a kernel that agree on the visited atoms
give one composition. -/
private theorem bindModel_congr {m : Model α} {d : D α} (hd : Presents d m)
    {f g : α → Model β} (agree : ∀ a ∈ m.2, f a = g a) : bindModel m f = bindModel m g := by
  refine Prod.ext (funext fun y => tsum_congr fun a => ?_) ?_
  · by_cases ha : a ∈ m.2
    · rw [agree a ha]
    · have : m.1 a = 0 := hd.1.zero_of_not_visited (by rw [hd.2]; exact ha)
      simp [this]
  · exact Set.iUnion₂_congr fun a ha => by rw [agree a ha]

private theorem bindModel_sum (a b : Model α) (f : α → Model β) :
    bindModel (sumModel a b) f = sumModel (bindModel a f) (bindModel b f) := by
  refine Prod.ext (funext fun y => ?_) ?_
  · change ∑' x, (a.1 x + b.1 x) * (f x).1 y = ∑' x, a.1 x * (f x).1 y + ∑' x, b.1 x * (f x).1 y
    simp only [add_mul]
    exact ENNReal.tsum_add
  · exact Set.biUnion_union _ _ _

private theorem bindModel_scale (c : ℝ≥0∞) (a : Model α) (f : α → Model β) :
    bindModel (scaleModel c a) f = scaleModel c (bindModel a f) := by
  refine Prod.ext (funext fun y => ?_) rfl
  change ∑' x, c * a.1 x * (f x).1 y = c * ∑' x, a.1 x * (f x).1 y
  simp only [mul_assoc]
  exact ENNReal.tsum_mul_left

/-- The models of a composition are read off the model of its source and the
models of its kernel at the visited atoms. -/
theorem bind_models (k : α → Option (D β)) (d : D α) (m : Model β) :
    PresentsValue (bind d k) m ↔
      ∃ md f, Presents d md ∧ (∀ a ∈ md.2, PresentsValue (k a) (f a)) ∧ bindModel md f = m := by
  induction d generalizing m with
  | invalid =>
    constructor
    · rintro ⟨_, h, _⟩; exact absurd h (by simp [bind])
    · rintro ⟨_, _, ⟨h, _⟩, _⟩; cases h
  | zero =>
    have hz : Presents (.zero : D α) ((fun _ => 0), ∅) := ⟨.zero, visited_zero⟩
    have hz' : Presents (.zero : D β) ((fun _ => 0), ∅) := ⟨.zero, visited_zero⟩
    have formula (f : α → Model β) : bindModel ((fun _ => 0), ∅) f = ((fun _ => 0), ∅) := by
      refine Prod.ext (funext fun y => ?_) ?_
      · simp [bindModel]
      · simp [bindModel]
    constructor
    · rintro ⟨e, he, pe⟩
      cases he
      refine ⟨_, fun _ => ((fun _ => 0), ∅), hz, fun a ha => by simp at ha, ?_⟩
      rw [formula]; exact (pe.unique hz').symm
    · rintro ⟨md, f, pd, -, rfl⟩
      cases pd.unique hz
      exact ⟨.zero, rfl, by rw [formula]; exact hz'⟩
  | dirac a =>
    have hd : Presents (.dirac a : D α) (atom a, {a}) := ⟨.dirac a, visited_dirac a⟩
    have formula (f : α → Model β) : bindModel (atom a, {a}) f = f a := by
      refine Prod.ext (funext fun y => ?_) ?_
      · change ∑' b, atom a b * (f b).1 y = (f a).1 y
        rw [tsum_eq_single a (fun b hb => by simp [atom, hb])]
        simp [atom]
      · simp [bindModel]
    constructor
    · intro h
      refine ⟨(atom a, {a}), fun _ => m, hd, fun b hb => ?_, formula _⟩
      have : b = a := by simpa using hb
      subst this; exact h
    · rintro ⟨md, f, pd, hf, rfl⟩
      cases pd.unique hd
      rw [formula]
      exact hf a (by simp)
  | density w v =>
    constructor
    · rintro ⟨e, he, pe⟩; cases he; exact absurd pe.1 (fun h => by cases h)
    · rintro ⟨_, _, ⟨h, _⟩, _⟩; cases h
  | integral g _ =>
    constructor
    · rintro ⟨e, he, pe⟩; cases he; exact absurd pe.1 (fun h => by cases h)
    · rintro ⟨_, _, ⟨h, _⟩, _⟩; cases h
  | sum g _ =>
    constructor
    · rintro ⟨e, he, pe⟩; cases he; exact absurd pe.1 (fun h => by cases h)
    · rintro ⟨_, _, ⟨h, _⟩, _⟩; cases h
  | add d e ih jh =>
    change PresentsValue (addValue (bind d k) (bind e k)) m ↔ _
    rw [add_models]
    constructor
    · rintro ⟨x, y, hx, hy, rfl⟩
      obtain ⟨md, f, pd, hf, rfl⟩ := (ih x).mp hx
      obtain ⟨me, g, pe, hg, rfl⟩ := (jh y).mp hy
      let h := fun a => if a ∈ md.2 then f a else g a
      have onD : ∀ a ∈ md.2, h a = f a := fun a ha => if_pos ha
      have onE : ∀ a ∈ me.2, h a = g a := by
        intro a ha
        by_cases hd : a ∈ md.2
        · change (if a ∈ md.2 then f a else g a) = g a
          rw [if_pos hd]; exact (hf a hd).unique (hg a ha)
        · exact if_neg hd
      refine ⟨sumModel md me, h, presents_sum pd pe, fun a ha => ?_, ?_⟩
      · rcases ha with ha | ha
        · rw [onD a ha]; exact hf a ha
        · rw [onE a ha]; exact hg a ha
      · rw [bindModel_sum, bindModel_congr pd onD, bindModel_congr pe onE]
    · rintro ⟨md, f, pd, hf, rfl⟩
      obtain ⟨rep, visits⟩ := pd
      rcases md with ⟨w, live⟩
      cases rep with
      | add hl hr =>
        have pl : Presents d (_, visited d) := ⟨hl, rfl⟩
        have pr : Presents e (_, visited e) := ⟨hr, rfl⟩
        have hv : live = visited d ∪ visited e := visits.symm.trans (visited_add _ _)
        subst hv
        refine ⟨bindModel (_, visited d) f, bindModel (_, visited e) f,
          (ih _).mpr ⟨_, f, pl, fun a ha => hf a (Or.inl ha), rfl⟩,
          (jh _).mpr ⟨_, f, pr, fun a ha => hf a (Or.inr ha), rfl⟩, ?_⟩
        exact (bindModel_sum (_, visited d) (_, visited e) f).symm
  | scale r d ih =>
    change PresentsValue (scaleValue (some r) (bind d k)) m ↔ _
    rw [scale_models]
    constructor
    · rintro ⟨r', x, hr', hr, hx, rfl⟩
      cases Option.some.inj hr'
      obtain ⟨md, f, pd, hf, rfl⟩ := (ih x).mp hx
      exact ⟨scaleModel (ENNReal.ofReal r) md, f, presents_scale pd hr, hf, bindModel_scale _ _ _⟩
    · rintro ⟨md, f, pd, hf, rfl⟩
      obtain ⟨rep, visits⟩ := pd
      rcases md with ⟨w, live⟩
      cases rep with
      | scale hr hd =>
        have pl : Presents d (_, visited d) := ⟨hd, rfl⟩
        have hv : live = visited d := visits.symm.trans (visited_scale _ _)
        subst hv
        exact ⟨r, bindModel (_, visited d) f, rfl, hr, (ih _).mpr ⟨_, f, pl, hf, rfl⟩,
          (bindModel_scale _ (_, visited d) f).symm⟩

/-- A composition reads only the model of its source. -/
theorem SameModels.bind_left {u v : Option (D α)} (h : SameModels u v) (k : Option (α → Option (D β))) :
    SameModels (bindValue u k) (bindValue v k) := by
  cases k with
  | none => simp only [bind_none_right]; exact SameModels.refl _
  | some k =>
    have source (d : D α) (md : Model α) : PresentsValue (some d) md ↔ Presents d md := by
      simp [PresentsValue]
    have reads (u : Option (D α)) (m : Model β) : PresentsValue (bindValue u (some k)) m ↔
        ∃ md f, PresentsValue u md ∧ (∀ a ∈ md.2, PresentsValue (k a) (f a)) ∧ bindModel md f = m := by
      cases u with
      | none => simp [PresentsValue, bind_none_left]
      | some d =>
        change PresentsValue (bind d k) m ↔ _
        rw [bind_models]
        simp only [source]
    intro m
    rw [reads, reads]
    exact exists_congr fun md => exists_congr fun f => and_congr_left fun _ => h md

/-- Scaling every draw of a kernel by one nonnegative weight presents what
scaling the composition presents. -/
theorem SameModels.bind_scale (r : ℝ) (hr : 0 ≤ r) (u : Option (D α)) (k : α → Option (D β)) :
    SameModels (bindValue u (some fun a => scaleValue (some r) (k a))) (scaleValue (some r) (bindValue u (some k))) := by
  cases u with
  | none => simp only [bind_none_left, scale_none_right]; exact SameModels.refl _
  | some d =>
    intro m
    change PresentsValue (bind d _) m ↔ PresentsValue (scaleValue (some r) (bind d k)) m
    rw [bind_models, scale_models]
    constructor
    · rintro ⟨md, f, pd, hf, rfl⟩
      have choice (a : α) : ∃ g : Model β, a ∈ md.2 → PresentsValue (k a) g ∧ f a = scaleModel (ENNReal.ofReal r) g := by
        by_cases ha : a ∈ md.2
        · obtain ⟨r', g, hr', _, hg, eq⟩ := (scale_models _ _ _).mp (hf a ha)
          cases Option.some.inj hr'
          exact ⟨g, fun _ => ⟨hg, eq.symm⟩⟩
        · exact ⟨f a, fun h => absurd h ha⟩
      choose g hg using choice
      refine ⟨r, bindModel md g, rfl, hr, (bind_models _ _ _).mpr ⟨md, g, pd, fun a ha => (hg a ha).1, rfl⟩, ?_⟩
      rw [bindModel_congr (g := fun a => scaleModel (ENNReal.ofReal r) (g a)) pd (fun a ha => (hg a ha).2)]
      refine Prod.ext (funext fun y => ?_) rfl
      change ENNReal.ofReal r * ∑' a, md.1 a * (g a).1 y = ∑' a, md.1 a * (ENNReal.ofReal r * (g a).1 y)
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun a => by ring
    · rintro ⟨r', x, hr', _, hx, rfl⟩
      cases Option.some.inj hr'
      obtain ⟨md, g, pd, hg, rfl⟩ := (bind_models _ _ _).mp hx
      refine ⟨md, fun a => scaleModel (ENNReal.ofReal r) (g a), pd, fun a ha => ?_, ?_⟩
      · exact (scale_models _ _ _).mpr ⟨r, g a, rfl, hr, hg a ha, rfl⟩
      · refine Prod.ext (funext fun y => ?_) rfl
        change ∑' a, md.1 a * (ENNReal.ofReal r * (g a).1 y) = ENNReal.ofReal r * ∑' a, md.1 a * (g a).1 y
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun a => by ring

/-- Bodies that present the same models on inputs that present the same
models have one fixed point: the limit reads the models of the rounds. -/
theorem fixed_same_models (f g : D α → Option (D α))
    (rows : ∀ u v, SameModels u v → SameModels (u.bind f) (v.bind g)) :
    fixedValue (some f) = fixedValue (some g) := by
  have stages (n : ℕ) : SameModels (iterateBody f n) (iterateBody g n) := by
    induction n with
    | zero => exact SameModels.refl _
    | succ n ih => exact rows _ _ ih
  show limitValue (iterateBody f) = limitValue (iterateBody g)
  apply limitValue_congr_chains
  intro s
  exact and_congr_right (fun _ => forall_congr' (fun n => stages n (s n)))

/-- An atom, or a scaled atom, as the seed of a recursive distribution. -/
def atomSeed (weighted : Bool) (w : Option ℝ) (a : Option α) : Option (D α) :=
  if weighted then scaleValue w (diracValue a) else diracValue a

/-- The second round of a recursive distribution seeded by an atom reads its
kernel at that atom: where the kernel presents nothing there, nor does the
round. -/
private theorem seed_reads {weighted : Bool} {w : Option ℝ} {a : Option α} {e : D α}
    (he : atomSeed weighted w a = some e) {k : α → Option (D α)} (absent : ∀ x m, ¬ PresentsValue (k x) m)
    (m : Model α) : ¬ PresentsValue (bind e k) m := by
  cases a with
  | none => cases weighted <;> cases w <;> cases he
  | some a =>
    cases weighted with
    | false =>
      cases he
      exact absent a m
    | true =>
      cases w with
      | none => cases he
      | some w =>
        cases he
        intro h
        change PresentsValue (scaleValue (some w) (k a)) m at h
        obtain ⟨_, x, _, _, hx, _⟩ := (scale_models _ _ _).mp h
        exact absent a x hx

/-- A kernel that scales every draw by `r` reads as the composition scaled by
`r`, under the test that `r` is nonnegative. The parts of the source body
are passed as functions of the recursive distribution that do not read it. -/
theorem fixed_kernel_scale (weighted : Bool) (W : D α → Option ℝ) (A : D α → Option α)
    (R : D α → α → Option ℝ) (R1 : D α → Option ℝ) (R0 : Option ℝ) (K : D α → α → Option (D α))
    (hW : ∀ d e, W d = W e) (hA : ∀ d e, A d = A e) (hR : ∀ d x, R d x = R0) (hR1 : ∀ d, R1 d = R0)
    (hK : ∀ d e x, K d x = K e x) :
    fixedValue (some fun d => addValue (atomSeed weighted (W d) (A d))
        (bindValue (some d) (some fun x => scaleValue (R d x) (K d x)))) =
      Binding.guardValue (Value.le (some ((0 : ℚ) : ℝ)) R0)
        (fixedValue (some fun d => addValue (atomSeed weighted (W d) (A d))
          (scaleValue (R1 d) (bindValue (some d) (some fun x => K d x))))) := by
  have left : (fun d => addValue (atomSeed weighted (W d) (A d))
      (bindValue (some d) (some fun x => scaleValue (R d x) (K d x)))) =
      fun d => addValue (atomSeed weighted (W .zero) (A .zero))
        (bindValue (some d) (some fun x => scaleValue R0 (K .zero x))) := by
    funext d; simp only [hW d .zero, hA d .zero, hR, hK d .zero]
  have right : (fun d => addValue (atomSeed weighted (W d) (A d))
      (scaleValue (R1 d) (bindValue (some d) (some fun x => K d x)))) =
      fun d => addValue (atomSeed weighted (W .zero) (A .zero))
        (scaleValue R0 (bindValue (some d) (some fun x => K .zero x))) := by
    funext d; simp only [hW d .zero, hA d .zero, hR1, hK d .zero]
  rw [left, right]
  generalize hE : atomSeed weighted (W .zero) (A .zero) = E
  generalize K .zero = k
  by_cases hr : ∃ r, R0 = some r ∧ 0 ≤ r
  · obtain ⟨r, rfl, hr⟩ := hr
    have test : Value.le (some ((0 : ℚ) : ℝ)) (some r) = some true := by simp [Value.le, hr]
    have pass (x : Option (D α)) : Binding.guardValue (some true) x = x := by simp [Binding.guardValue]
    rw [test, pass]
    apply fixed_same_models
    intro u v h
    have lhs : u.bind (fun d => addValue E (bindValue (some d) (some fun x => scaleValue (some r) (k x)))) =
        addValue E (bindValue u (some fun x => scaleValue (some r) (k x))) := by
      cases u with
      | none => simp only [Option.none_bind, bind_none_left, add_none_right]
      | some d => rfl
    have rhs : v.bind (fun d => addValue E (scaleValue (some r) (bindValue (some d) (some fun x => k x)))) =
        addValue E (scaleValue (some r) (bindValue v (some k))) := by
      cases v with
      | none => simp only [Option.none_bind, bind_none_left, scale_none_right, add_none_right]
      | some d => rfl
    rw [lhs, rhs]
    exact (SameModels.refl E).add ((SameModels.bind_scale r hr u k).trans ((h.bind_left (some k)).scale (some r)))
  · -- A missing or negative weight: the test fails, and the source is missing.
    have test : Value.le (some ((0 : ℚ) : ℝ)) R0 ≠ some true := by
      cases R0 with
      | none => simp [Value.le]
      | some r =>
        have : ¬ 0 ≤ r := fun h => hr ⟨r, rfl, h⟩
        simp [Value.le, this]
    have guard (x : Option (D α)) : Binding.guardValue (Value.le (some ((0 : ℚ) : ℝ)) R0) x = none := by
      unfold Binding.guardValue
      rw [if_neg]
      intro h
      exact test (eq_of_beq h)
    rw [guard]
    -- The kernel presents nothing at any atom.
    have absent : ∀ x m, ¬ PresentsValue (scaleValue R0 (k x)) m := by
      intro x m h
      obtain ⟨r, _, hr0, h0, _, _⟩ := (scale_models _ _ _).mp h
      exact hr ⟨r, hr0, h0⟩
    show limitValue (iterateBody _) = none
    cases E with
    | none => exact limitValue_missing (n := 1) rfl
    | some e =>
      apply limitValue_untracked
      rintro ⟨s, -, hs⟩
      obtain ⟨d, hd, pd⟩ := hs 2
      change addValue (some e) (bind (.add e .zero) (fun x => scaleValue R0 (k x))) = some d at hd
      obtain ⟨_, y, _, hy, _⟩ := (add_models _ _ _).mp ⟨d, hd, pd⟩
      change PresentsValue (addValue (bind e (fun x => scaleValue R0 (k x))) (some .zero)) y at hy
      obtain ⟨z, _, hz, _, _⟩ := (add_models _ _ _).mp hy
      exact seed_reads hE absent z hz

/-! The same reading for recursive distributions of reals, whose compositions
read their kernels through the real bind: it follows the constructors of the
bind on the finite combinations of point masses that present models. -/

private theorem realIntegralRows_no_model (rows : ℝ → D ℝ) (k : Weights ℝ) :
    ¬ Represents (GraphFibre.realIntegralRows rows) k := by
  unfold GraphFibre.realIntegralRows
  split_ifs
  · unfold GraphFibre.inLebesgueCoordinates
    dsimp only
    split_ifs <;> intro h <;> cases h
  · unfold AcceptedRay.chart
    intro h; cases h
  · unfold GraphFibre.IdentityFilter.chart
    intro h
    cases h
  · intro h; cases h

private theorem realBind_none_left (k : Option (α → Option (D ℝ))) :
    GraphFibre.realBindValue (none : Option (D α)) k = none := rfl

private theorem realBind_none_right (d : Option (D α)) :
    GraphFibre.realBindValue d (none : Option (α → Option (D ℝ))) = none := by
  cases d <;> rfl

theorem realBind_models (k : α → Option (D ℝ)) (d : D α) (m : Model ℝ) :
    PresentsValue (GraphFibre.realBind d k) m ↔
      ∃ md f, Presents d md ∧ (∀ a ∈ md.2, PresentsValue (k a) (f a)) ∧ bindModel md f = m := by
  induction d generalizing m with
  | invalid =>
    constructor
    · rintro ⟨_, h, _⟩; exact absurd h (by simp [GraphFibre.realBind])
    · rintro ⟨_, _, ⟨h, _⟩, _⟩; cases h
  | zero =>
    have hz : Presents (.zero : D α) ((fun _ => 0), ∅) := ⟨.zero, visited_zero⟩
    have hz' : Presents (.zero : D ℝ) ((fun _ => 0), ∅) := ⟨.zero, visited_zero⟩
    have formula (f : α → Model ℝ) : bindModel ((fun _ => 0), ∅) f = ((fun _ => 0), ∅) := by
      refine Prod.ext (funext fun y => ?_) ?_
      · simp [bindModel]
      · simp [bindModel]
    constructor
    · rintro ⟨e, he, pe⟩
      cases he
      refine ⟨_, fun _ => ((fun _ => 0), ∅), hz, fun a ha => by simp at ha, ?_⟩
      rw [formula]; exact (pe.unique hz').symm
    · rintro ⟨md, f, pd, -, rfl⟩
      cases pd.unique hz
      exact ⟨.zero, rfl, by rw [formula]; exact hz'⟩
  | dirac a =>
    have hd : Presents (.dirac a : D α) (atom a, {a}) := ⟨.dirac a, visited_dirac a⟩
    have formula (f : α → Model ℝ) : bindModel (atom a, {a}) f = f a := by
      refine Prod.ext (funext fun y => ?_) ?_
      · change ∑' b, atom a b * (f b).1 y = (f a).1 y
        rw [tsum_eq_single a (fun b hb => by simp [atom, hb])]
        simp [atom]
      · simp [bindModel]
    constructor
    · intro h
      refine ⟨(atom a, {a}), fun _ => m, hd, fun b hb => ?_, formula _⟩
      have : b = a := by simpa using hb
      subst this; exact h
    · rintro ⟨md, f, pd, hf, rfl⟩
      cases pd.unique hd
      rw [formula]
      exact hf a (by simp)
  | density w v =>
    constructor
    · rintro ⟨e, he, pe⟩
      change some (GraphFibre.realIntegralRows _) = some e at he
      cases he
      exact absurd pe.1 (realIntegralRows_no_model _ _)
    · rintro ⟨_, _, ⟨h, _⟩, _⟩; cases h
  | integral g _ =>
    constructor
    · rintro ⟨e, he, pe⟩
      change some (GraphFibre.realIntegralRows _) = some e at he
      cases he
      exact absurd pe.1 (realIntegralRows_no_model _ _)
    · rintro ⟨_, _, ⟨h, _⟩, _⟩; cases h
  | sum g _ =>
    constructor
    · rintro ⟨e, he, pe⟩; cases he; exact absurd pe.1 (fun h => by cases h)
    · rintro ⟨_, _, ⟨h, _⟩, _⟩; cases h
  | add d e ih jh =>
    change PresentsValue (addValue (GraphFibre.realBind d k) (GraphFibre.realBind e k)) m ↔ _
    rw [add_models]
    constructor
    · rintro ⟨x, y, hx, hy, rfl⟩
      obtain ⟨md, f, pd, hf, rfl⟩ := (ih x).mp hx
      obtain ⟨me, g, pe, hg, rfl⟩ := (jh y).mp hy
      let h := fun a => if a ∈ md.2 then f a else g a
      have onD : ∀ a ∈ md.2, h a = f a := fun a ha => if_pos ha
      have onE : ∀ a ∈ me.2, h a = g a := by
        intro a ha
        by_cases hd : a ∈ md.2
        · change (if a ∈ md.2 then f a else g a) = g a
          rw [if_pos hd]; exact (hf a hd).unique (hg a ha)
        · exact if_neg hd
      refine ⟨sumModel md me, h, presents_sum pd pe, fun a ha => ?_, ?_⟩
      · rcases ha with ha | ha
        · rw [onD a ha]; exact hf a ha
        · rw [onE a ha]; exact hg a ha
      · rw [bindModel_sum, bindModel_congr pd onD, bindModel_congr pe onE]
    · rintro ⟨md, f, pd, hf, rfl⟩
      obtain ⟨rep, visits⟩ := pd
      rcases md with ⟨w, live⟩
      cases rep with
      | add hl hr =>
        have pl : Presents d (_, visited d) := ⟨hl, rfl⟩
        have pr : Presents e (_, visited e) := ⟨hr, rfl⟩
        have hv : live = visited d ∪ visited e := visits.symm.trans (visited_add _ _)
        subst hv
        refine ⟨bindModel (_, visited d) f, bindModel (_, visited e) f,
          (ih _).mpr ⟨_, f, pl, fun a ha => hf a (Or.inl ha), rfl⟩,
          (jh _).mpr ⟨_, f, pr, fun a ha => hf a (Or.inr ha), rfl⟩, ?_⟩
        exact (bindModel_sum (_, visited d) (_, visited e) f).symm
  | scale r d ih =>
    change PresentsValue (scaleValue (some r) (GraphFibre.realBind d k)) m ↔ _
    rw [scale_models]
    constructor
    · rintro ⟨r', x, hr', hr, hx, rfl⟩
      cases Option.some.inj hr'
      obtain ⟨md, f, pd, hf, rfl⟩ := (ih x).mp hx
      exact ⟨scaleModel (ENNReal.ofReal r) md, f, presents_scale pd hr, hf, bindModel_scale _ _ _⟩
    · rintro ⟨md, f, pd, hf, rfl⟩
      obtain ⟨rep, visits⟩ := pd
      rcases md with ⟨w, live⟩
      cases rep with
      | scale hr hd =>
        have pl : Presents d (_, visited d) := ⟨hd, rfl⟩
        have hv : live = visited d := visits.symm.trans (visited_scale _ _)
        subst hv
        exact ⟨r, bindModel (_, visited d) f, rfl, hr, (ih _).mpr ⟨_, f, pl, hf, rfl⟩,
          (bindModel_scale _ (_, visited d) f).symm⟩

theorem SameModels.realBind_left {u v : Option (D α)} (h : SameModels u v) (k : Option (α → Option (D ℝ))) :
    SameModels (GraphFibre.realBindValue u k) (GraphFibre.realBindValue v k) := by
  cases k with
  | none => simp only [realBind_none_right]; exact SameModels.refl _
  | some k =>
    have source (d : D α) (md : Model α) : PresentsValue (some d) md ↔ Presents d md := by
      simp [PresentsValue]
    have reads (u : Option (D α)) (m : Model ℝ) : PresentsValue (GraphFibre.realBindValue u (some k)) m ↔
        ∃ md f, PresentsValue u md ∧ (∀ a ∈ md.2, PresentsValue (k a) (f a)) ∧ bindModel md f = m := by
      cases u with
      | none => simp [PresentsValue, realBind_none_left]
      | some d =>
        change PresentsValue (GraphFibre.realBind d k) m ↔ _
        rw [realBind_models]
        simp only [source]
    intro m
    rw [reads, reads]
    exact exists_congr fun md => exists_congr fun f => and_congr_left fun _ => h md

theorem SameModels.realBind_scale (r : ℝ) (hr : 0 ≤ r) (u : Option (D α)) (k : α → Option (D ℝ)) :
    SameModels (GraphFibre.realBindValue u (some fun a => scaleValue (some r) (k a)))
      (scaleValue (some r) (GraphFibre.realBindValue u (some k))) := by
  cases u with
  | none => simp only [realBind_none_left, scale_none_right]; exact SameModels.refl _
  | some d =>
    intro m
    change PresentsValue (GraphFibre.realBind d _) m ↔ PresentsValue (scaleValue (some r) (GraphFibre.realBind d k)) m
    rw [realBind_models, scale_models]
    constructor
    · rintro ⟨md, f, pd, hf, rfl⟩
      have choice (a : α) : ∃ g : Model ℝ, a ∈ md.2 → PresentsValue (k a) g ∧ f a = scaleModel (ENNReal.ofReal r) g := by
        by_cases ha : a ∈ md.2
        · obtain ⟨r', g, hr', _, hg, eq⟩ := (scale_models _ _ _).mp (hf a ha)
          cases Option.some.inj hr'
          exact ⟨g, fun _ => ⟨hg, eq.symm⟩⟩
        · exact ⟨f a, fun h => absurd h ha⟩
      choose g hg using choice
      refine ⟨r, bindModel md g, rfl, hr, (realBind_models _ _ _).mpr ⟨md, g, pd, fun a ha => (hg a ha).1, rfl⟩, ?_⟩
      rw [bindModel_congr (g := fun a => scaleModel (ENNReal.ofReal r) (g a)) pd (fun a ha => (hg a ha).2)]
      refine Prod.ext (funext fun y => ?_) rfl
      change ENNReal.ofReal r * ∑' a, md.1 a * (g a).1 y = ∑' a, md.1 a * (ENNReal.ofReal r * (g a).1 y)
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun a => by ring
    · rintro ⟨r', x, hr', _, hx, rfl⟩
      cases Option.some.inj hr'
      obtain ⟨md, g, pd, hg, rfl⟩ := (realBind_models _ _ _).mp hx
      refine ⟨md, fun a => scaleModel (ENNReal.ofReal r) (g a), pd, fun a ha => ?_, ?_⟩
      · exact (scale_models _ _ _).mpr ⟨r, g a, rfl, hr, hg a ha, rfl⟩
      · refine Prod.ext (funext fun y => ?_) rfl
        change ∑' a, md.1 a * (ENNReal.ofReal r * (g a).1 y) = ENNReal.ofReal r * ∑' a, md.1 a * (g a).1 y
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun a => by ring

private theorem seed_reads_real {weighted : Bool} {w : Option ℝ} {a : Option ℝ} {e : D ℝ}
    (he : atomSeed weighted w a = some e) {k : ℝ → Option (D ℝ)} (absent : ∀ x m, ¬ PresentsValue (k x) m)
    (m : Model ℝ) : ¬ PresentsValue (GraphFibre.realBind e k) m := by
  cases a with
  | none => cases weighted <;> cases w <;> cases he
  | some a =>
    cases weighted with
    | false =>
      cases he
      exact absent a m
    | true =>
      cases w with
      | none => cases he
      | some w =>
        cases he
        intro h
        change PresentsValue (scaleValue (some w) (k a)) m at h
        obtain ⟨_, x, _, _, hx, _⟩ := (scale_models _ _ _).mp h
        exact absent a x hx

/-- A kernel of reals that scales every draw by `r` reads as the composition
scaled by `r`, under the test that `r` is nonnegative. -/
theorem fixed_kernel_scale_real (weighted : Bool) (W : D ℝ → Option ℝ) (A : D ℝ → Option ℝ)
    (R : D ℝ → ℝ → Option ℝ) (R1 : D ℝ → Option ℝ) (R0 : Option ℝ) (K : D ℝ → ℝ → Option (D ℝ))
    (hW : ∀ d e, W d = W e) (hA : ∀ d e, A d = A e) (hR : ∀ d x, R d x = R0) (hR1 : ∀ d, R1 d = R0)
    (hK : ∀ d e x, K d x = K e x) :
    fixedValue (some fun d => addValue (atomSeed weighted (W d) (A d))
        (GraphFibre.realBindValue (some d) (some fun x => scaleValue (R d x) (K d x)))) =
      Binding.guardValue (Value.le (some ((0 : ℚ) : ℝ)) R0)
        (fixedValue (some fun d => addValue (atomSeed weighted (W d) (A d))
          (scaleValue (R1 d) (GraphFibre.realBindValue (some d) (some fun x => K d x))))) := by
  have left : (fun d => addValue (atomSeed weighted (W d) (A d))
      (GraphFibre.realBindValue (some d) (some fun x => scaleValue (R d x) (K d x)))) =
      fun d => addValue (atomSeed weighted (W .zero) (A .zero))
        (GraphFibre.realBindValue (some d) (some fun x => scaleValue R0 (K .zero x))) := by
    funext d; simp only [hW d .zero, hA d .zero, hR, hK d .zero]
  have right : (fun d => addValue (atomSeed weighted (W d) (A d))
      (scaleValue (R1 d) (GraphFibre.realBindValue (some d) (some fun x => K d x)))) =
      fun d => addValue (atomSeed weighted (W .zero) (A .zero))
        (scaleValue R0 (GraphFibre.realBindValue (some d) (some fun x => K .zero x))) := by
    funext d; simp only [hW d .zero, hA d .zero, hR1, hK d .zero]
  rw [left, right]
  generalize hE : atomSeed weighted (W .zero) (A .zero) = E
  generalize K .zero = k
  by_cases hr : ∃ r, R0 = some r ∧ 0 ≤ r
  · obtain ⟨r, rfl, hr⟩ := hr
    have test : Value.le (some ((0 : ℚ) : ℝ)) (some r) = some true := by simp [Value.le, hr]
    have pass (x : Option (D ℝ)) : Binding.guardValue (some true) x = x := by simp [Binding.guardValue]
    rw [test, pass]
    apply fixed_same_models
    intro u v h
    have lhs : u.bind (fun d => addValue E (GraphFibre.realBindValue (some d) (some fun x => scaleValue (some r) (k x)))) =
        addValue E (GraphFibre.realBindValue u (some fun x => scaleValue (some r) (k x))) := by
      cases u with
      | none => simp only [Option.none_bind, realBind_none_left, add_none_right]
      | some d => rfl
    have rhs : v.bind (fun d => addValue E (scaleValue (some r) (GraphFibre.realBindValue (some d) (some fun x => k x)))) =
        addValue E (scaleValue (some r) (GraphFibre.realBindValue v (some k))) := by
      cases v with
      | none => simp only [Option.none_bind, realBind_none_left, scale_none_right, add_none_right]
      | some d => rfl
    rw [lhs, rhs]
    exact (SameModels.refl E).add ((SameModels.realBind_scale r hr u k).trans ((h.realBind_left (some k)).scale (some r)))
  · have test : Value.le (some ((0 : ℚ) : ℝ)) R0 ≠ some true := by
      cases R0 with
      | none => simp [Value.le]
      | some r =>
        have : ¬ 0 ≤ r := fun h => hr ⟨r, rfl, h⟩
        simp [Value.le, this]
    have guard (x : Option (D ℝ)) : Binding.guardValue (Value.le (some ((0 : ℚ) : ℝ)) R0) x = none := by
      unfold Binding.guardValue
      rw [if_neg]
      intro h
      exact test (eq_of_beq h)
    rw [guard]
    have absent : ∀ x m, ¬ PresentsValue (scaleValue R0 (k x)) m := by
      intro x m h
      obtain ⟨r, _, hr0, h0, _, _⟩ := (scale_models _ _ _).mp h
      exact hr ⟨r, hr0, h0⟩
    show limitValue (iterateBody _) = none
    cases E with
    | none => exact limitValue_missing (n := 1) rfl
    | some e =>
      apply limitValue_untracked
      rintro ⟨s, -, hs⟩
      obtain ⟨d, hd, pd⟩ := hs 2
      change addValue (some e) (GraphFibre.realBind (.add e .zero) (fun x => scaleValue R0 (k x))) = some d at hd
      obtain ⟨_, y, _, hy, _⟩ := (add_models _ _ _).mp ⟨d, hd, pd⟩
      change PresentsValue (addValue (GraphFibre.realBind e (fun x => scaleValue R0 (k x))) (some .zero)) y at hy
      obtain ⟨z, _, hz, _, _⟩ := (add_models _ _ _).mp hy
      exact seed_reads_real hE absent z hz


end QSym.Distribution.Atomic
