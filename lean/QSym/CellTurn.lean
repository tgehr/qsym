import QSym.CellTree
import QSym.DensityCheck

/-!
Results that are not lines in a draw. The range of the draw is cut into parts,
and on each of them the draw is an expression in the result and the other draws.
So the result can take its place there.
-/
set_option linter.unusedSectionVars false
noncomputable section
namespace QSym.Distribution.Cells
open MeasureTheory Set RealTerm
variable [Values] [Knowledge] [Sound]
open Range (Between)
open Cylinder

/-! The law of a function of one variable. -/

/-- Where the numbers in a set have the weights `φ`, the law of `r` has the density `D`. -/
structure Pushes (φ r : ℝ → ℝ) (S : Set ℝ) (D : ℝ → ℝ) : Prop where
  nonneg (z : ℝ) : 0 ≤ D z
  test (ψ : ℝ → ℝ) : IntegrableOn (fun y => φ y * ψ (r y)) S → Integrable (fun z => D z * ψ z) ∧ ∫ z, D z * ψ z = ∫ y in S, φ y * ψ (r y)

section
variable {φ r D E : ℝ → ℝ}

theorem Pushes.void {S : Set ℝ} (m : MeasurableSet S) (h : ∀ y ∈ S, φ y = 0) : Pushes φ r S fun _ => 0 := by
  refine ⟨fun _ => le_rfl, fun ψ _ => ⟨by simp, ?_⟩⟩
  rw [setIntegral_congr_fun (g := fun _ => 0) m fun y hy => by dsimp only; rw [h y hy, zero_mul]]; simp

theorem Pushes.cut {lo hi : Option ℝ} {e : ℝ} (hl : ∀ a, lo = some a → a ≤ e) (hr : ∀ b, hi = some b → e ≤ b) (h : Pushes φ r (Between lo (some e)) D) (k : Pushes φ r (Between (some e) hi) E) :
    Pushes φ r (Between lo hi) fun z => D z + E z := by
  refine ⟨fun z => add_nonneg (h.nonneg z) (k.nonneg z), fun ψ i => ?_⟩
  have i1 := i.mono_set fun x (hx : x ∈ Between lo (some e)) => (⟨hx.1, fun b hb => (hx.2 e rfl).trans_le (hr b hb)⟩ : x ∈ Between lo hi)
  have i2 := i.mono_set fun x (hx : x ∈ Between (some e) hi) => (⟨fun a ha => (hl a ha).trans_lt (hx.1 e rfl), hx.2⟩ : x ∈ Between lo hi)
  obtain ⟨j1, v1⟩ := h.test ψ i1
  obtain ⟨j2, v2⟩ := k.test ψ i2
  have s : (fun z => (D z + E z) * ψ z) = fun z => D z * ψ z + E z * ψ z := funext fun z => add_mul _ _ _
  rw [s]
  exact ⟨j1.add j2, (integral_add j1 j2).trans (by rw [v1, v2]; exact (Range.Integral.cut hl hr ⟨i1, rfl⟩ ⟨i2, rfl⟩).2.symm)⟩

/-- A part where `g` is the inverse of the function. -/
theorem Pushes.part {S Z : Set ℝ} (mZ : MeasurableSet Z) {g g' d : ℝ → ℝ} (pos : ∀ y ∈ S, 0 ≤ φ y) (into : ∀ y ∈ S, r y ∈ Z ∧ g (r y) = y) (back : ∀ z ∈ Z, g z ∈ S ∧ r (g z) = z)
    (hd : ∀ z ∈ Z, HasDerivAt g (g' z) z ∧ |g' z| = d z) (hD : ∀ z, D z = Z.indicator (fun z => d z * φ (g z)) z) : Pushes φ r S D := by
  have image : g '' Z = S := Subset.antisymm (fun y ⟨z, hz, e⟩ => e ▸ (back z hz).1) fun y hy => ⟨r y, (into y hy).1, (into y hy).2⟩
  have inj : InjOn g Z := fun a ha b hb e => by rw [← (back a ha).2, ← (back b hb).2, e]
  have der : ∀ z ∈ Z, HasDerivWithinAt g (g' z) Z z := fun z hz => (hd z hz).1.hasDerivWithinAt
  have same : ∀ ψ : ℝ → ℝ, (fun z => D z * ψ z) = Z.indicator fun z => |g' z| • (φ (g z) * ψ (r (g z))) := fun ψ => funext fun z => by
    rw [hD]
    by_cases hz : z ∈ Z
    · rw [indicator_of_mem hz, indicator_of_mem hz, (hd z hz).2, (back z hz).2, smul_eq_mul, mul_assoc]
    · rw [indicator_of_not_mem hz, indicator_of_not_mem hz, zero_mul]
  refine ⟨fun z => ?_, fun ψ i => ?_⟩
  · rw [hD]
    exact indicator_nonneg (fun z hz => mul_nonneg ((hd z hz).2 ▸ abs_nonneg _) (pos _ (back z hz).1)) z
  · rw [same ψ]
    rw [← image] at i ⊢
    have k := (integrableOn_image_iff_integrableOn_abs_deriv_smul mZ der inj fun y => φ y * ψ (r y)).1 i
    exact ⟨(integrable_indicator_iff mZ).2 k, (integral_indicator mZ).trans (integral_image_eq_integral_abs_deriv_smul mZ der inj fun y => φ y * ψ (r y)).symm⟩
end

section
open Filter Topology
variable {φ r D : ℝ → ℝ}

/-- What goes from one number to another with a positive slope takes all values between them. -/
private theorem level_image {d : ℝ → ℝ} {lo hi : Option ℝ} {a b : ℝ} (o : ∀ a b, lo = some a → hi = some b → a < b) (hd : ∀ x ∈ Between lo hi, 0 < d x) (der : ∀ x ∈ Between lo hi, HasDerivAt r (d x) x)
    (la : Tendsto r (Range.start lo) (𝓝 a)) (lb : Tendsto r (Range.stop hi) (𝓝 b)) : StrictMonoOn r (Between lo hi) ∧ r '' Between lo hi = Ioo a b := by
  have connected : OrdConnected (Between lo hi) := ⟨fun x hx y hy z hz => ⟨fun c hc => (hx.1 c hc).trans_le hz.1, fun c hc => hz.2.trans_lt (hy.2 c hc)⟩⟩
  have cont : ContinuousOn r (Between lo hi) := fun x hx => (der x hx).continuousAt.continuousWithinAt
  have mono : StrictMonoOn r (Between lo hi) := strictMonoOn_of_deriv_pos connected.convex cont fun x hx => by
    rw [(Range.between_open lo hi).interior_eq] at hx
    rw [(der x hx).deriv]; exact hd x hx
  have opens := Range.between_open lo hi
  have near : ∀ x ∈ Between lo hi, (∀ᶠ y in Range.start lo, y ∈ Between lo hi ∧ y < x) ∧ ∀ᶠ y in Range.stop hi, y ∈ Between lo hi ∧ x < y := fun x hx => by
    constructor
    · cases lo with
      | none => exact (eventually_lt_atBot x).mono fun y hy => ⟨⟨fun c hc => (by cases hc), fun c hc => hy.trans (hx.2 c hc)⟩, hy⟩
      | some c => exact Filter.mem_of_superset (Ioo_mem_nhdsGT (hx.1 c rfl)) fun y hy => ⟨⟨fun e he => by cases he; exact hy.1, fun e he => hy.2.trans (hx.2 e he)⟩, hy.2⟩
    · cases hi with
      | none => exact (eventually_gt_atTop x).mono fun y hy => ⟨⟨fun c hc => (hx.1 c hc).trans hy, fun c hc => by cases hc⟩, hy⟩
      | some c => exact Filter.mem_of_superset (Ioo_mem_nhdsLT (hx.2 c rfl)) fun y hy => ⟨⟨fun e he => (hx.1 e he).trans hy.1, fun e he => by cases he; exact hy.2⟩, hy.1⟩
  have some_ : (Range.start lo).NeBot ∧ (Range.stop hi).NeBot := by
    constructor
    · cases lo with
      | none => exact atBot_neBot
      | some c => exact nhdsGT_neBot c
    · cases hi with
      | none => exact atTop_neBot
      | some c => exact nhdsLT_neBot c
  haveI := some_.1
  haveI := some_.2
  refine ⟨mono, Subset.antisymm ?_ fun z hz => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    constructor
    · obtain ⟨y, hy, l⟩ := (near x hx).1.exists
      exact (le_of_tendsto la ((near y hy).1.mono fun t ht => le_of_lt (mono ht.1 hy ht.2))).trans_lt (mono hy hx l)
    · obtain ⟨y, hy, l⟩ := (near x hx).2.exists
      exact (mono hx hy l).trans_le (ge_of_tendsto lb ((near y hy).2.mono fun t ht => le_of_lt (mono hy ht.1 ht.2)))
  · obtain ⟨x, hx⟩ := Range.between_nonempty o
    obtain ⟨u, hu, lu⟩ := ((near x hx).1.and (la.eventually_lt_const hz.1)).exists
    obtain ⟨v, hv, lv⟩ := ((near x hx).2.and (lb.eventually_const_lt hz.2)).exists
    exact connected.isPreconnected.intermediate_value hu.1 hv.1 cont ⟨le_of_lt lu, le_of_lt lv⟩

/-- A part where the weight is a multiple of the slope of a function that goes from one number to another. -/
theorem Pushes.level {lo hi : Option ℝ} {d : ℝ → ℝ} {q a b : ℝ} (o : ∀ a b, lo = some a → hi = some b → a < b) (hq : 0 ≤ q) (hφ : ∀ x ∈ Between lo hi, φ x = q * d x)
    (hd : ∀ x ∈ Between lo hi, 0 < d x) (der : ∀ x ∈ Between lo hi, HasDerivAt r (d x) x) (la : Tendsto r (Range.start lo) (𝓝 a)) (lb : Tendsto r (Range.stop hi) (𝓝 b)) :
    Pushes φ r (Between lo hi) ((Ioo a b).indicator fun _ => q) := by
  obtain ⟨mono, image⟩ := level_image o hd der la lb
  have mS := Range.between_measurable lo hi
  have within' : ∀ x ∈ Between lo hi, HasDerivWithinAt r (d x) (Between lo hi) x := fun x hx => (der x hx).hasDerivWithinAt
  have same : ∀ ψ : ℝ → ℝ, ∀ x ∈ Between lo hi, φ x * ψ (r x) = |d x| • (q * ψ (r x)) := fun ψ x hx => by rw [hφ x hx, abs_of_pos (hd x hx), smul_eq_mul]; ring
  have ind : ∀ ψ : ℝ → ℝ, (fun z => (Ioo a b).indicator (fun _ => q) z * ψ z) = (Ioo a b).indicator fun z => q * ψ z := fun ψ => funext fun z => by
    by_cases hz : z ∈ Ioo a b
    · rw [indicator_of_mem hz, indicator_of_mem hz]
    · rw [indicator_of_not_mem hz, indicator_of_not_mem hz, zero_mul]
  refine ⟨fun z => indicator_nonneg (fun _ _ => hq) z, fun ψ i => ?_⟩
  have i' := (integrableOn_image_iff_integrableOn_abs_deriv_smul mS within' mono.injOn fun z => q * ψ z).2 (i.congr_fun (same ψ) mS)
  have e := integral_image_eq_integral_abs_deriv_smul mS within' mono.injOn fun z => q * ψ z
  rw [image] at i' e
  rw [ind ψ]
  exact ⟨(integrable_indicator_iff measurableSet_Ioo).2 i', (integral_indicator measurableSet_Ioo).trans (e.trans (setIntegral_congr_fun mS fun x hx => (same ψ x hx).symm))⟩

/-- The law of the negation. -/
theorem Pushes.negated {S : Set ℝ} (h : Pushes φ (fun x => -r x) S D) : Pushes φ r S fun z => D (-z) := by
  refine ⟨fun z => h.nonneg (-z), fun ψ i => ?_⟩
  have e : ∀ x, φ x * ψ (r x) = φ x * (fun z => ψ (-z)) (-r x) := fun x => by dsimp only; rw [neg_neg]
  obtain ⟨j, v⟩ := h.test (fun z => ψ (-z)) (i.congr (.of_forall e))
  have flip : (fun z => D (-z) * ψ z) = fun z => (fun z => D z * ψ (-z)) (-z) := funext fun z => by dsimp only; rw [neg_neg]
  rw [flip]
  exact ⟨j.comp_neg, (integral_neg_eq_self (fun z => D z * ψ (-z)) volume).trans (v.trans (integral_congr_ae (.of_forall fun x => (e x).symm)))⟩

end

/-- The same for almost all values of other variables. -/
theorem pushed {U : Type} [MeasureSpace U] [SFinite (volume : Measure U)] {φ r D : ℝ × U → ℝ} (mD : Measurable D) (pos : ∀ q, 0 ≤ φ q)
    (h : ∀ᵐ u, Pushes (fun y => φ (y, u)) (fun y => r (y, u)) univ fun z => D (z, u)) {ψ : ℝ → ℝ} (mψ : Measurable ψ) (hi : Integrable (fun q => φ q * ψ (r q)) (volume.prod volume)) :
    Integrable (fun q : ℝ × U => D q * ψ q.1) (volume.prod volume) ∧ ∫ q : ℝ × U, D q * ψ q.1 ∂(volume.prod volume) = ∫ q, φ q * ψ (r q) ∂(volume.prod volume) := by
  have m : Measurable fun q : ℝ × U => D q * ψ q.1 := mD.mul (mψ.comp measurable_fst)
  obtain ⟨h1, h2⟩ := (integrable_prod_iff' hi.aestronglyMeasurable).1 hi
  have sides : ∀ᵐ u : U, Integrable (fun z => D (z, u) * ψ z) ∧ ∫ z, D (z, u) * ψ z = ∫ y, φ (y, u) * ψ (r (y, u)) := by
    filter_upwards [h, h1] with u hu iu
    have := hu.test ψ iu.integrableOn
    rwa [setIntegral_univ] at this
  have norms : ∀ᵐ u : U, ∫ y, ‖φ (y, u) * ψ (r (y, u))‖ = ∫ z, ‖D (z, u) * ψ z‖ := by
    filter_upwards [h, h1] with u hu iu
    have e : ∀ y, ‖φ (y, u) * ψ (r (y, u))‖ = φ (y, u) * |ψ (r (y, u))| := fun y => by rw [norm_mul, Real.norm_of_nonneg (pos _), Real.norm_eq_abs]
    have k : Integrable fun y => φ (y, u) * |ψ (r (y, u))| := iu.norm.congr (.of_forall e)
    have := (hu.test (fun z => |ψ z|) k.integrableOn).2
    rw [setIntegral_univ] at this
    rw [integral_congr_ae (.of_forall e), ← this]
    exact integral_congr_ae (.of_forall fun z => by dsimp only; rw [norm_mul, Real.norm_of_nonneg (hu.nonneg z), Real.norm_eq_abs])
  have i : Integrable (fun q : ℝ × U => D q * ψ q.1) (volume.prod volume) := (integrable_prod_iff' m.aestronglyMeasurable).2 ⟨sides.mono fun _ h => h.1, h2.congr norms⟩
  refine ⟨i, ?_⟩
  rw [integral_prod_symm _ i, integral_prod_symm _ hi]
  exact integral_congr_ae (sides.mono fun _ h => h.2)
#qsym_check_axioms pushed

/-! How a draw is found from the result. -/

/-- This is for all values of the other draws. The draw, or the result in its place, is the first variable, and the others stand behind it. -/
inductive Turn where
  /-- More facts about the other draws. -/
  | note (ns : List Note) (T : Turn)
  /-- The weights are zero in this part of the range. -/
  | void (ns : List Note) (y : Way)
  /-- The range of the draw is cut in two at a number. -/
  | cut (e : Term) (a b : Turn)
  /-- An expression in the other draws is positive, or it is negative. -/
  | sign (e : Term) (a b : Turn)
  /-- The draw is `g` where the result is between two ends. The derivative has the absolute value `d`. There are notes for the draw in its range, and for the result between the ends. -/
  | part (ns ms : List Note) (lo hi : Option Term) (g d : Term) (up : Bool) (y : Option Way) (N N' N'' : Option Names)
  /-- The weight is `q` times the slope `d` of the result or of its negation, and the result goes from `a` to `b` or back. So the density is `q` between them. -/
  | level (ns : List Note) (a b q d : Term) (up : Bool) (y : Way) (N N' A B : Option Names) (l r : List Pole)

/-- The expressions whose signs are used. -/
def Turn.signs : Turn → List Term
  | .void _ _ | .part .. | .level .. => []
  | .note _ T => T.signs
  | .cut _ a b => a.signs ++ b.signs
  | .sign e a b => e :: (a.signs ++ b.signs)

/-- An expression in the place of the first variable. -/
def placed (g : Term) : ℕ → Term
  | 0 => g
  | i + 1 => .atom (i + 1)

theorem placed_value (g : Term) (x : ℝ) (us : List ℝ) : ∀ i, (placed g i).denote (x :: us) = atomAt (g.denote (x :: us) :: us) i
  | 0 => rfl
  | _ + 1 => rfl

/-- An expression is between two ends, which do not read the first variable. -/
def lies (hs : List Fact) (t : Term) (lo hi : Option Term) : Bool :=
  (match lo with | some l => (t.minus l.up).evident hs .above | none => true) && (match hi with | some h => (h.up.minus t).evident hs .above | none => true)

theorem lies_spec {hs : List Fact} {x : ℝ} {us : List ℝ} (k : ∀ f ∈ hs, Fact.holds (x :: us) f) {t : Term} {lo hi : Option Term} (h : lies hs t lo hi = true) :
    t.denote (x :: us) ∈ Between (lo.map (Term.denote us)) (hi.map (Term.denote us)) := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
  refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨l, rfl, rfl⟩ := Option.map_eq_some_iff.1 ha
    have t : 0 < Term.denote (x :: us) _ := Term.evident_spec (g := .above) k h1
    rw [Term.minus_value, Term.up_value] at t
    exact sub_pos.1 t
  · obtain ⟨l, rfl, rfl⟩ := Option.map_eq_some_iff.1 hb
    have t : 0 < Term.denote (x :: us) _ := Term.evident_spec (g := .above) k h2
    rw [Term.minus_value, Term.up_value] at t
    exact sub_pos.1 t

/-- A function where the first variable is between two ends. -/
def ranged : Option Term → Option Term → Piece → Piece
  | some l, some h, p => .mask (.and (.lt l.up (.atom 0)) (.lt (.atom 0) h.up)) p
  | some l, none, p => .mask (.lt l.up (.atom 0)) p
  | none, some h, p => .mask (.lt (.atom 0) h.up) p
  | none, none, p => p

theorem ranged_value (lo hi : Option Term) (p : Piece) (z : ℝ) (us : List ℝ) :
    (ranged lo hi p).denote (z :: us) = (Between (lo.map (Term.denote us)) (hi.map (Term.denote us))).indicator (fun z => p.denote (z :: us)) z := by
  classical
  have lt : ∀ {a b : Term}, (Cond.lt a b).holds (z :: us) = decide (a.denote (z :: us) < b.denote (z :: us)) := rfl
  have here : (Term.atom 0).denote (z :: us) = z := rfl
  cases lo <;> cases hi
  · simp [ranged, Range.between_none]
  · rename_i h
    show (if (Cond.lt _ _).holds _ = true then _ else (0 : ℝ)) = _
    rw [lt, Term.up_value, here, indicator_apply]; simp [Between]
  · rename_i l
    show (if (Cond.lt _ _).holds _ = true then _ else (0 : ℝ)) = _
    rw [lt, Term.up_value, here, indicator_apply]; simp [Between]
  · rename_i l h
    show (if ((Cond.lt _ _).holds _ && (Cond.lt _ _).holds _) = true then _ else (0 : ℝ)) = _
    rw [lt, lt, Term.up_value, Term.up_value, here, indicator_apply]; simp [Between]

/-- The density of the result, as a sum. The draw has the weight `w`. -/
def Turn.image (w : Piece) (r : Term) : Turn → List Fact → Option Term → Option Term → Option (List Piece)
  | .note ns T, hs, lo, hi => (noted ns hs).bind fun hs => T.image w r hs lo hi
  | .void ns y, hs, lo, hi => (noted ns (within lo hi ++ hs.map Fact.up)).bind fun ks => match w.along ks y with
    | some .zero => some []
    | _ => none
  | .cut e a b, hs, lo, hi => bif ordered hs lo (some e) && ordered hs (some e) hi then
      (a.image w r hs lo (some e)).bind fun ps => (b.image w r hs (some e) hi).map (ps ++ ·) else none
  | .sign e a b, hs, lo, hi => (a.image w r ((.above, e) :: hs) lo hi).bind fun ps => (b.image w r ((.above, e.negate) :: hs) lo hi).map fun qs =>
      ps.map (.mask (.lt .zero e.up)) ++ qs.map (.mask (.lt e.up .zero))
  | .part ns ms lo' hi' g d up y N N' N'', hs, lo, hi =>
    (noted ns (within lo hi ++ hs.map Fact.up)).bind fun ks => (noted ms (within lo' hi' ++ hs.map Fact.up)).bind fun js =>
      bif lies ks r lo' hi' && (g.put (placed r)).agrees ks N (.atom 0) && (lies js g lo hi && (r.put (placed g)).agrees js N' (.atom 0)) &&
          ((g.poles.all fun p => p.evident js .apart) && (d.evident js .least && g.diff.agrees js N'' (bif up then d else d.negate)))
      then Option.map (fun w : Piece => [ranged lo' hi' (.mul (.term d) (w.put (placed g)))]) (match y with
        | some y => (w.along ks y).map Piece.term
        | none => some w)
      else none
  | .level ns a b q d up y N N' A B zs zs', hs, lo, hi =>
    (noted ns (within lo hi ++ hs.map Fact.up)).bind fun ks => (w.along ks y).bind fun t => (sharpAt false ks hs r zs lo).bind fun s => (sharpAt true ks hs r zs' hi).bind fun e =>
      bif (proper hs lo hi && q.evident hs .least) && (t.agrees ks N (q.up.times d) && d.evident ks .above) && ((r.poles.all fun p => p.evident ks .apart) && r.diff.agrees ks N' (bif up then d else d.negate)) &&
          ((bif up then s else e).agrees hs A a && (bif up then e else s).agrees hs B b)
      then some [ranged (some a) (some b) (.term q.up)] else none

theorem Turn.image_spec {w : Piece} {r : Term} {us : List ℝ} (pos : ∀ y, 0 ≤ w.denote (y :: us)) : ∀ {T : Turn} {hs : List Fact} {lo hi : Option Term} {ps : List Piece},
    T.image w r hs lo hi = some ps → (∀ f ∈ hs, Fact.holds us f) → (∀ e ∈ T.signs, e.denote us ≠ 0) →
    Pushes (fun y => w.denote (y :: us)) (fun y => r.denote (y :: us)) (Between (lo.map (Term.denote us)) (hi.map (Term.denote us))) (fun z => (ps.map fun p => p.denote (z :: us)).sum) ∧
      ∀ p ∈ ps, ∀ z, 0 ≤ p.denote (z :: us) := by
  intro T
  induction T with
  | note ns T ih =>
    intro hs lo hi ps h k n
    obtain ⟨ks, hk, h⟩ := Option.bind_eq_some_iff.1 h
    exact ih h (noted_spec hk k) n
  | void ns y =>
    intro hs lo hi ps h k _
    obtain ⟨ks, hk, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · rename_i z
      cases h
      exact ⟨Pushes.void (Range.between_measurable _ _) fun x hx => Piece.along_value (t := .zero) (noted_spec hk (inside_holds k hx)) z, fun _ h => absurd h List.not_mem_nil⟩
    · cases h
  | cut c a b iha ihb =>
    intro hs lo hi ps h k n
    unfold image at h
    rw [Bool.cond_eq_ite] at h
    split_ifs at h with o
    obtain ⟨o1, o2⟩ := Bool.and_eq_true_iff.1 o
    obtain ⟨as, ha, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨p1, q1⟩ := iha ha k fun e he => n e (List.mem_append_left _ he)
    obtain ⟨p2, q2⟩ := ihb hb k fun e he => n e (List.mem_append_right _ he)
    refine ⟨?_, fun p hp => (List.mem_append.1 hp).elim (q1 p) (q2 p)⟩
    simp only [List.map_append, List.sum_append]
    refine Pushes.cut (fun a ha => ?_) (fun b hb => ?_) p1 p2
    · obtain ⟨l, rfl, rfl⟩ := Option.map_eq_some_iff.1 ha
      have := Term.evident_spec (g := .least) k o1
      exact sub_nonneg.1 (Term.minus_value us c l ▸ this)
    · obtain ⟨l, rfl, rfl⟩ := Option.map_eq_some_iff.1 hb
      have := Term.evident_spec (g := .least) k o2
      exact sub_nonneg.1 (Term.minus_value us l c ▸ this)
  | sign c a b iha ihb =>
    intro hs lo hi ps h k n
    obtain ⟨as, ha, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.1 h
    have masks : ∀ (C : Cond) (qs : List Piece) (z : ℝ), ((qs.map (Piece.mask C)).map fun p => p.denote (z :: us)).sum = if C.holds (z :: us) = true then (qs.map fun p => p.denote (z :: us)).sum else 0 := fun C qs z => by
      rw [List.map_map]
      split_ifs with hC
      · exact congrArg List.sum (List.map_congr_left fun p _ => if_pos hC)
      · exact List.sum_eq_zero fun x hx => by obtain ⟨p, _, rfl⟩ := List.mem_map.1 hx; exact if_neg hC
    have up : ∀ z, (Cond.lt .zero c.up).holds (z :: us) = decide (0 < c.denote us) := fun z => by rw [← Term.up_value c z us]; rfl
    have down : ∀ z, (Cond.lt c.up .zero).holds (z :: us) = decide (c.denote us < 0) := fun z => by rw [← Term.up_value c z us]; rfl
    have cases_ : ∀ (C : Cond) (qs : List Piece), (∀ p ∈ qs, ∀ z, C.holds (z :: us) = true → 0 ≤ p.denote (z :: us)) → ∀ p ∈ qs.map (Piece.mask C), ∀ z, 0 ≤ p.denote (z :: us) := fun C qs h p hp z => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      show 0 ≤ if C.holds (z :: us) = true then q.denote (z :: us) else 0
      split_ifs with hC
      · exact h q hq z hC
      · exact le_rfl
    have hc : c.denote us ≠ 0 := n c (List.mem_cons_self ..)
    simp only [List.map_append, List.sum_append, masks, up, down, decide_eq_true_eq]
    rcases lt_or_gt_of_ne hc with l | l
    · obtain ⟨p2, q2⟩ := ihb hb (fun f hf => (List.mem_cons.1 hf).elim (fun e => e ▸ show 0 < Term.denote us _ by rw [Term.negate_value]; exact neg_pos.2 l) (k f))
        fun e he => n e (List.mem_cons_of_mem _ (List.mem_append_right _ he))
      simp only [if_neg (lt_asymm l), if_pos l, zero_add]
      refine ⟨p2, fun p hp => (List.mem_append.1 hp).elim (cases_ _ _ (fun q hq z hC => ?_) p) (cases_ _ _ (fun q hq z _ => q2 q hq z) p)⟩
      rw [up, decide_eq_true_eq] at hC; exact absurd hC (lt_asymm l)
    · have l : 0 < c.denote us := l
      obtain ⟨p1, q1⟩ := iha ha (fun f hf => (List.mem_cons.1 hf).elim (fun e => e ▸ l) (k f)) fun e he => n e (List.mem_cons_of_mem _ (List.mem_append_left _ he))
      simp only [if_neg (lt_asymm l), if_pos l, add_zero]
      refine ⟨p1, fun p hp => (List.mem_append.1 hp).elim (cases_ _ _ (fun q hq z _ => q1 q hq z) p) (cases_ _ _ (fun q hq z hC => ?_) p)⟩
      rw [down, decide_eq_true_eq] at hC; exact absurd hC (lt_asymm l)
  | part ns ms lo' hi' g d up y N N' N'' =>
    intro hs lo hi ps h k _
    obtain ⟨ks, hk, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨js, hj, h⟩ := Option.bind_eq_some_iff.1 h
    rw [Bool.cond_eq_ite] at h
    split_ifs at h with o
    obtain ⟨w', hw, rfl⟩ := Option.map_eq_some_iff.1 h
    simp only [Bool.and_eq_true] at o
    obtain ⟨⟨⟨o1, o2⟩, o3, o4⟩, o5, o6, o7⟩ := o
    have fy : ∀ x ∈ Between (lo.map (Term.denote us)) (hi.map (Term.denote us)), ∀ f ∈ ks, Fact.holds (x :: us) f := fun x hx => noted_spec hk (inside_holds k hx)
    have fz : ∀ z ∈ Between (lo'.map (Term.denote us)) (hi'.map (Term.denote us)), ∀ f ∈ js, Fact.holds (z :: us) f := fun z hz => noted_spec hj (inside_holds k hz)
    have same : ∀ x ∈ Between (lo.map (Term.denote us)) (hi.map (Term.denote us)), w'.denote (x :: us) = w.denote (x :: us) := fun x hx => by
      cases y with
      | none => cases hw; rfl
      | some y =>
        obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hw
        exact (Piece.along_value (fy x hx) ht).symm
    have value : ∀ z, (ranged lo' hi' (.mul (.term d) (w'.put (placed g)))).denote (z :: us) =
        (Between (lo'.map (Term.denote us)) (hi'.map (Term.denote us))).indicator (fun z => d.denote (z :: us) * w.denote (g.denote (z :: us) :: us)) z := fun z => by
      rw [ranged_value]
      by_cases hz : z ∈ Between (lo'.map (Term.denote us)) (hi'.map (Term.denote us))
      · rw [indicator_of_mem hz, indicator_of_mem hz]
        show d.denote _ * (w'.put _).denote _ = _
        rw [Piece.put_value (placed_value g z us), same _ (lies_spec (fz z hz) o3)]
      · rw [indicator_of_not_mem hz, indicator_of_not_mem hz]
    have positive : ∀ z ∈ Between (lo'.map (Term.denote us)) (hi'.map (Term.denote us)), 0 ≤ d.denote (z :: us) := fun z hz => Term.evident_spec (g := .least) (fz z hz) o6
    refine ⟨Pushes.part (g := fun z => g.denote (z :: us)) (g' := fun z => g.diff.denote (z :: us)) (d := fun z => d.denote (z :: us)) (Range.between_measurable _ _) (fun y _ => pos y)
      (fun x hx => ⟨lies_spec (fy x hx) o1, ?_⟩) (fun z hz => ⟨lies_spec (fz z hz) o3, ?_⟩) (fun z hz => ⟨Term.diff_value us fun p hp => Term.evident_spec (fz z hz) (List.all_eq_true.1 o5 p hp), ?_⟩) fun z => ?_, fun p hp z => ?_⟩
    · show g.denote (r.denote (x :: us) :: us) = x
      rw [← Term.put_value (placed_value r x us) g]; exact Term.agrees_value (fy x hx) o2
    · show r.denote (g.denote (z :: us) :: us) = z
      rw [← Term.put_value (placed_value g z us) r]; exact Term.agrees_value (fz z hz) o4
    · have p := positive z hz
      dsimp only
      rw [Term.agrees_value (fz z hz) o7]
      cases up with
      | true => exact abs_of_nonneg p
      | false => show |d.negate.denote _| = _; rw [Term.negate_value, abs_neg, abs_of_nonneg p]
    · show ([_].map _).sum = _
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; exact value z
    · rw [List.mem_singleton.1 hp, value]
      exact indicator_nonneg (fun z hz => mul_nonneg (positive z hz) (pos _)) z
  | level ns a b q d up y N N' A B zs zs' =>
    intro hs lo hi ps h k _
    obtain ⟨ks, hk, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨s, hs', h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.1 h
    rw [Bool.cond_eq_ite] at h
    split_ifs at h with c
    cases h
    simp only [Bool.and_eq_true] at c
    obtain ⟨⟨⟨⟨c1, c2⟩, c3, c4⟩, c5, c6⟩, c7, c8⟩ := c
    have fy : ∀ x ∈ Between (lo.map (Term.denote us)) (hi.map (Term.denote us)), ∀ f ∈ ks, Fact.holds (x :: us) f := fun x hx => noted_spec hk (inside_holds k hx)
    have o := proper_value k c1
    have hq : 0 ≤ q.denote us := Term.evident_spec (g := .least) k c2
    have weight : ∀ x ∈ Between (lo.map (Term.denote us)) (hi.map (Term.denote us)), w.denote (x :: us) = q.denote us * d.denote (x :: us) := fun x hx => by
      rw [Piece.along_value (fy x hx) ht, Term.agrees_value (fy x hx) c3, Term.times_value, Term.up_value]
    have positive : ∀ x ∈ Between (lo.map (Term.denote us)) (hi.map (Term.denote us)), 0 < d.denote (x :: us) := fun x hx => Term.evident_spec (g := .above) (fy x hx) c4
    have der : ∀ x ∈ Between (lo.map (Term.denote us)) (hi.map (Term.denote us)), HasDerivAt (fun x => r.denote (x :: us)) (r.diff.denote (x :: us)) x := fun x hx =>
      Term.diff_value us fun p hp => Term.evident_spec (fy x hx) (List.all_eq_true.1 c5 p hp)
    obtain ⟨la, -⟩ := sharpAt_value k fy o (F := r) (V := s) (zs := zs)
    obtain ⟨-, lb⟩ := sharpAt_value k fy o (F := r) (V := e) (zs := zs')
    have value : ∀ z, (ranged (some a) (some b) (.term q.up)).denote (z :: us) = (Ioo (a.denote us) (b.denote us)).indicator (fun _ => q.denote us) z := fun z => by
      rw [ranged_value, show (some a).map (Term.denote us) = some (a.denote us) from rfl, show (some b).map (Term.denote us) = some (b.denote us) from rfl, Range.between_some]
      exact congrArg (fun f => indicator _ f z) (funext fun z => Term.up_value q z us)
    refine ⟨?_, fun p hp z => ?_⟩
    · have all : (fun z => (([ranged (some a) (some b) (.term q.up)] : List Piece).map fun p => p.denote (z :: us)).sum) = (Ioo (a.denote us) (b.denote us)).indicator fun _ => q.denote us := funext fun z => by
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; exact value z
      rw [all]
      cases up with
      | true =>
        refine Pushes.level o hq weight positive (fun x hx => ?_) ?_ ?_
        · have := der x hx
          rwa [Term.agrees_value (fy x hx) c6] at this
        · rw [← Term.agrees_value k c7]; exact la hs'
        · rw [← Term.agrees_value k c8]; exact lb he
      | false =>
        have flip : (fun z => (Ioo (-b.denote us) (-a.denote us)).indicator (fun _ => q.denote us) (-z)) = (Ioo (a.denote us) (b.denote us)).indicator fun _ => q.denote us := funext fun z => by
          simp only [indicator_apply, mem_Ioo, neg_lt_neg_iff, and_comm]
        rw [← flip]
        refine Pushes.negated (φ := fun y => w.denote (y :: us)) (r := fun y => r.denote (y :: us)) (Pushes.level (r := fun y => -r.denote (y :: us)) (a := -b.denote us) (b := -a.denote us) o hq weight positive (fun x hx => ?_) ?_ ?_)
        · have := (der x hx).neg
          rw [Term.agrees_value (fy x hx) c6, show (bif false then d else d.negate) = d.negate from rfl, Term.negate_value, neg_neg] at this
          exact this
        · rw [← Term.agrees_value k c8]; exact (la hs').neg
        · rw [← Term.agrees_value k c7]; exact (lb he).neg
    · rw [List.mem_singleton.1 hp, value]
      exact indicator_nonneg (fun _ _ => hq) z
#qsym_check_axioms Turn.image_spec

/-! A leaf whose result takes the place of a draw. -/

/-- The first variable stands behind the next `n` ones. -/
def behind (n : ℕ) : ℕ → Term
  | 0 => .atom n
  | i + 1 => if i < n then .atom i else .atom (i + 1)

theorem behind_value {n : ℕ} (z : ℝ) (u : Fin n → ℝ) (cs : List ℝ) : ∀ i, (behind n i).denote (List.ofFn u ++ z :: cs) = atomAt (z :: (List.ofFn u ++ cs)) i
  | 0 => by show atomAt _ n = z; rw [atom_between, if_neg (lt_irrefl _), if_pos rfl]
  | i + 1 => by
    show Term.denote _ (if i < n then _ else _) = atomAt (List.ofFn u ++ cs) i
    split_ifs with h
    · show atomAt _ i = _; rw [atom_between, if_pos h]
    · show atomAt _ (i + 1) = _; rw [atom_between, if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel]

/-- The densities that have to be added up for a leaf with the result `r` and `n + 1` draws, before the draws other than `p` are integrated. -/
def turned (n p : ℕ) (T : Turn) (r : Term) (ws : List (ℕ × Piece)) : Option (List Piece) :=
  bif decide (p < n + 1) && T.signs.all (sloped n) then (T.image (factors (first p) ws) (r.put (first p)) [] none none).map (List.map (Piece.put (behind n))) else none

/-- Functions that are not negative, of which the sum can be integrated. -/
private theorem inner_sum {U : Type} [MeasureSpace U] : ∀ {qs : List (U → ℝ)}, (∀ q ∈ qs, Measurable q) → (∀ᵐ u, ∀ q ∈ qs, 0 ≤ q u) → Integrable (fun u => (qs.map fun q => q u).sum) →
    (∀ q ∈ qs, Integrable q) ∧ ∫ u, (qs.map fun q => q u).sum = (qs.map fun q => ∫ u, q u).sum
  | [], _, _, _ => ⟨fun _ h => absurd h List.not_mem_nil, by simp⟩
  | q :: qs, m, pos, i => by
    have rest : ∀ᵐ u, 0 ≤ (qs.map fun q => q u).sum := pos.mono fun u h => List.sum_nonneg fun x hx => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx; exact h p (List.mem_cons_of_mem _ hp)
    have here : Integrable q := i.mono' (m q (List.mem_cons_self ..)).aestronglyMeasurable (by
      filter_upwards [pos, rest] with u h k
      rw [Real.norm_of_nonneg (h q (List.mem_cons_self ..))]; exact le_add_of_nonneg_right k)
    have there : Integrable fun u => (qs.map fun q => q u).sum := (i.sub here).congr (.of_forall fun u => add_sub_cancel_left _ _)
    obtain ⟨j, v⟩ := inner_sum (fun p hp => m p (List.mem_cons_of_mem _ hp)) (pos.mono fun u h p hp => h p (List.mem_cons_of_mem _ hp)) there
    exact ⟨fun p hp => (List.mem_cons.1 hp).elim (fun e => e ▸ here) (j p), (integral_add here there).trans (congrArg (_ + ·) v)⟩

theorem turn_law {n p : ℕ} {T : Turn} {r : Term} {ws : List (ℕ × Piece)} {v : Label} {ps : List Piece} {cs : List ℝ} {f : Label → (ℕ → ℝ) → ℝ} (h : turned n p T r ws = some ps)
    (pos : ∀ vs, 0 ≤ weigh ws vs) (mass : Good (n + 1) ((⟨n + 1, ws, v, [r]⟩ : Leaf).value one) cs) (hf : Tame f) (good : Good (n + 1) ((⟨n + 1, ws, v, [r]⟩ : Leaf).value f) cs) :
    Integrable (fun z => (ps.map fun w => over n w.denote (z :: cs)).sum * single f v z) ∧
      over (n + 1) ((⟨n + 1, ws, v, [r]⟩ : Leaf).value f) cs = ∫ z, (ps.map fun w => over n w.denote (z :: cs)).sum * single f v z ∧
      ∀ᵐ z, ∀ w ∈ ps, Good n w.denote (z :: cs) := by
  unfold turned at h
  rw [Bool.cond_eq_ite] at h
  split_ifs at h with c
  obtain ⟨c1, c2⟩ := Bool.and_eq_true_iff.1 c
  obtain ⟨qs, hq, rfl⟩ := Option.map_eq_some_iff.1 h
  let P : Fin (n + 1) := ⟨p, of_decide_eq_true c1⟩
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) P
  let rest : (Fin n → ℝ) → List ℝ := fun u => List.ofFn u ++ cs
  let φ : ℝ × (Fin n → ℝ) → ℝ := fun q => (factors (first p) ws).denote (q.1 :: rest q.2)
  let R : ℝ × (Fin n → ℝ) → ℝ := fun q => (r.put (first p)).denote (q.1 :: rest q.2)
  let D : ℝ × (Fin n → ℝ) → ℝ := fun q => (qs.map fun w => w.denote (q.1 :: rest q.2)).sum
  have mp : MeasurePreserving e := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) P
  have atoms : ∀ i, Measurable fun q : ℝ × (Fin n → ℝ) => atomAt (q.1 :: rest q.2) i := fun i => by
    cases i with
    | zero => exact measurable_fst
    | succ i => exact (front_measurable n cs i).comp measurable_snd
  have env : ∀ (q : ℝ × (Fin n → ℝ)) (i : ℕ), (first p i).denote (q.1 :: rest q.2) = atomAt (List.ofFn (P.insertNth (α := fun _ => ℝ) q.1 q.2) ++ cs) i := fun q i => first_value P.2 q.1 q.2 cs i
  have weight : ∀ q, φ q = weigh ws (List.ofFn (P.insertNth (α := fun _ => ℝ) q.1 q.2) ++ cs) := fun q => factors_value (env q) ws
  have nonneg : ∀ q, 0 ≤ φ q := fun q => weight q ▸ pos _
  have split_ : ∀ {f : Label → (ℕ → ℝ) → ℝ}, (fun x : Fin (n + 1) → ℝ => (⟨n + 1, ws, v, [r]⟩ : Leaf).value f (List.ofFn x ++ cs)) = (fun q => φ q * single f v (R q)) ∘ e := fun {f} => by
    funext x
    have here : List.ofFn (P.insertNth (α := fun _ => ℝ) (e x).1 (e x).2) = List.ofFn x := congrArg List.ofFn (e.symm_apply_apply x)
    show weigh ws _ * f v (numbers [r] _) = φ (e x) * f v (numbers [.atom 0] [R (e x)])
    rw [weight, here]
    refine congrArg (weigh ws _ * f v ·) (funext fun i => ?_)
    cases i with
    | zero =>
      show r.denote _ = (r.put (first p)).denote _
      rw [Term.put_value (env (e x)) r, here]
    | succ i => rfl
  have product : ∀ {f : Label → (ℕ → ℝ) → ℝ}, Good (n + 1) ((⟨n + 1, ws, v, [r]⟩ : Leaf).value f) cs → Integrable (fun q => φ q * single f v (R q)) (volume.prod volume) := fun {f} i => by
    unfold Good at i
    rw [split_] at i; exact (mp.integrable_comp_emb e.measurableEmbedding).1 i
  have laws : ∀ᵐ u : Fin n → ℝ, Pushes (fun y => φ (y, u)) (fun y => R (y, u)) univ (fun z => D (z, u)) ∧ ∀ w ∈ qs, ∀ z, 0 ≤ w.denote (z :: rest u) := by
    have signs : ∀ᵐ u : Fin n → ℝ, ∀ a ∈ {a | a ∈ T.signs}, a.denote (List.ofFn u ++ cs) ≠ 0 :=
      (ae_ball_iff (List.finite_toSet T.signs).countable).2 fun a ha => sloped_spec cs (List.all_eq_true.1 c2 a ha)
    filter_upwards [signs] with u hu
    have := T.image_spec (us := rest u) (fun y => nonneg (y, u)) hq (fun _ h => absurd h List.not_mem_nil) hu
    rwa [show Between ((none : Option Term).map (Term.denote (rest u))) ((none : Option Term).map (Term.denote (rest u))) = univ from Range.between_none] at this
  have mD : Measurable D := by
    have : ∀ qs : List Piece, Measurable fun q : ℝ × (Fin n → ℝ) => (qs.map fun w => w.denote (q.1 :: rest q.2)).sum := fun qs => by
      induction qs with
      | nil => exact measurable_const
      | cons w qs ih => exact (piece_measurable (ρ := fun q : ℝ × (Fin n → ℝ) => q.1 :: rest q.2) atoms w).add ih
    exact this qs
  have mt : ∀ {f : Label → (ℕ → ℝ) → ℝ}, Tame f → Measurable (single f v) := fun {f} hf => (hf.measurable v).comp (measurable_pi_lambda _ fun i => by
    cases i with
    | zero => exact measurable_id
    | succ i => exact measurable_const)
  have image : ∀ {f : Label → (ℕ → ℝ) → ℝ}, Tame f → Good (n + 1) ((⟨n + 1, ws, v, [r]⟩ : Leaf).value f) cs → Integrable (fun q : ℝ × (Fin n → ℝ) => D q * single f v q.1) (volume.prod volume) ∧ ∫ q : ℝ × (Fin n → ℝ), D q * single f v q.1 ∂(volume.prod volume) = _ :=
    fun hf g => pushed mD nonneg (laws.mono fun _ h => h.1) (mt hf) (product g)
  -- The parts of the density are integrated one by one.
  have dens : Integrable D (volume.prod volume) := (image mild_one.tame mass).1.congr (.of_forall fun q => mul_one _)
  have inner : ∀ᵐ z, ((qs.map (Piece.put (behind n))).map fun w => over n w.denote (z :: cs)).sum = ∫ u, D (z, u) ∧ ∀ w ∈ qs.map (Piece.put (behind n)), Good n w.denote (z :: cs) := by
    filter_upwards [dens.prod_right_ae] with z hz
    obtain ⟨g, this⟩ := (inner_sum (qs := qs.map fun w u => w.denote (z :: rest u)) (fun q hq => by
      obtain ⟨w, _, rfl⟩ := List.mem_map.1 hq
      exact (piece_measurable (ρ := fun q : ℝ × (Fin n → ℝ) => q.1 :: rest q.2) atoms w).comp (measurable_const.prodMk measurable_id)) (laws.mono fun u h q hq => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hq
      exact h.2 w hw z) (hz.congr (.of_forall fun u => by simp only [D, List.map_map]; rfl)))
    refine ⟨?_, fun w' hw' => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hw'
      exact (g _ (List.mem_map_of_mem (f := fun w u => w.denote (z :: rest u)) hw)).congr (.of_forall fun u => (Piece.put_value (behind_value z u cs) w).symm)⟩
    simp only [List.map_map] at this
    refine Eq.trans ?_ (this.symm.trans (integral_congr_ae (.of_forall fun u => rfl)))
    rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left fun w _ => integral_congr_ae (.of_forall fun u => ?_))
    exact Piece.put_value (behind_value z u cs) w
  obtain ⟨i, value⟩ := image hf good
  have swap : (fun z => ∫ u, D (z, u) * single f v z) =ᵐ[volume] fun z => ((qs.map (Piece.put (behind n))).map fun w => over n w.denote (z :: cs)).sum * single f v z := by
    filter_upwards [inner] with z hz
    rw [hz.1]; exact integral_mul_const _ _
  refine ⟨i.integral_prod_left.congr swap, ?_, inner.mono fun _ h => h.2⟩
  unfold over
  rw [split_]
  exact ((mp.integral_comp' (f := e) fun q => φ q * single f v (R q)).trans value.symm).trans ((integral_prod _ i).trans (integral_congr_ae swap))
#qsym_check_axioms turn_law

end QSym.Distribution.Cells
