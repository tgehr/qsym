import QSym.DistributionBounds

/-! The domain of a weight, where it holds at a point as soon as it holds at
every other point.

A guard is evaluated from the left. The simplifier writes the domain of a
weight as the negations of what stands in front of the term that may be
missing, or the domain of that term: `1<x ∨ (x=c ∨ (x≤0 ∨ 0≤p))` around
`[x≤1∧(x≠c∧(0<x∧x≤sqrt(p)))]`. The negation of a bound is a comparison of
two terms of degree one in the axis with different slopes, and that of an
excluded point is a term of degree one being zero. Call such a guard a front.

Where a front fails at a point, each comparison in it fails there, and so it
does a little to one side: a comparison that fails further on in that
direction, `1<x` to the left, or one that fails on an open set, `x≤0`. The
last condition does not mention the axis. So the front fails at other points
too, which is to say that it holds at a point where it holds at every other
point. That needs one direction for all comparisons: to the left the bounds
of the weight from below are strict, or to the right those from above.

So an excluded point leaves a weight whose domain is a front: the weight and
the weight with the exclusion taken to hold differ at one point, and they
exist at every point together. Without a front they need not:
`[c≤x∧(x≤c∧(x≠c∧x≤sqrt(p)))]` is zero at every point whatever `p` is, and
without the exclusion it asks for `sqrt(p)` at `c`. -/

noncomputable section
namespace QSym.Distribution.StepSource
open MeasureTheory Set Filter Topology

/-- What does not mention the axis is of degree one in it, with no slope. -/
theorem Linear.const (t : Option ℝ) : Linear (fun _ => t) 0 t :=
  ⟨fun x => by rcases t with _ | c <;> simp [Value.add]⟩

/-- A comparison of two terms of degree one in the axis that keeps failing a
little to one side of a point where it fails. To the left: the slope is
larger on the right, so it fails at every point further left; or the slope is
larger on the left and it is not strict, so it fails on an open set. -/
def staysFailing (left strict : Bool) (p q : ℚ) : Bool :=
  if left then decide (p < q) || (!strict && decide (q < p))
  else decide (q < p) || (!strict && decide (p < q))

/-- A little to one side of a point. -/
def besides (left : Bool) (a : ℝ) : Filter ℝ := if left then 𝓝[<] a else 𝓝[>] a

instance (left : Bool) (a : ℝ) : (besides left a).NeBot := by
  cases left
  · exact (inferInstance : (𝓝[>] a).NeBot)
  · exact (inferInstance : (𝓝[<] a).NeBot)

private theorem besides_ne (left : Bool) (a : ℝ) : ∀ᶠ x in besides left a, x ≠ a := by
  cases left
  · exact eventually_mem_nhdsWithin.mono fun x (hx : a < x) => hx.ne'
  · exact eventually_mem_nhdsWithin.mono fun x (hx : x < a) => hx.ne

private theorem besides_le (left : Bool) (a : ℝ) : besides left a ≤ 𝓝 a := by
  cases left <;> exact nhdsWithin_le_nhds

/-- A front: comparisons of terms of degree one in the axis that keep failing
to one side, and points, in front of a condition `d` that does not mention
the axis. -/
inductive Front (left : Bool) (d : Option Bool) : (ℝ → Option Bool) → Prop
  | nil : Front left d (fun _ => d)
  | ray (strict : Bool) {a b : ℝ → Option ℝ} {p q : ℚ} {s t : Option ℝ} (ha : Linear a p s)
      (hb : Linear b q t) (hpq : staysFailing left strict p q = true) {G : ℝ → Option Bool}
      (h : Front left d G) :
      Front left d (fun x => Value.or (compare strict (a x) (b x)) (G x))
  | point {f : ℝ → Option ℝ} {p : ℚ} {s : Option ℝ} (hf : Linear f p s)
      (hp : decide (p ≠ 0) = true) {G : ℝ → Option Bool} (h : Front left d G) :
      Front left d (fun x => Value.or (Value.not (Value.nonzero (f x))) (G x))

private theorem compare_none_left (σ : Bool) (b : Option ℝ) : compare σ none b = none := by
  cases σ <;> rfl

private theorem compare_none_right (σ : Bool) (a : Option ℝ) : compare σ a none = none := by
  cases σ <;> cases a <;> rfl

/-- A comparison of real numbers fails where the right side is below the
left one, or not above it where the comparison is strict. -/
private theorem compare_false (σ : Bool) (u v : ℝ) :
    compare σ (some u) (some v) = some false ↔ if σ then v ≤ u else v < u := by
  cases σ <;> simp [compare, Value.lt, Value.le]

private theorem compare_value (σ : Bool) (u v : ℝ) :
    compare σ (some u) (some v) = some true ∨ compare σ (some u) (some v) = some false := by
  cases σ
  · by_cases h : u ≤ v <;> simp [compare, Value.le, h]
  · by_cases h : u < v <;> simp [compare, Value.lt, h]

/-- Such a comparison keeps failing a little to that side. -/
private theorem ray_stays (left σ : Bool) {p q : ℚ} (hpq : staysFailing left σ p q = true)
    (c e a : ℝ)
    (h : compare σ (some ((p : ℝ) * a + c)) (some ((q : ℝ) * a + e)) = some false) :
    ∀ᶠ x in besides left a,
      compare σ (some ((p : ℝ) * x + c)) (some ((q : ℝ) * x + e)) = some false := by
  rw [compare_false] at h
  have open_side : (q : ℝ) * a + e < (p : ℝ) * a + c →
      ∀ᶠ x in besides left a, (q : ℝ) * x + e < (p : ℝ) * x + c := fun hlt =>
    (besides_le left a) (((continuous_const.mul continuous_id).add continuous_const).continuousAt.eventually_lt
      ((continuous_const.mul continuous_id).add continuous_const).continuousAt hlt)
  cases left
  · -- to the right
    have hside : ∀ᶠ x in besides false a, a < x := eventually_mem_nhdsWithin
    by_cases hqp : q < p
    · have hqp' : (q : ℝ) < p := by exact_mod_cast hqp
      refine hside.mono fun x hx => (compare_false σ _ _).2 ?_
      have hstep : (q : ℝ) * x + e - ((p : ℝ) * x + c) <
          (q : ℝ) * a + e - ((p : ℝ) * a + c) := by nlinarith
      cases σ
      · simp only [Bool.false_eq_true, if_false] at h ⊢
        linarith
      · simp only [if_true] at h ⊢
        linarith
    · have hσ : σ = false := by
        cases σ
        · rfl
        · simp [staysFailing, hqp] at hpq
      subst hσ
      simp only [Bool.false_eq_true, if_false] at h
      refine (open_side h).mono fun x hx => (compare_false false _ _).2 ?_
      simpa using hx
  · -- to the left
    have hside : ∀ᶠ x in besides true a, x < a := eventually_mem_nhdsWithin
    by_cases hpq' : p < q
    · have hpq'' : (p : ℝ) < q := by exact_mod_cast hpq'
      refine hside.mono fun x hx => (compare_false σ _ _).2 ?_
      have hstep : (q : ℝ) * x + e - ((p : ℝ) * x + c) <
          (q : ℝ) * a + e - ((p : ℝ) * a + c) := by nlinarith
      cases σ
      · simp only [Bool.false_eq_true, if_false] at h ⊢
        linarith
      · simp only [if_true] at h ⊢
        linarith
    · have hσ : σ = false := by
        cases σ
        · rfl
        · simp [staysFailing, hpq'] at hpq
      subst hσ
      simp only [Bool.false_eq_true, if_false] at h
      refine (open_side h).mono fun x hx => (compare_false false _ _).2 ?_
      simpa using hx

/-- Where a front fails at a point it fails a little to its side. -/
theorem Front.fails {left : Bool} {d : Option Bool} {G : ℝ → Option Bool} (h : Front left d G)
    (a : ℝ) (ha : G a ≠ some true) : ∀ᶠ x in besides left a, G x ≠ some true := by
  induction h with
  | nil => exact Filter.Eventually.of_forall fun _ => ha
  | @ray σ f g p q s t hf hg hpq G _ ih =>
    rcases s with _ | c
    · refine Filter.Eventually.of_forall fun x => ?_
      beta_reduce
      rw [hf.equation]
      show Value.or (compare σ none (g x)) (G x) ≠ some true
      rw [compare_none_left]
      exact fun hx => by cases hx
    rcases t with _ | e
    · refine Filter.Eventually.of_forall fun x => ?_
      beta_reduce
      rw [hg.equation]
      show Value.or (compare σ (f x) none) (G x) ≠ some true
      rw [compare_none_right]
      exact fun hx => by cases hx
    · have hfa : ∀ x, f x = some ((p : ℝ) * x + c) := fun x => by rw [hf.equation]; rfl
      have hga : ∀ x, g x = some ((q : ℝ) * x + e) := fun x => by rw [hg.equation]; rfl
      beta_reduce at ha
      rw [hfa, hga] at ha
      rcases compare_value σ ((p : ℝ) * a + c) ((q : ℝ) * a + e) with hc | hc
      · rw [hc] at ha
        exact absurd rfl ha
      · rw [hc] at ha
        refine ((ray_stays left σ hpq c e a hc).and (ih ha)).mono fun x hx => ?_
        beta_reduce
        rw [hfa, hga, hx.1]
        exact hx.2
  | @point f p s hf hp G _ ih =>
    rcases s with _ | c
    · refine Filter.Eventually.of_forall fun x => ?_
      beta_reduce
      rw [hf.missing x]
      exact fun hx => by cases hx
    · have hp' := of_decide_eq_true hp
      beta_reduce at ha
      by_cases hat : a = -c / p
      · rw [hat, hf.zero_at hp' rfl] at ha
        exact absurd rfl ha
      · rw [hf.nonzero_away hp' rfl hat] at ha
        have haway : ∀ᶠ x in besides left a, x ≠ -c / p :=
          (besides_le left a) (isOpen_ne.eventually_mem hat)
        refine (haway.and (ih ha)).mono fun x hx => ?_
        beta_reduce
        rw [hf.nonzero_away hp' rfl hx.1]
        exact hx.2

/-- So a front holds at a point where it holds at every other point. -/
theorem Front.closes {left : Bool} {d : Option Bool} {G : ℝ → Option Bool} (h : Front left d G)
    (a : ℝ) (ha : ∀ x, x ≠ a → G x = some true) : G a = some true := by
  by_contra hne
  obtain ⟨x, hx, hxa⟩ := ((h.fails a hne).and (besides_ne left a)).exists
  exact hx (ha x hxa)

end QSym.Distribution.StepSource

namespace QSym.Distribution.DensityProgram
open MeasureTheory Set

/-- An excluded point leaves a weight under the guard of its domain. Where a
term of degree one in the axis is not zero, the weight `m` is the weight `v`,
which has that taken to hold: at every point but one. The domains of the two
hold at that point where they hold at every other, so the two weights exist
at every point together, and there they have the same observation. Each is
under the guard of its domain, which says nothing. The point exists: what the
term has beside the axis does. -/
theorem mass_guarded_point {G G' : ℝ → Option Bool}
    (hG : ∀ a, (∀ x, x ≠ a → G x = some true) → G a = some true)
    (hG' : ∀ a, (∀ x, x ≠ a → G' x = some true) → G' a = some true)
    {f : ℝ → Option ℝ} {p : ℚ} {s : Option ℝ} (hf : StepSource.Linear f p s)
    (hp : decide (p ≠ 0) = true) (hs : Value.Defined s) {w m u v : ℝ → Option ℝ}
    (hw : ∀ x, w x = Binding.guardValue (G x) (m x))
    (hu : ∀ x, u x = Binding.guardValue (G' x) (v x))
    (hm : ∀ x, Domain.Correct (m x) (G x)) (hv : ∀ x, Domain.Correct (v x) (G' x))
    (h : ∀ x, Value.nonzero (f x) = some true → m x = v x) :
    massValue (DensityProgram.weight w .lebesgue).presentation =
      massValue (DensityProgram.weight u .lebesgue).presentation := by
  rw [mass_weight, mass_weight]
  have hwm : w = m := funext fun x => by
    have hg : G x = some (m x).isSome := hm x
    rw [hw x, hg]
    cases m x <;> rfl
  have huv : u = v := funext fun x => by
    have hg : G' x = some (v x).isSome := hv x
    rw [hu x, hg]
    cases v x <;> rfl
  rw [hwm, huv]
  obtain ⟨c, hc⟩ := hs
  have hp' := of_decide_eq_true hp
  have away : ∀ x, x ≠ -c / p → m x = v x := fun x hx => h x (hf.nonzero_away hp' hc hx)
  have total : ∀ {k : ℝ → Option ℝ} {H : ℝ → Option Bool},
      (∀ a, (∀ x, x ≠ a → H x = some true) → H a = some true) →
      (∀ x, Domain.Correct (k x) (H x)) → (∀ x, x ≠ -c / p → Value.Defined (k x)) →
      ∀ x, Value.Defined (k x) := fun {k H} hH hk hd x => by
    have hH' : ∀ y, H y = some true := fun y => by
      by_cases hy : y = -c / p
      · rw [hy]
        exact hH _ fun z hz => (hk z).iff.1 (hd z hz)
      · exact (hk y).iff.1 (hd y hy)
    exact (hk x).iff.2 (hH' x)
  have missing : ∀ {k : ℝ → Option ℝ} {x : ℝ}, ¬ Value.Defined (k x) → k x = none := by
    intro k x hx
    cases hk : k x with
    | none => rfl
    | some y => exact absurd ⟨y, hk⟩ hx
  by_cases hd : ∀ x, Value.Defined (m x)
  · have hd' : ∀ x, Value.Defined (v x) :=
      total hG' hv fun x hx => by
        rw [← away x hx]
        exact hd x
    exact partialIntegral_congr_away m v [-c / p] hd hd' fun x hx => away x (hx _ (by simp))
  · have hd' : ¬ ∀ x, Value.Defined (v x) := fun hv' =>
      hd (total hG hm fun x hx => by
        rw [away x hx]
        exact hv' x)
    obtain ⟨x, hx⟩ := not_forall.mp hd
    obtain ⟨y, hy⟩ := not_forall.mp hd'
    rw [StepSource.partialIntegral_missing (missing hx),
      StepSource.partialIntegral_missing (missing hy)]

end QSym.Distribution.DensityProgram
