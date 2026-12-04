import QSym.DistributionBounds
import QSym.DistributionGaussianSymbolic

/-! A guard of a weight that fails towards one end of the line unless a
condition that does not mention the axis holds.

A guard is evaluated from the left. The simplifier writes the domain of a
weight as the negations of the bounds in front of the term that may be
missing, or the domain of that term: `r+1<x ∨ (1<x ∨ 0≤p)`. Where those
negations are bounds on one side they all fail far enough towards the other
end, and there the guard is its last condition. So the guard holds at every
point exactly where that condition does, and the observation is the
observation of the weight without the guard, under the guard of that
condition, after the terms of the bounds. Nothing is asked of the weight under
the guard: it need not be the mask of those bounds.

A lower bound or an upper one, `x<a ∨ (b<x ∨ d)`, fail together between their
terms. Where no point is between them one of the two holds at every point, and
the guard holds whatever its last condition is: the observation is under the
guard of that order, or of the condition. -/

noncomputable section
namespace QSym.Distribution.StepSource
open MeasureTheory Set Filter

/-- Bounds of the axis on one side, one or another, and at last a condition
`d` that does not mention the axis: `t₁ < x ∨ (t₂ ≤ x ∨ d)`, with the terms
of the bounds in their order. -/
inductive Recedes (lower : Bool) (d : Option Bool) :
    (ℝ → Option Bool) → List (Option ℝ) → Prop
  | last (strict : Bool) (t : Option ℝ) :
      Recedes lower d (fun x => Value.or (axisBound lower strict t x) d) [t]
  | cons (strict : Bool) (t : Option ℝ) {G : ℝ → Option Bool} {ts : List (Option ℝ)}
      (h : Recedes lower d G ts) :
      Recedes lower d (fun x => Value.or (axisBound lower strict t x) (G x)) (t :: ts)

/-- The end of the line towards which lower bounds, or upper ones, fail. -/
def recedingEnd (lower : Bool) : Filter ℝ := if lower then atBot else atTop

instance (lower : Bool) : (recedingEnd lower).NeBot := by
  cases lower
  · exact (inferInstance : (atTop : Filter ℝ).NeBot)
  · exact (inferInstance : (atBot : Filter ℝ).NeBot)

private theorem axisBound_fails (lower strict : Bool) (a : ℝ) :
    ∀ᶠ x in recedingEnd lower, axisBound lower strict (some a) x = some false := by
  cases lower
  · refine (eventually_gt_atTop a).mono fun x hx => ?_
    cases strict <;> simp [axisBound, compare, Value.lt, Value.le, not_lt.2 hx.le, not_le.2 hx]
  · refine (eventually_lt_atBot a).mono fun x hx => ?_
    cases strict <;> simp [axisBound, compare, Value.lt, Value.le, not_lt.2 hx.le, not_le.2 hx]

private theorem axisBound_none (lower strict : Bool) (x : ℝ) :
    axisBound lower strict none x = none := by
  cases lower <;> cases strict <;> rfl

private theorem axisBound_some (lower strict : Bool) (a x : ℝ) :
    ∃ b, axisBound lower strict (some a) x = some b := by
  cases lower <;> cases strict <;> simp [axisBound, compare, Value.lt, Value.le]

/-- The guard towards that end: its last condition where every term exists,
and missing where one does not. -/
def recedingValue (d : Option Bool) : List (Option ℝ) → Option Bool
  | [] => d
  | t :: ts => t.bind fun _ => recedingValue d ts

private theorem recedingValue_none (d : Option Bool) {ts : List (Option ℝ)} (h : none ∈ ts) :
    recedingValue d ts = none := by
  induction ts with
  | nil => simp at h
  | cons t ts ih =>
    rcases t with _ | a
    · rfl
    · exact ih (by simpa using h)

private theorem recedingValue_defined (d : Option Bool) {ts : List (Option ℝ)} (h : none ∉ ts) :
    recedingValue d ts = d := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rcases t with _ | a
    · exact absurd (by simp) h
    · exact ih (fun hm => h (by simp [hm]))

/-- Towards its end such a guard is that value, and where the condition
holds and every term exists it holds at every point. -/
theorem Recedes.spec {lower : Bool} {d : Option Bool} {G : ℝ → Option Bool}
    {ts : List (Option ℝ)} (h : Recedes lower d G ts) :
    (∀ᶠ x in recedingEnd lower, G x = recedingValue d ts) ∧
      (none ∉ ts → d = some true → ∀ x, G x = some true) := by
  induction h with
  | last strict t =>
    rcases t with _ | a
    · refine ⟨Filter.Eventually.of_forall fun x => ?_, fun hn => absurd (by simp) hn⟩
      beta_reduce
      rw [axisBound_none]
      rfl
    · refine ⟨(axisBound_fails lower strict a).mono fun x hx => ?_, fun _ hd x => ?_⟩
      · beta_reduce
        rw [hx]
        cases d <;> rfl
      · obtain ⟨b, hb⟩ := axisBound_some lower strict a x
        beta_reduce
        rw [hb, hd]
        cases b <;> rfl
  | @cons strict t G ts _ ih =>
    obtain ⟨hev, htot⟩ := ih
    rcases t with _ | a
    · refine ⟨Filter.Eventually.of_forall fun x => ?_, fun hn => absurd (by simp) hn⟩
      beta_reduce
      rw [axisBound_none]
      rfl
    · refine ⟨((axisBound_fails lower strict a).and hev).mono fun x hx => ?_, fun hn hd x => ?_⟩
      · beta_reduce
        rw [hx.1, hx.2]
        rfl
      · obtain ⟨b, hb⟩ := axisBound_some lower strict a x
        beta_reduce
        rw [hb, htot (fun hm => hn (by simp [hm])) hd x]
        cases b <;> rfl

/-- A bound of the axis at real numbers. -/
def rayHolds (lower s : Bool) (a x : ℝ) : Prop :=
  if lower then (if s then a < x else a ≤ x) else (if s then x < a else x ≤ a)

instance (lower s : Bool) (a x : ℝ) : Decidable (rayHolds lower s a x) := by
  unfold rayHolds
  infer_instance

/-- A lower and an upper bound leave no point between them. -/
def coverHolds (lower s₁ s₂ : Bool) (a b : ℝ) : Prop :=
  if lower then (if s₁ && s₂ then a < b else a ≤ b) else (if s₁ && s₂ then b < a else b ≤ a)

instance (lower s₁ s₂ : Bool) (a b : ℝ) : Decidable (coverHolds lower s₁ s₂ a b) := by
  unfold coverHolds
  infer_instance

/-- The test that a bound and one on the other side hold between them at
every point: the order of their terms, strict where both bounds are. -/
def raysCover (lower s₁ s₂ : Bool) (t₁ t₂ : Option ℝ) : Option Bool :=
  match lower with
  | true => compare (s₁ && s₂) t₁ t₂
  | false => compare (s₁ && s₂) t₂ t₁

private theorem axisBound_value (lower s : Bool) (a x : ℝ) :
    axisBound lower s (some a) x = some (decide (rayHolds lower s a x)) := by
  cases lower <;> cases s <;> simp [axisBound, compare, Value.lt, Value.le, rayHolds]

private theorem raysCover_value (lower s₁ s₂ : Bool) (a b : ℝ) :
    raysCover lower s₁ s₂ (some a) (some b) = some (decide (coverHolds lower s₁ s₂ a b)) := by
  cases lower <;> cases s₁ <;> cases s₂ <;>
    simp [raysCover, compare, Value.lt, Value.le, coverHolds]

private theorem cover_all (lower s₁ s₂ : Bool) (a b : ℝ) (hc : coverHolds lower s₁ s₂ a b)
    (x : ℝ) : rayHolds lower s₁ a x ∨ rayHolds (!lower) s₂ b x := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  cases lower <;> cases s₁ <;> cases s₂ <;> simp [rayHolds, coverHolds] at hc h1 h2 <;> linarith

private theorem cover_gap (lower s₁ s₂ : Bool) (a b : ℝ) (hc : ¬ coverHolds lower s₁ s₂ a b) :
    ¬ rayHolds lower s₁ a ((a + b) / 2) ∧ ¬ rayHolds (!lower) s₂ b ((a + b) / 2) := by
  cases lower <;> cases s₁ <;> cases s₂ <;> simp [rayHolds, coverHolds] at hc ⊢ <;>
    constructor <;> linarith

/-- Two conditions that hold together at every point, or fail together at
one, in front of a last one. -/
private theorem covers_integral {w m : ℝ → Option ℝ} {d : Option Bool} (R₁ R₂ : ℝ → Prop)
    [DecidablePred R₁] [DecidablePred R₂] (C : Prop) [Decidable C] (x₀ : ℝ)
    (h : ∀ x, w x = Binding.guardValue
      (Value.or (some (decide (R₁ x))) (Value.or (some (decide (R₂ x))) d)) (m x))
    (hcov : C → ∀ x, R₁ x ∨ R₂ x) (hgap : ¬ C → ¬ R₁ x₀ ∧ ¬ R₂ x₀) :
    partialIntegral volume w =
      Binding.guardValue (Value.or (some (decide C)) d) (partialIntegral volume m) := by
  have hg : d ≠ some true → ∀ y : Option ℝ, Binding.guardValue d y = none := fun hd y => by
    rcases d with _ | _ | _
    · rfl
    · rfl
    · exact absurd rfl hd
  by_cases hC : C
  · have hw : w = m := funext fun x => by
      rw [h x]
      rcases hcov hC x with h1 | h2
      · simp [h1, Value.or, Binding.guardValue]
      · by_cases h1 : R₁ x <;> simp [h1, h2, Value.or, Binding.guardValue]
    rw [hw]
    simp [hC, Value.or, Binding.guardValue]
  · obtain ⟨g1, g2⟩ := hgap hC
    by_cases hd : d = some true
    · subst hd
      have hw : w = m := funext fun x => by
        rw [h x]
        by_cases h1 : R₁ x <;> by_cases h2 : R₂ x <;> simp [h1, h2, Value.or, Binding.guardValue]
      rw [hw]
      simp [hC, Value.or, Binding.guardValue]
    · have hw : w x₀ = none := by
        rw [h x₀]
        simp only [g1, g2, decide_false, Value.or]
        exact hg hd _
      rw [partialIntegral_missing hw]
      simp only [hC, decide_false, Value.or]
      exact (hg hd _).symm

end QSym.Distribution.StepSource

namespace QSym.Distribution.DensityProgram
open MeasureTheory Set Filter

/-- A guard of a weight that fails towards one end of the line unless its
last condition holds: the observation is that of the weight without the
guard, under the guard of that condition, after the terms of the bounds. -/
theorem mass_guard_recedes {lower : Bool} {d : Option Bool} {G : ℝ → Option Bool}
    {ts : List (Option ℝ)} (hG : StepSource.Recedes lower d G ts) {w m : ℝ → Option ℝ}
    (h : ∀ x, w x = Binding.guardValue (G x) (m x)) :
    massValue (DensityProgram.weight w .lebesgue).presentation =
      StepSource.after ts (Binding.guardValue d
        (massValue (DensityProgram.weight m .lebesgue).presentation)) := by
  rw [mass_weight, mass_weight]
  obtain ⟨hev, htot⟩ := hG.spec
  obtain ⟨x, hx⟩ := hev.exists
  by_cases hts : none ∈ ts
  · rw [StepSource.after_none hts]
    refine StepSource.partialIntegral_missing (x := x) ?_
    rw [h x, hx, StepSource.recedingValue_none d hts]
    rfl
  · rw [StepSource.after_defined hts]
    rw [StepSource.recedingValue_defined d hts] at hx
    by_cases hd : d = some true
    · have hw : w = m := funext fun y => by
        rw [h y, htot hts hd y]
        rfl
      rw [hw, hd]
      rfl
    · have hg : ∀ y : Option ℝ, Binding.guardValue d y = none := fun y => by
        rcases d with _ | _ | _
        · rfl
        · rfl
        · exact absurd rfl hd
      rw [hg, StepSource.partialIntegral_missing (x := x) (by rw [h x, hx, hg])]

/-- A guard of a weight by a bound of the axis, one on the other side, or at
last a condition: it holds at every point where no point is between the two
bounds, or where the condition holds. The observation is that of the weight
without the guard, under the guard of that order or of the condition, after
the terms of the bounds. -/
theorem mass_guard_covers (lower s₁ s₂ : Bool) (t₁ t₂ : Option ℝ) (d : Option Bool)
    {w m : ℝ → Option ℝ}
    (h : ∀ x, w x = Binding.guardValue (Value.or (StepSource.axisBound lower s₁ t₁ x)
      (Value.or (StepSource.axisBound (!lower) s₂ t₂ x) d)) (m x)) :
    massValue (DensityProgram.weight w .lebesgue).presentation =
      StepSource.after [t₁, t₂]
        (Binding.guardValue (Value.or (StepSource.raysCover lower s₁ s₂ t₁ t₂) d)
          (massValue (DensityProgram.weight m .lebesgue).presentation)) := by
  rw [mass_weight, mass_weight]
  rcases t₁ with _ | a
  · exact StepSource.partialIntegral_missing (x := 0) (by
      rw [h 0, StepSource.axisBound_none]
      rfl)
  rcases t₂ with _ | b
  · obtain ⟨x, hx⟩ := (StepSource.axisBound_fails lower s₁ a).exists
    exact StepSource.partialIntegral_missing (x := x) (by
      rw [h x, hx, StepSource.axisBound_none]
      rfl)
  · show partialIntegral volume w = Binding.guardValue
      (Value.or (StepSource.raysCover lower s₁ s₂ (some a) (some b)) d) (partialIntegral volume m)
    rw [StepSource.raysCover_value]
    exact StepSource.covers_integral (StepSource.rayHolds lower s₁ a)
      (StepSource.rayHolds (!lower) s₂ b) (StepSource.coverHolds lower s₁ s₂ a b) ((a + b) / 2)
      (fun x => by rw [h x, StepSource.axisBound_value, StepSource.axisBound_value])
      (fun hc x => StepSource.cover_all lower s₁ s₂ a b hc x)
      (fun hc => StepSource.cover_gap lower s₁ s₂ a b hc)

end QSym.Distribution.DensityProgram
