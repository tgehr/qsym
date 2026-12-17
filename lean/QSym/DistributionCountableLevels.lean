import QSym.DistributionBounds

/-! A value on the axis that is zero on a countable set of points at most.

The sine of a term of degree one in the axis takes each number on a countable
set of points, and so do its cosine and its exponential: `sin(x)=0` holds at
the multiples of `π`. Where such a value is not zero a weight is the weight
with that taken to hold, whatever the condition is part of: the mask
`sin(x)≠0`, its negation `sin(x)=0`, a summand. That is at every point but
countably many, so the two weights have the same observation where both exist
at every point and so does the value. Without that a missing value could be
asked for at those points only. -/

noncomputable section
namespace QSym.Distribution.StepSource
open MeasureTheory Set

/-- The points where a term of degree one in the axis has its value in a
countable set. -/
private theorem level_countable {f : ℝ → Option ℝ} {p : ℚ} {s : Option ℝ} (hf : Linear f p s)
    (hp : decide (p ≠ 0) = true) {Z : Set ℝ} (hZ : Z.Countable) :
    {x | ∃ y, f x = some y ∧ y ∈ Z}.Countable := by
  rcases s with _ | c
  · have hempty : {x | ∃ y, f x = some y ∧ y ∈ Z} = ∅ := by
      ext x
      simp [hf.equation, Value.add]
    rw [hempty]
    exact countable_empty
  · have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast of_decide_eq_true hp
    have hinj : Function.Injective fun x : ℝ => (p : ℝ) * x + c := fun a b h => by
      have h0 : (p : ℝ) * a + c = p * b + c := h
      have h' : (p : ℝ) * a = p * b := by linarith
      exact mul_left_cancel₀ hp' h'
    refine (hZ.preimage_of_injOn (f := fun x : ℝ => (p : ℝ) * x + c) hinj.injOn).mono ?_
    rintro x ⟨y, hy, hyZ⟩
    rw [hf.equation] at hy
    simp only [Value.add, Option.some.injEq] at hy
    show (p : ℝ) * x + c ∈ Z
    rw [hy]
    exact hyZ

/-- A value on the axis that takes each number on a countable set of points
at most. -/
def CountableLevels (g : ℝ → Option ℝ) : Prop := ∀ c : ℝ, {x | g x = some c}.Countable

/-- Every real level of an affine function of nonzero slope has at most one point. -/
theorem CountableLevels.affine {f : ℝ → Option ℝ} {p : ℚ} {s : Option ℝ} (hf : Linear f p s)
    (hp : decide (p ≠ 0) = true) : CountableLevels f := fun c => by
  refine (level_countable hf hp (countable_singleton c)).mono ?_
  exact fun _ hx => ⟨c, hx, rfl⟩

/-- A total function with countable levels, of a term of degree one in the
axis. -/
private theorem CountableLevels.of_levels {F : Function1 ℝ ℝ} (hF : ∀ y, F.domain y)
    (hZ : ∀ c : ℝ, {y : ℝ | F.value y = c}.Countable) {f : ℝ → Option ℝ} {p : ℚ} {s : Option ℝ}
    (hf : Linear f p s) (hp : decide (p ≠ 0) = true) :
    CountableLevels (fun x => F.apply (f x)) := fun c => by
  refine (level_countable hf hp (hZ c)).mono fun x hx => ?_
  have hx' : F.apply (f x) = some c := hx
  rcases hfx : f x with _ | y
  · rw [hfx] at hx'
    simp [Function1.apply] at hx'
  · rw [hfx] at hx'
    refine ⟨y, hfx, ?_⟩
    simpa [Function1.apply, hF y] using hx'

private theorem sin_level (c : ℝ) : {y : ℝ | Real.sin y = c}.Countable := by
  by_cases h : ∃ y₀, Real.sin y₀ = c
  · obtain ⟨y₀, rfl⟩ := h
    refine ((Set.countable_range fun k : ℤ => 2 * (k : ℝ) * Real.pi + y₀).union
      (Set.countable_range fun k : ℤ => (2 * (k : ℝ) + 1) * Real.pi - y₀)).mono fun y hy => ?_
    obtain ⟨k, hk | hk⟩ := Real.sin_eq_sin_iff.1 (Eq.symm hy : Real.sin y₀ = Real.sin y)
    · exact Or.inl ⟨k, hk.symm⟩
    · exact Or.inr ⟨k, hk.symm⟩
  · have hempty : {y : ℝ | Real.sin y = c} = ∅ := by
      ext y
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hy => h ⟨y, hy⟩
    rw [hempty]
    exact countable_empty

private theorem cos_level (c : ℝ) : {y : ℝ | Real.cos y = c}.Countable := by
  by_cases h : ∃ y₀, Real.cos y₀ = c
  · obtain ⟨y₀, rfl⟩ := h
    refine ((Set.countable_range fun k : ℤ => 2 * (k : ℝ) * Real.pi + y₀).union
      (Set.countable_range fun k : ℤ => 2 * (k : ℝ) * Real.pi - y₀)).mono fun y hy => ?_
    obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.1 (Eq.symm hy : Real.cos y₀ = Real.cos y)
    · exact Or.inl ⟨k, hk.symm⟩
    · exact Or.inr ⟨k, hk.symm⟩
  · have hempty : {y : ℝ | Real.cos y = c} = ∅ := by
      ext y
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hy => h ⟨y, hy⟩
    rw [hempty]
    exact countable_empty

private theorem exp_level (c : ℝ) : {y : ℝ | Real.exp y = c}.Countable :=
  Set.Subsingleton.countable fun a ha b hb =>
    Real.exp_injective ((ha : Real.exp a = c).trans (hb : Real.exp b = c).symm)

/-- The sine of a term of degree one in the axis. -/
theorem CountableLevels.sin {f : ℝ → Option ℝ} {p : ℚ} {s : Option ℝ} (hf : Linear f p s)
    (hp : decide (p ≠ 0) = true) : CountableLevels (fun x => Functions.sinR.apply (f x)) :=
  CountableLevels.of_levels (F := Functions.sinR) (fun _ => trivial) sin_level hf hp

/-- Its cosine. -/
theorem CountableLevels.cos {f : ℝ → Option ℝ} {p : ℚ} {s : Option ℝ} (hf : Linear f p s)
    (hp : decide (p ≠ 0) = true) : CountableLevels (fun x => Functions.cosR.apply (f x)) :=
  CountableLevels.of_levels (F := Functions.cosR) (fun _ => trivial) cos_level hf hp

/-- Its exponential, which takes a number at one point at most. -/
theorem CountableLevels.exp {f : ℝ → Option ℝ} {p : ℚ} {s : Option ℝ} (hf : Linear f p s)
    (hp : decide (p ≠ 0) = true) : CountableLevels (fun x => Functions.expR.apply (f x)) :=
  CountableLevels.of_levels (F := Functions.expR) (fun _ => trivial) exp_level hf hp

/-- A summand that does not mention the axis moves the levels. -/
theorem CountableLevels.add_right {g : ℝ → Option ℝ} (h : CountableLevels g) (k : Option ℝ) :
    CountableLevels (fun x => Value.add (g x) k) := fun c => by
  rcases k with _ | κ
  · have hempty : {x | Value.add (g x) none = some c} = ∅ := by
      ext x
      cases g x <;> simp [Value.add]
    rw [hempty]
    exact countable_empty
  · refine (h (c - κ)).mono fun x hx => ?_
    have hx' : Value.add (g x) (some κ) = some c := hx
    rcases hgx : g x with _ | y
    · rw [hgx] at hx'
      simp [Value.add] at hx'
    · rw [hgx] at hx'
      simp only [Value.add, Option.some.injEq] at hx'
      show g x = some (c - κ)
      rw [hgx, ← hx']
      congr 1
      ring

theorem CountableLevels.add_left {g : ℝ → Option ℝ} (k : Option ℝ) (h : CountableLevels g) :
    CountableLevels (fun x => Value.add k (g x)) := fun c => by
  rcases k with _ | κ
  · have hempty : {x | Value.add none (g x) = some c} = ∅ := by
      ext x
      simp [Value.add]
    rw [hempty]
    exact countable_empty
  · refine (h (c - κ)).mono fun x hx => ?_
    have hx' : Value.add (some κ) (g x) = some c := hx
    rcases hgx : g x with _ | y
    · rw [hgx] at hx'
      simp [Value.add] at hx'
    · rw [hgx] at hx'
      simp only [Value.add, Option.some.injEq] at hx'
      show g x = some (c - κ)
      rw [hgx, ← hx']
      congr 1
      ring

/-- An expression can depend on the draw and still have only countably many
possible values. Partiality is retained as an additional possible value. -/
def CountableValues (g : ℝ → Option ℝ) : Prop := (range g).Countable

theorem CountableValues.rational (f : ℝ → Option ℚ) :
    CountableValues (fun x => Functions.castQR.apply (f x)) := by
  refine (countable_range Functions.castQR.apply).mono ?_
  exact fun _ ⟨x, hx⟩ => ⟨f x, hx⟩

theorem CountableValues.constant (k : Option ℝ) : CountableValues (fun _ => k) :=
  (countable_singleton k).mono fun _ ⟨_, hx⟩ => hx.symm

theorem CountableValues.binary (op : Option ℝ → Option ℝ → Option ℝ)
    {f g : ℝ → Option ℝ} (hf : CountableValues f) (hg : CountableValues g) :
    CountableValues (fun x => op (f x) (g x)) := by
  refine (Set.Countable.image2 hf hg op).mono ?_
  exact fun _ ⟨x, hx⟩ =>
    ⟨f x, mem_range_self x, g x, mem_range_self x, hx⟩

/-- The coincidence set of a function with countable levels and a
countably valued function is countable, even with an arbitrary shift.
The draw used to evaluate the two functions need not be independent. -/
theorem CountableLevels.shift_right {f g : ℝ → Option ℝ} (hf : CountableLevels f)
    (hg : CountableValues g) : CountableLevels (fun x => Value.add (f x) (g x)) := fun c => by
  have hs : (⋃ k ∈ range g, {x | Value.add (f x) k = some c}).Countable :=
    Set.Countable.biUnion hg fun k _ => hf.add_right k c
  exact hs.mono fun x hx => mem_iUnion₂.mpr ⟨g x, mem_range_self x, hx⟩

theorem CountableLevels.shift_left {f g : ℝ → Option ℝ} (hf : CountableValues f)
    (hg : CountableLevels g) : CountableLevels (fun x => Value.add (f x) (g x)) := fun c => by
  have hs : (⋃ k ∈ range f, {x | Value.add k (g x) = some c}).Countable :=
    Set.Countable.biUnion hf fun k _ => CountableLevels.add_left k hg c
  exact hs.mono fun x hx => mem_iUnion₂.mpr ⟨f x, mem_range_self x, hx⟩

end QSym.Distribution.StepSource

namespace QSym.Distribution.DensityProgram
open MeasureTheory Set

/-- A value with countable levels that a weight asks to be other than zero:
where it is, the weight is the weight with that taken to hold. The two have
the same observation where both exist at every point and so does the value. -/
theorem mass_null_levels {w v g : ℝ → Option ℝ} (hg : StepSource.CountableLevels g)
    (tg : ∀ x, Value.Defined (g x)) (tw : ∀ x, Value.Defined (w x))
    (tv : ∀ x, Value.Defined (v x)) (h : ∀ x, Value.nonzero (g x) = some true → w x = v x) :
    massValue (DensityProgram.weight w .lebesgue).presentation =
      massValue (DensityProgram.weight v .lebesgue).presentation := by
  rw [mass_weight, mass_weight]
  have hsame : ∀ x, x ∉ {x | g x = some 0} → (w x).getD 0 = (v x).getD 0 := fun x hx => by
    obtain ⟨y, hy⟩ := tg x
    have hne : y ≠ 0 := fun h0 => hx (by
      show g x = some 0
      rw [hy, h0])
    rw [h x (by rw [hy]; simp [Value.nonzero, hne])]
  have hae : (fun x => (w x).getD 0) =ᵐ[volume] fun x => (v x).getD 0 :=
    Filter.eventuallyEq_of_mem (compl_mem_ae_iff.2 ((hg 0).measure_zero volume)) hsame
  unfold partialIntegral
  by_cases hi : Integrable (fun x => (w x).getD 0) volume
  · rw [if_pos ⟨tw, hi⟩, if_pos ⟨tv, hi.congr hae⟩, integral_congr_ae hae]
  · rw [if_neg fun hc => hi hc.2, if_neg fun hc => hi (hc.2.congr hae.symm)]

end QSym.Distribution.DensityProgram
