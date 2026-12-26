import QSym.Symmetric

/-! Cancellation of a common likelihood in a partial observation. The
likelihood need only be evaluated on the active domain. A zero likelihood
there rejects all runs, while an undefined observation stays undefined. -/
namespace QSym.Distribution.CommonAtoms

private theorem test_add {α : Type} (a b : Option (D α)) (f : α → ℝ) :
    ((addValue a b).bind fun d => integrate d (fun z => some (f z))) =
      Value.add (a.bind fun d => integrate d (fun z => some (f z)))
        (b.bind fun d => integrate d (fun z => some (f z))) := by
  cases a with
  | none => rfl
  | some a =>
    cases b with
    | some b => rfl
    | none =>
      change none = Value.add (integrate a (fun z => some (f z))) none
      cases integrate a (fun z => some (f z)) <;> rfl

/-- Two unit-mass payloads with the same likelihood. They need not be
atomic, and a test may fail to be integrable against either of them. -/
theorem shared {α : Type} (support : Prop) [Decidable support]
    {x y : D α} {a b : Option (D α)} {w : ℝ}
    (hx : massValue (some x) = some 1) (hy : massValue (some y) = some 1)
    (hw : if support then 0 < w else w = 0)
    (ha : TotalEq a (some (w •ᵐ x))) (hb : TotalEq b (some (w •ᵐ y))) :
    PartialLaw (addValue a b)
      (if support then some ((1/2) •ᵐ x +ᵐ (1/2) •ᵐ y) else zeroValue)
      (some (if support then 0 else 1)) := by
  have hm : massValue (addValue a b) = some (w + w) := by
    rw [mass_addValue, ha.mass, hb.mass]
    change Value.add (massValue (scaleValue (some w) (some x)))
      (massValue (scaleValue (some w) (some y))) = _
    simp [mass_scaleValue, hx, hy, Value.mul, Value.add]
  by_cases hs : support
  · rw [if_pos hs] at hw
    rw [if_pos hs, if_pos hs]
    refine PartialLaw.active hm (add_pos hw hw) ?_
    intro f
    rw [test_add, ha f, hb f]
    simp only [Option.some_bind, integrate]
    cases integrate x (fun z => some (f z)) <;>
      cases integrate y (fun z => some (f z)) <;>
      simp [Value.mul, Value.add]
    ring
  · rw [if_neg hs] at hw
    rw [if_neg hs, if_neg hs]
    exact PartialLaw.empty (by simpa [hw] using hm)

theorem law (c : ℝ) (support : Prop) [Decidable support] (x y : ℝ)
    {p n : Option Bool} {a b : Option (D ℝ)}
    (hp : p = Value.lt (some 0) (some c))
    (hn : n = Value.lt (some c) (some 0))
    (ha : 0 < c → ∃ w : ℝ, (if support then 0 < w else w = 0) ∧
      TotalEq a (some (w •ᵐ δᵐ x)) ∧ TotalEq b (some (w •ᵐ δᵐ y))) :
    PartialLaw (Binding.conditionalValue p (addValue a b) (Binding.guardValue n zeroValue))
      (if c ≠ 0 then
        (if 0 < c ∧ support then some ((1/2) •ᵐ δᵐ x +ᵐ (1/2) •ᵐ δᵐ y) else zeroValue)
        else none)
      (if c ≠ 0 then some (if 0 < c ∧ support then 0 else 1) else none) := by
  rcases lt_trichotomy 0 c with h | h | h
  · obtain ⟨w, hw, hx, hy⟩ := ha h
    simpa [hp, Value.lt, h, h.ne', Binding.conditionalValue] using
      (shared support (x := δᵐ x) (y := δᵐ y) rfl rfl hw hx hy)
  · simp [← h, hp, hn, Value.lt, Binding.conditionalValue, Binding.guardValue]
    exact PartialLaw.invalid
  · simp [h, h.ne, not_lt.mpr h.le, hp, hn, Value.lt,
      Binding.conditionalValue, Binding.guardValue]
    exact PartialLaw.empty rfl

theorem score (c : ℝ) (support : Prop) [Decidable support] (x y : ℝ) (f : ℝ → ℝ)
    {d : Option (D ℝ)} {err : Option ℝ}
    (h : PartialLaw d (if c ≠ 0 then
      (if 0 < c ∧ support then some ((1/2) •ᵐ δᵐ x +ᵐ (1/2) •ᵐ δᵐ y) else zeroValue)
      else none) err) :
    PartialScore d f (if c ≠ 0 then
      some (if 0 < c ∧ support then (1/2) * f x + (1/2) * f y else 0) else none) := by
  apply h.score
  split
  · split <;> rfl
  · rfl

theorem centered (c : ℝ) (support : Prop) [Decidable support] (x y : ℝ)
    {d : Option (D ℝ)} {err : Option ℝ}
    (h : PartialLaw d (if c ≠ 0 then
      (if 0 < c ∧ support then some ((1/2) •ᵐ δᵐ x +ᵐ (1/2) •ᵐ δᵐ y) else zeroValue)
      else none) err) (hxy : x = -y) :
    PartialScore d (fun t => t) (if c ≠ 0 then some 0 else none) := by
  simpa [hxy] using score c support x y (fun t => t) h

theorem midpoint (c : ℝ) (support : Prop) [Decidable support] (x y m : ℝ)
    {d : Option (D ℝ)} {err : Option ℝ}
    (h : PartialLaw d (if c ≠ 0 then
      (if 0 < c ∧ support then some ((1/2) •ᵐ δᵐ x +ᵐ (1/2) •ᵐ δᵐ y) else zeroValue)
      else none) err) (hxy : x + y = m + m) :
    PartialScore d (fun t => t) (if c ≠ 0 then
      some (if 0 < c ∧ support then m else 0) else none) := by
  have eq : (1/2) * x + (1/2) * y = m := by rw [← mul_add, hxy]; ring
  simpa only [eq] using score c support x y (fun t => t) h

theorem merge (c : ℝ) (support : Prop) [Decidable support] (x y : ℝ)
    {d : Option (D ℝ)} {err : Option ℝ}
    (h : PartialLaw d (if c ≠ 0 then
      (if 0 < c ∧ support then some ((1/2) •ᵐ δᵐ x +ᵐ (1/2) •ᵐ δᵐ y) else zeroValue)
      else none) err) (hxy : x = y) :
    PartialLaw d (if c ≠ 0 then
      (if 0 < c ∧ support then some (δᵐ x) else zeroValue) else none) err := by
  refine ⟨fun f => (h.normalized f).trans ?_, h.error⟩
  split
  · split
    · change some ((1/2) * f x + (1/2) * f y) = some (f x)
      rw [hxy]
      exact congrArg some (by ring)
    · rfl
  · rfl

theorem singleScore (c : ℝ) (support : Prop) [Decidable support] (x : ℝ) (f : ℝ → ℝ)
    {d : Option (D ℝ)} {err : Option ℝ}
    (h : PartialLaw d (if c ≠ 0 then
      (if 0 < c ∧ support then some (δᵐ x) else zeroValue) else none) err) :
    PartialScore d f (if c ≠ 0 then
      some (if 0 < c ∧ support then f x else 0) else none) := by
  apply h.score
  split
  · split <;> rfl
  · rfl

#qsym_check_axioms shared
#qsym_check_axioms law
#qsym_check_axioms score
#qsym_check_axioms centered
#qsym_check_axioms midpoint
#qsym_check_axioms merge
#qsym_check_axioms singleScore
end QSym.Distribution.CommonAtoms
