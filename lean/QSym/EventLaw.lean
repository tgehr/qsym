import QSym.CheckedScores
import QSym.LinearTests

/-! Reconstruct a marked Boolean result from three scalar readings. The
admissibility test controls the mass of successful outcomes, independently
of the event. In particular, an inadmissible input never requires evaluating
the unmasked probability or dividing by a missing success mass. -/

noncomputable section
namespace QSym.Distribution.EventLaw

def score (x : Bool) : ℝ := if x then 1 else 0

def law (p : Option Bool) (x y : Option ℝ) : Option (D Bool) :=
  if p = some true then do
    let no ← y
    let yes ← x
    return no •ᵐ δᵐ false +ᵐ yes •ᵐ δᵐ true
  else zeroValue

def ray (p : Option Bool) (y : Option ℝ) (t : ℝ) : Option ℝ :=
  if p = some true then
    y.map fun no => (if 0 ≤ t ∧ t < 1 then no else 0) + (if 1 ≤ t then 1 else 0)
  else some 0

structure Readings (d : Option (D (D Bool))) (p : Option Bool) (x y e : Option ℝ) : Prop where
  total : massValue d = some 1
  success : massValue (bindValue d (some some)) = Value.mask p (some 1)
  moment : massValue (weightValue (some fun x => some (score x))
    (bindValue d (some some))) = Value.mask p x
  valid : Binding.definedValue p = some true
  defined : Binding.definedValue (Value.mask p x) = some true
  miss : Value.add (some 1) (Value.mul x (some (-1))) = y
  error : Value.mask (Value.not p) (some 1) = e

variable {d : Option (D (D Bool))} {p : Option Bool} {x y e : Option ℝ}

theorem Readings.cases (h : Readings d p x y e) :
    (p = some false ∧ e = some 1) ∨
    (p = some true ∧ e = some 0 ∧ ∃ v : ℝ, x = some v ∧ y = some (1 - v)) := by
  obtain ⟨b, rfl⟩ := Option.isSome_iff_exists.mp (Option.some.inj h.valid)
  cases b
  · exact .inl ⟨rfl, h.error.symm⟩
  · obtain ⟨v, hv⟩ : ∃ v, x = some v := Option.isSome_iff_exists.mp (Option.some.inj h.defined)
    refine .inr ⟨rfl, h.error.symm, v, hv, ?_⟩
    rw [← h.miss, hv]
    simp [Value.mul, Value.add, sub_eq_add_neg]

theorem Readings.raw (h : Readings d p x y e) :
    TotalEq (bindValue d (some some)) (law p x y) := by
  intro f
  have hs := h.success
  have ht := h.moment
  rcases h.cases with ⟨rfl,_⟩ | ⟨rfl,_,v,rfl,rfl⟩
  · rw [bool_pairing _ 0 0 hs ht f]
    change _ = some 0
    simp
  · rw [bool_pairing _ 1 v hs ht f]
    rfl

theorem Readings.normalized (h : Readings d p x y e) :
    TotalEq (normalizeAgainst d (bindValue d (some some))) (law p x y) := by
  intro f
  rw [normalizeAgainst, h.total, Option.some_bind, if_neg one_ne_zero, integrate_scaleValue,
    h.raw f, inv_one]
  cases (law p x y).bind (fun k => integrate k (fun z => some (f z))) <;> simp [Value.mul]

theorem Readings.failure (h : Readings d p x y e) :
    ∃ v, e = some v ∧ FailureShare d (bindValue d (some some)) v ∧
      FailureMass d (bindValue d (some some)) v := by
  rcases h.cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl,_⟩
  · exact ⟨1, rfl, ⟨1,0,h.total,h.success,le_rfl,zero_le_one,by simp⟩,
      ⟨1,0,h.total,h.success,le_rfl,zero_le_one,by simp⟩⟩
  · exact ⟨0, rfl, ⟨1,1,h.total,h.success,zero_le_one,le_rfl,by simp⟩,
      ⟨1,1,h.total,h.success,zero_le_one,le_rfl,by simp⟩⟩

theorem Readings.expected (h : Readings d p x y e) :
    CheckedMean d score (if p = some true then x else some 0) := by
  have hm := h.moment
  rw [mass_weight_test] at hm
  rcases h.cases with ⟨rfl,_⟩ | ⟨rfl,_,v,rfl,_⟩
  · exact ⟨0, rfl, hm, .inr ⟨h.success, rfl⟩⟩
  · exact ⟨v, rfl, hm, .inl ⟨1, zero_lt_one, h.success, by rw [one_mul]; exact hm⟩⟩

theorem Readings.cumulative (h : Readings d p x y e) (t : ℝ) :
    ∃ v, ray p y t = some v ∧ RawIntegral (bindValue d (some some))
      (fun b => if score b ≤ t then 1 else 0) v := by
  have hi := h.raw (fun b => if score b ≤ t then 1 else 0)
  rcases h.cases with ⟨rfl,_⟩ | ⟨rfl,_,v,rfl,rfl⟩
  · exact ⟨0, rfl, hi⟩
  · refine ⟨_, rfl, hi.trans ?_⟩
    change some ((1-v) * (if (0:ℝ) ≤ t then 1 else 0) + v * (if (1:ℝ) ≤ t then 1 else 0)) =
      some ((if 0 ≤ t ∧ t < 1 then 1-v else 0) + (if 1 ≤ t then 1 else 0))
    by_cases h₁ : 1 ≤ t
    · simp [h₁, not_lt.mpr h₁, le_trans zero_le_one h₁]
    · simp [h₁, lt_of_not_ge h₁]

end QSym.Distribution.EventLaw
