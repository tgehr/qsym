import QSym.EventLaw

/-! A parameter guard can discard the entire source. On the accepted
branch the ordinary Boolean event law applies. On the discarded branch
normalization and raw failure mass follow different conventions. -/

noncomputable section
namespace QSym.Distribution.EventLaw

structure Discarded (d : Option (D (D Bool))) (p : Option Bool) (x y e : Option ℝ) : Prop where
  total : massValue d = Value.mask p (some 1)
  success : massValue (bindValue d (some some)) = Value.mask p (some 1)
  moment : massValue (weightValue (some fun b => some (score b))
    (bindValue d (some some))) = Value.mask p x
  valid : Binding.definedValue p = some true
  defined : Binding.definedValue (Value.mask p x) = some true
  miss : Value.add (some 1) (Value.mul x (some (-1))) = y
  error : Value.mask (Value.not p) (some 1) = e

variable {d : Option (D (D Bool))} {p : Option Bool} {x y e : Option ℝ}

theorem Discarded.cases (h : Discarded d p x y e) :
    p = some false ∨ Readings d p x y e := by
  obtain ⟨b, rfl⟩ := Option.isSome_iff_exists.mp (Option.some.inj h.valid)
  cases b
  · exact .inl rfl
  · exact .inr ⟨h.total, h.success, h.moment, h.valid, h.defined, h.miss, h.error⟩

theorem Discarded.normalized (h : Discarded d p x y e) :
    TotalEq (normalizeAgainst d (bindValue d (some some))) (law p x y) := by
  rcases h.cases with rfl | live
  · rw [normalizeAgainst_zero _ h.total]
    exact fun _ => rfl
  · exact live.normalized

theorem Discarded.failure (h : Discarded d p x y e) :
    ∃ v, e = some v ∧ FailureShare d (bindValue d (some some)) v := by
  rcases h.cases with rfl | live
  · exact ⟨1, h.error.symm, 0, 0, h.total, h.success, le_rfl, le_rfl, by simp⟩
  · obtain ⟨v, hv, hf, _⟩ := live.failure
    exact ⟨v, hv, hf⟩

theorem Discarded.expected (h : Discarded d p x y e) :
    CheckedMean d score (if p = some true then x else some 0) := by
  rcases h.cases with rfl | live
  · have hm := h.moment
    rw [mass_weight_test] at hm
    exact ⟨0, rfl, hm, .inr ⟨h.success, rfl⟩⟩
  · exact live.expected

theorem Discarded.cumulative (h : Discarded d p x y e) (t : ℝ) :
    ∃ v, ray p y t = some v ∧ RawIntegral (bindValue d (some some))
      (fun b => if score b ≤ t then 1 else 0) v := by
  rcases h.cases with rfl | live
  · refine ⟨0, rfl, ?_⟩
    unfold RawIntegral
    rw [bool_pairing _ 0 0 h.success h.moment]
    simp
  · exact live.cumulative t

end QSym.Distribution.EventLaw
