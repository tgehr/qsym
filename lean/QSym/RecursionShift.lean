import QSym.Binding

namespace QSym.Recursion
open OmegaCompletePartialOrder
attribute [local instance] Classical.propDecidable

variable {β : Type}

theorem subN_some (y c : ℕ) :
    Functions.subN.apply (some y) (some c) = if c ≤ y then some (y - c) else none := by
  by_cases h : c ≤ y <;> simp [Function2.apply, Functions.subN, h]

theorem addN_some (m c : ℕ) : Functions.addN.apply (some m) (some c) = some (m + c) := by
  simp [Function2.apply, Functions.addN]

/-- A call through a shifted argument is the call of the shifted function. -/
theorem shift_call (v : Option ℕ) (c : ℕ) (g : ℕ → Option β) :
    (Functions.subN.apply v (some c)).bind g =
      v.bind (fun y => (Functions.subN.apply (some y) (some c)).bind g) := by
  cases v <;> simp [Function2.apply]

/-- A call `f(n sub k)` at `n = m + c` is the shifted call `g(m sub k)`. -/
theorem shift_sub_call (m c k : ℕ) (g : ℕ → Option β) :
    (Functions.subN.apply (some m) (some k)).bind g =
      (Functions.subN.apply (some (m + c)) (some k)).bind
        (fun y => (Functions.subN.apply (some y) (some c)).bind g) := by
  rw [subN_some, subN_some]
  by_cases h : k ≤ m
  · have h' : k ≤ m + c := le_trans h (Nat.le_add_right m c)
    have hc : c ≤ m + c - k := by omega
    have he : m + c - k - c = m - k := by omega
    simp [h, h', hc, he, subN_some]
  · by_cases h' : k ≤ m + c
    · have hc : ¬ c ≤ m + c - k := by omega
      simp [h, h', hc, subN_some]
    · simp [h, h']

/-- The test `n = c` at `n = m + c` is the test `m = 0`. -/
theorem shift_test_zero (m c : ℕ) (d : ℤ) (hd : d = c) :
    Functions.castNZ.apply (some m) =
      Functions.addZ.apply (Functions.castNZ.apply (some (m + c))) (Functions.mulZ.apply (some (-1)) (some d)) := by
  subst hd
  simp [Function1.apply, Function2.apply, Functions.castNZ, Functions.addZ, Functions.mulZ]

/-- The test `n = d` at `n = m + c`, for `d ≥ c`, is the test `m = d - c`. -/
theorem shift_test (m c : ℕ) (d e : ℤ) (h : d = e + c) :
    Functions.addZ.apply (Functions.castNZ.apply (some m)) (Functions.mulZ.apply (some (-1)) (some e)) =
      Functions.addZ.apply (Functions.castNZ.apply (some (m + c))) (Functions.mulZ.apply (some (-1)) (some d)) := by
  subst h
  simp [Function1.apply, Function2.apply, Functions.castNZ, Functions.addZ, Functions.mulZ]
  ring

/-- The cast of the index at `n = m + c` is the cast of `m` plus `c`. -/
theorem shift_castZ (m c : ℕ) (d : ℤ) (hd : d = c) :
    Functions.addZ.apply (Functions.castNZ.apply (some m)) (some d) =
      Functions.castNZ.apply (some (m + c)) := by
  subst hd
  simp [Function1.apply, Function2.apply, Functions.castNZ, Functions.addZ]

theorem shift_castQ (m c : ℕ) (d : ℚ) (hd : d = c) :
    Functions.addQ.apply (Functions.castZQ.apply (Functions.castNZ.apply (some m))) (some d) =
      Functions.castZQ.apply (Functions.castNZ.apply (some (m + c))) := by
  subst hd
  simp [Function1.apply, Function2.apply, Functions.castNZ, Functions.castZQ, Functions.addQ]

theorem shift_castR (m c : ℕ) (d : ℤ) (hd : d = c) :
    Value.add (Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply (some m)))) (some (d : ℝ)) =
      Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply (some (m + c)))) := by
  subst hd
  simp [Value.add, Function1.apply, Functions.castNZ, Functions.castZQ, Functions.castQR]

theorem shift_castC (m c : ℕ) (d : ℤ) (hd : d = c) :
    Value.add (Functions.castRC.apply (Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply (some m)))))
        (some ((d : ℂ) + ((0 : ℤ) : ℂ) * Complex.I)) =
      Functions.castRC.apply (Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply (some (m + c))))) := by
  subst hd
  simp [Value.add, Function1.apply, Functions.castNZ, Functions.castZQ, Functions.castQR, Functions.castRC]

/-- The index less `k ≤ c` at `n = m + c` is `m` plus `c - k`, and `m` for
`k = c`. -/
theorem shift_sub (m c k d : ℕ) (hk : k ≤ c) (hd : d = c - k) :
    Functions.addN.apply (some m) (some d) = Functions.subN.apply (some (m + c)) (some k) := by
  subst hd
  rw [addN_some, subN_some, if_pos (by omega)]
  congr 1
  omega

theorem shift_sub_self (m c : ℕ) :
    (some m : Option ℕ) = Functions.subN.apply (some (m + c)) (some c) := by
  rw [subN_some, if_pos (by omega)]
  congr 1
  omega

/-- The cast of the index less `k ≤ c` at `n = m + c` is the cast of `m`
plus `c - k`. -/
theorem shift_sub_castZ (m c k : ℕ) (d : ℤ) (hk : k ≤ c) (hd : d = ((c - k : ℕ) : ℤ)) :
    Functions.addZ.apply (Functions.castNZ.apply (some m)) (some d) =
      Functions.castNZ.apply (Functions.subN.apply (some (m + c)) (some k)) := by
  subst hd
  rw [subN_some, if_pos (by omega)]
  simp [Function1.apply, Function2.apply, Functions.castNZ, Functions.addZ]
  omega

theorem shift_sub_castQ (m c k : ℕ) (d : ℚ) (hk : k ≤ c) (hd : d = ((c - k : ℕ) : ℚ)) :
    Functions.addQ.apply (Functions.castZQ.apply (Functions.castNZ.apply (some m))) (some d) =
      Functions.castZQ.apply (Functions.castNZ.apply (Functions.subN.apply (some (m + c)) (some k))) := by
  subst hd
  rw [subN_some, if_pos (by omega)]
  have e : ((m + c - k : ℕ) : ℚ) = (m : ℚ) + ((c - k : ℕ) : ℚ) := by
    rw [Nat.cast_sub (by omega : k ≤ m + c), Nat.cast_sub hk]; push_cast; ring
  simp [Function1.apply, Function2.apply, Functions.castNZ, Functions.castZQ, Functions.addQ, e]

theorem shift_sub_castR (m c k : ℕ) (d : ℤ) (hk : k ≤ c) (hd : d = ((c - k : ℕ) : ℤ)) :
    Value.add (Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply (some m)))) (some (d : ℝ)) =
      Functions.castQR.apply (Functions.castZQ.apply (Functions.castNZ.apply (Functions.subN.apply (some (m + c)) (some k)))) := by
  subst hd
  rw [subN_some, if_pos (by omega)]
  have e : ((m + c - k : ℕ) : ℝ) = (m : ℝ) + ((c - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : k ≤ m + c), Nat.cast_sub hk]; push_cast; ring
  simp [Value.add, Function1.apply, Functions.castNZ, Functions.castZQ, Functions.castQR, e]

private theorem functional_apply (p : Program ℕ β β) (h : ℕ → Part β) (x : ℕ) :
    p.functional h x = Part.ofOption (p.eval (fun y => (h y).toOption) x) := by
  change p.continuous x h = _
  rw [← p.toOption_continuous x h, Part.of_toOption]

private theorem none_of_not_dom {v : Part β} (h : ¬ v.Dom) : v = Part.none :=
  Part.eq_none_iff'.mpr h

/-- A recursion whose domain starts at `c` is its recursion shifted down by
`c`, read back through the partial subtraction of `c`. -/
theorem fixed_shift (p q : Program ℕ β β) (c : ℕ)
    (hq : ∀ g m, q.eval g m = p.eval (fun y => (Functions.subN.apply (some y) (some c)).bind g) (m + c))
    (hd : ∀ x, Value.Defined (FixedPoint.value p.functional x) → c ≤ x) (x : ℕ) :
    FixedPoint.value p.functional x =
      (Functions.subN.apply (some x) (some c)).bind (FixedPoint.value q.functional) := by
  classical
  let F := p.functional
  let G := q.functional
  let P := FixedPoint.least F
  let Q := FixedPoint.least G
  -- Reading a function back through the subtraction of `c`.
  let U : (ℕ → Part β) → (ℕ → Part β) := fun h y => if c ≤ y then h (y - c) else Part.none
  have hU : ∀ h y, (U h y).toOption = (Functions.subN.apply (some y) (some c)).bind (fun z => (h z).toOption) := by
    intro h y
    rw [subN_some]
    by_cases hy : c ≤ y
    · simp [U, hy]
    · simp [U, hy, Part.none_toOption]
  have hUm : Monotone U := by
    intro h k hk y
    by_cases hy : c ≤ y
    · simp only [U, hy, if_true]; exact hk (y - c)
    · simp only [U, hy, if_false]; exact le_rfl
  -- The shifted functional reads the original one at `m + c`.
  have hG : ∀ h m, G h m = F (U h) (m + c) := by
    intro h m
    change q.functional h m = p.functional (U h) (m + c)
    rw [functional_apply, functional_apply, hq]
    congr 2
    funext y
    exact (hU h y).symm
  -- The least fixed point is undefined below `c`.
  have hP : ∀ y, ¬ c ≤ y → P y = Part.none := by
    intro y hy
    apply none_of_not_dom
    intro hdom
    exact hy (hd y ((FixedPoint.defined_value F y).mpr hdom))
  have hUT : ∀ h : ℕ → Part β, (∀ y, ¬ c ≤ y → h y = Part.none) → U (fun m => h (m + c)) = h := by
    intro h hh
    funext y
    by_cases hy : c ≤ y
    · simp only [U, hy, if_true, Nat.sub_add_cancel hy]
    · simp only [U, hy, if_false]; exact (hh y hy).symm
  have hTU : ∀ h : ℕ → Part β, (fun m => U h (m + c)) = h := by
    intro h
    funext m
    simp [U]
  -- The shift of the least fixed point is a fixed point of the shifted functional.
  have h1 : Q ≤ fun m => P (m + c) := by
    apply FixedPoint.least_le
    intro m
    rw [hG, hUT P hP]
    exact le_of_eq (congrFun (FixedPoint.unfold F) (m + c))
  -- Reading the shifted least fixed point back is a fixed point of the original.
  have h2 : P ≤ U Q := by
    have hu : U Q ≤ P := by
      have := hUm h1
      rwa [hUT P hP] at this
    have hFu : F (U Q) ≤ P := (F.monotone hu).trans (FixedPoint.unfold F).le
    have hlow : ∀ y, ¬ c ≤ y → F (U Q) y = Part.none := by
      intro y hy
      apply none_of_not_dom
      intro hdom
      obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp hdom
      have := hFu y v hv
      rw [hP y hy] at this
      exact Part.not_mem_none v this
    have hfix : F (U Q) = U Q := by
      have hQ : Q = fun m => F (U Q) (m + c) := by
        funext m
        rw [← hG]
        exact (congrFun (FixedPoint.unfold G) m).symm
      calc F (U Q) = U (fun m => F (U Q) (m + c)) := (hUT _ hlow).symm
        _ = U Q := by rw [← hQ]
    exact FixedPoint.least_le F (le_of_eq hfix)
  have hQP : Q = fun m => P (m + c) := by
    apply le_antisymm h1
    intro m
    have := h2 (m + c)
    simpa [U] using this
  -- Read the values.
  change (P x).toOption = _
  rw [subN_some]
  by_cases hx : c ≤ x
  · simp only [hx, if_true, Option.some_bind]
    change (P x).toOption = (Q (x - c)).toOption
    rw [hQP]
    simp only [Nat.sub_add_cancel hx]
  · simp only [hx, if_false, Option.none_bind]
    rw [hP x hx]
    exact @Part.none_toOption β (Classical.propDecidable _)

/-- The domain of the recursion as a set of inputs, all at least `c`. -/
theorem shift_bound {v : ℕ → Option β} {f : Option (ℕ → Option β)} (hf : f = some v) {S : Set ℕ}
    (hS : Binding.inputDomain f = some S) (c : ℕ) (hc : ∀ x, x ∈ S → c ≤ x) :
    ∀ x, Value.Defined (v x) → c ≤ x := by
  subst hf
  intro x hx
  apply hc x
  have he : S = {x | (v x).isSome} := (Option.some.inj hS).symm
  rw [he]
  obtain ⟨w, hw⟩ := hx
  simp [hw]

theorem leN_bound (c x : ℕ) (h : Functions.leN.apply (some c) (some x) = some true) : c ≤ x := by
  by_contra hn
  simp [Function2.apply, Functions.leN, hn] at h

theorem nonzeroN_bound (x : ℕ) (h : Functions.nonzeroN.apply (some x) = some true) : 1 ≤ x := by
  by_contra hn
  have hx : x = 0 := by omega
  subst hx
  simp [Function1.apply, Functions.nonzeroN] at h

end QSym.Recursion
