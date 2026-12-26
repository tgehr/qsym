import QSym.Binding

/-! A function of a number in an interval, read as one of any real number s: every
positive number is exp(s), every one that is not negative s², every one in (0,1] is
(1+s²)⁻¹ and every one in [0,1) is 1-(1+s²)⁻¹. What two functions have in common at all of
these they have in common on the interval. -/

noncomputable section
namespace QSym.IntervalParameter

variable {β : Type} {c : Option Bool} {X Y : ℝ → Option β} {t : ℝ} {z o m : Option ℝ}

private theorem under {b : Option Bool} (implied : Value.or (Value.not c) b = some true) {x y : Option β} (h : b = some true → x = y) :
    Binding.guardValue c x = Binding.guardValue c y := by
  cases c with
  | none => rfl
  | some c => cases c with
    | false => rfl
    | true =>
      have : b = some true := by cases b <;> simp_all [Value.or, Value.not]
      rw [h this]

theorem exponential (hz : z = some ((0:ℚ):ℝ)) (implied : Value.or (Value.not c) (Value.lt z (some t)) = some true)
    (same : ∀ s : ℝ, (Functions.expR.apply (some s)).bind X = (Functions.expR.apply (some s)).bind Y) :
    Binding.guardValue c (X t) = Binding.guardValue c (Y t) := by
  refine under implied (fun h => ?_)
  have ht : 0 < t := by simpa [hz, Value.lt] using h
  have := same (Real.log t)
  simpa [Function1.apply, Functions.expR, Real.exp_log ht] using this

theorem square (hz : z = some ((0:ℚ):ℝ)) (implied : Value.or (Value.not c) (Value.le z (some t)) = some true)
    (same : ∀ s : ℝ, ((some s).map (fun x => x^2)).bind X = ((some s).map (fun x => x^2)).bind Y) :
    Binding.guardValue c (X t) = Binding.guardValue c (Y t) := by
  refine under implied (fun h => ?_)
  have ht : 0 ≤ t := by simpa [hz, Value.le] using h
  have := same (√t)
  simpa [Real.sq_sqrt ht] using this

private theorem at_unit (ho : o = some ((1:ℚ):ℝ)) (hm : m = some ((-1:ℚ):ℝ)) (h0 : 0 < t) (h1 : t ≤ 1)
    (same : ∀ s : ℝ, (Value.inv (Value.add o ((some s).map (fun x => x^2)))).bind X = ((some s).map (fun x => x^2)).bind Y) :
    X t = (Value.add m (Value.inv (some t))).bind Y := by
  have low : 0 ≤ t⁻¹ - 1 := sub_nonneg.mpr ((one_le_inv₀ h0).mpr h1)
  have h := same (√(t⁻¹ - 1))
  have e : (1:ℝ) + (t⁻¹ - 1) = t⁻¹ := by ring
  have n : t⁻¹ ≠ 0 := inv_ne_zero h0.ne'
  simp only [ho, Option.map_some', Real.sq_sqrt low, Value.add, Value.inv, Option.bind_eq_bind, Option.some_bind, Option.pure_def, Rat.cast_one, e, n, if_false, inv_inv] at h
  rw [show Value.add m (Value.inv (some t)) = some (t⁻¹ - 1) from ?_]
  · simpa [n] using h
  · simp [hm, Value.add, Value.inv, h0.ne']; ring

private theorem at_upper (ho : o = some ((1:ℚ):ℝ)) (hm : m = some ((-1:ℚ):ℝ)) (h0 : 0 ≤ t) (h1 : t < 1)
    (same : ∀ s : ℝ, (Value.add o (Value.mul m (Value.inv (Value.add o ((some s).map (fun x => x^2)))))).bind X = ((some s).map (fun x => x^2)).bind Y) :
    X t = (Value.add m (Value.inv (Value.add o (Value.mul m (some t))))).bind Y := by
  have turn : Value.add o (Value.mul m (some t)) = some (1 - t) := by simp [ho, hm, Value.add, Value.mul]; ring
  have h := at_unit (X := fun u => X (1 - u)) (Y := Y) (t := 1 - t) ho hm (by linarith) (by linarith) (fun s => by
    rw [← same s]
    have n : (1:ℝ) + s^2 ≠ 0 := by positivity
    simp only [ho, hm, Option.map_some', Value.add, Value.mul, Value.inv, Option.bind_eq_bind, Option.some_bind, Option.pure_def, Rat.cast_one, Rat.cast_neg, n, if_false]
    exact congrArg X (by ring))
  rw [turn, ← h]; exact congrArg X (by ring)

theorem unit (hz : z = some ((0:ℚ):ℝ)) (ho : o = some ((1:ℚ):ℝ)) (hm : m = some ((-1:ℚ):ℝ))
    (implied : Value.or (Value.not c) (Value.and (Value.lt z (some t)) (Value.le (some t) o)) = some true)
    (same : ∀ s : ℝ, (Value.inv (Value.add o ((some s).map (fun x => x^2)))).bind X = ((some s).map (fun x => x^2)).bind Y) :
    Binding.guardValue c (X t) = Binding.guardValue c ((Value.add m (Value.inv (some t))).bind Y) := by
  refine under implied (fun h => ?_)
  obtain ⟨h0, h1⟩ : 0 < t ∧ t ≤ 1 := by
    by_cases h0 : 0 < t <;> by_cases h1 : t ≤ 1 <;> simp [hz, ho, Value.lt, Value.le, Value.and, h0, h1] at h ⊢
  exact at_unit ho hm h0 h1 same

theorem upper (hz : z = some ((0:ℚ):ℝ)) (ho : o = some ((1:ℚ):ℝ)) (hm : m = some ((-1:ℚ):ℝ))
    (implied : Value.or (Value.not c) (Value.and (Value.le z (some t)) (Value.lt (some t) o)) = some true)
    (same : ∀ s : ℝ, (Value.add o (Value.mul m (Value.inv (Value.add o ((some s).map (fun x => x^2)))))).bind X = ((some s).map (fun x => x^2)).bind Y) :
    Binding.guardValue c (X t) = Binding.guardValue c ((Value.add m (Value.inv (Value.add o (Value.mul m (some t))))).bind Y) := by
  refine under implied (fun h => ?_)
  obtain ⟨h0, h1⟩ : 0 ≤ t ∧ t < 1 := by
    by_cases h0 : 0 ≤ t <;> by_cases h1 : t < 1 <;> simp [hz, ho, Value.lt, Value.le, Value.and, h0, h1] at h ⊢
  exact at_upper ho hm h0 h1 same

/-- In [0,1] the value at 0, or else at 1, is read by itself. -/
theorem closed (hz : z = some ((0:ℚ):ℝ)) (ho : o = some ((1:ℚ):ℝ)) (hm : m = some ((-1:ℚ):ℝ)) {v : Option β}
    (implied : Value.or (Value.not c) (Value.and (Value.le z (some t)) (Value.le (some t) o)) = some true)
    (same : ∀ s : ℝ, (Value.inv (Value.add o ((some s).map (fun x => x^2)))).bind X = ((some s).map (fun x => x^2)).bind Y) (first : z.bind X = v) :
    Binding.guardValue c (X t) =
      Binding.guardValue c (Binding.conditionalValue (Value.not (Value.nonzero (some t))) v ((Value.add m (Value.inv (some t))).bind Y)) := by
  refine under implied (fun h => ?_)
  obtain ⟨h0, h1⟩ : 0 ≤ t ∧ t ≤ 1 := by
    by_cases h0 : 0 ≤ t <;> by_cases h1 : t ≤ 1 <;> simp [hz, ho, Value.lt, Value.le, Value.and, h0, h1] at h ⊢
  rcases h0.eq_or_lt with rfl | h0
  · rw [← first, hz]; simp [Value.nonzero, Value.not, Binding.conditionalValue]
  · rw [at_unit ho hm h0 h1 same]; simp [Value.nonzero, Value.not, Binding.conditionalValue, h0.ne']

theorem closed_upper (hz : z = some ((0:ℚ):ℝ)) (ho : o = some ((1:ℚ):ℝ)) (hm : m = some ((-1:ℚ):ℝ)) {v : Option β}
    (implied : Value.or (Value.not c) (Value.and (Value.le z (some t)) (Value.le (some t) o)) = some true)
    (same : ∀ s : ℝ, (Value.add o (Value.mul m (Value.inv (Value.add o ((some s).map (fun x => x^2)))))).bind X = ((some s).map (fun x => x^2)).bind Y) (first : o.bind X = v) :
    Binding.guardValue c (X t) = Binding.guardValue c (Binding.conditionalValue (Value.not (Value.nonzero (Value.add o (Value.mul m (some t))))) v
      ((Value.add m (Value.inv (Value.add o (Value.mul m (some t))))).bind Y)) := by
  refine under implied (fun h => ?_)
  obtain ⟨h0, h1⟩ : 0 ≤ t ∧ t ≤ 1 := by
    by_cases h0 : 0 ≤ t <;> by_cases h1 : t ≤ 1 <;> simp [hz, ho, Value.lt, Value.le, Value.and, h0, h1] at h ⊢
  have turn : Value.add o (Value.mul m (some t)) = some (1 - t) := by simp [ho, hm, Value.add, Value.mul]; ring
  rcases h1.eq_or_lt with rfl | h1
  · rw [← first, turn, ho]; simp [Value.nonzero, Value.not, Binding.conditionalValue]
  · rw [at_upper ho hm h0 h1 same, turn]; simp [Value.nonzero, Value.not, Binding.conditionalValue, sub_ne_zero.mpr h1.ne']

end QSym.IntervalParameter
