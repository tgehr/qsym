import QSym.ConstantKernel

/-! Integrating scalar observables against a strict measure is linear
whenever the two integrals exist. No positivity hypothesis is needed. -/
namespace QSym.Distribution

/-- The mass determines a law on a singleton carrier. Its definedness is
needed even for the zero test, which need not preserve divergence. -/
theorem subsingleton_pairing {α : Type} [Subsingleton α] (x : α)
    (d : Option (D α)) (m : ℝ) (mass : massValue d = some m) (f : α → ℝ) :
    (d.bind fun a => integrate a (fun y => some (f y))) = some (m * f x) := by
  cases d with
  | none => contradiction
  | some d =>
    change integrate d (fun _ => some 1) = some m at mass
    have h := integrate_constant_defined d (f x) ⟨_, mass⟩
    have he : (fun y => some (f y)) = (fun _ : α => some (f x)) := by
      funext y
      rw [Subsingleton.elim y x]
    rw [mass] at h
    rw [Option.some_bind, he, h, mul_comm]
    rfl

private theorem both_defined {x y : Option ℝ} (h : Value.Defined (Value.add x y)) :
    Value.Defined x ∧ Value.Defined y := by
  cases x <;> cases y <;> simp_all [Value.Defined, Value.add]

private theorem row_defined {f : ℤ → Option ℝ} (h : Value.Defined (partialSum f)) (i : ℤ) :
    Value.Defined (f i) := by
  unfold partialSum at h
  split at h
  · rename_i hs
    exact Option.isSome_iff_exists.mp (hs.1 i)
  · simp [Value.Defined] at h

theorem integrate_test_add (d : D α) (f g : α → Option ℝ)
    (hf : Value.Defined (integrate d f)) (hg : Value.Defined (integrate d g)) :
    integrate d (fun x => Value.add (f x) (g x)) =
      Value.add (integrate d f) (integrate d g) := by
  induction d with
  | invalid | dirac => rfl
  | zero => simp [integrate, Value.add]
  | density w v =>
    refine Eq.trans ?_ (partialIntegral_add_defined MeasureTheory.volume _ _ hf hg)
    apply congrArg (partialIntegral MeasureTheory.volume)
    funext r
    cases v r with
    | none => cases w r <;> rfl
    | some x =>
      simp only [Option.some_bind]
      cases w r <;> cases f x <;> cases g x <;> simp [Value.mul, Value.add, mul_add]
  | add a b ha hb =>
    obtain ⟨af,bf⟩ := both_defined (x := integrate a f) (y := integrate b f) hf
    obtain ⟨ag,bg⟩ := both_defined (x := integrate a g) (y := integrate b g) hg
    simp only [integrate, ha af ag, hb bf bg]
    cases integrate a f <;> cases integrate a g <;> cases integrate b f <;>
      cases integrate b g <;> simp [Value.add, add_add_add_comm]
  | scale c a ih =>
    have sub (score : α → Option ℝ) (h : Value.Defined (integrate (.scale c a) score)) :
        Value.Defined (integrate a score) := by
      cases h' : integrate a score <;> simp_all [Value.Defined, integrate, Value.mul]
    rw [integrate, ih (sub _ hf) (sub _ hg), integrate, integrate]
    cases integrate a f <;> cases integrate a g <;> simp [Value.add, Value.mul, mul_add]
  | integral k ih =>
    have u := (partialIntegral_defined_iff _ _).mp (show Value.Defined
      (partialIntegral MeasureTheory.volume (fun x => integrate (k x) f)) from hf)
    have v := (partialIntegral_defined_iff _ _).mp (show Value.Defined
      (partialIntegral MeasureTheory.volume (fun x => integrate (k x) g)) from hg)
    refine Eq.trans ?_ (partialIntegral_add_defined MeasureTheory.volume _ _ hf hg)
    exact congrArg (partialIntegral MeasureTheory.volume) (funext fun i => ih i (u.1 i) (v.1 i))
  | sum k ih =>
    let u := fun i => integrate (k i) f
    let v := fun i => integrate (k i) g
    change Value.Defined (partialSum u) at hf
    change Value.Defined (partialSum v) at hg
    refine (congrArg partialSum (funext fun i => ih i (row_defined hf i) (row_defined hg i))).trans ?_
    have h : (Summation.value norm (some u)).isSome := by
      rw [← partialSum_eq_value]
      exact Option.isSome_iff_exists.mpr hf
    change partialSum (fun i => Value.add (u i) (v i)) = Value.add (partialSum u) (partialSum v)
    simpa only [partialSum_eq_value] using SummationLinearity.add_known Value.add
      (by intro a b; cases a <;> cases b <;> rfl) u v h

/-- Two readings determine every observable on a Boolean carrier. -/
theorem bool_pairing (d : Option (D Bool)) (z m : ℝ)
    (mass : massValue d = some z)
    (positive : massValue (weightValue (some fun x => some (if x then 1 else 0)) d) = some m)
    (f : Bool → ℝ) :
    (d.bind fun a => integrate a (fun x => some (f x))) =
      some ((z - m) * f false + m * f true) := by
  rw [mass_weight_test] at positive
  cases d with
  | none => contradiction
  | some d =>
    let s : Bool → Option ℝ := fun x => some (if x then 1 else 0)
    change integrate d s = some m at positive
    change integrate d (fun _ => some 1) = some z at mass
    have h := integrate_constant_defined d (f false) ⟨_, mass⟩
    rw [mass] at h
    by_cases e : f true - f false = 0
    · have eq : (fun x => some (f x)) = (fun _ => some (f false)) := by
        funext x; cases x <;> simp [sub_eq_zero.mp e]
      simp only [Option.some_bind, eq, h, Value.mul, sub_eq_zero.mp e]
      congr 1; ring
    have eq : (fun x => some (f x)) = (fun x => Value.add (some (f false))
        (Value.mul (some (f true - f false)) (s x))) := by
      funext x; cases x <;> simp [Value.add, Value.mul, s]
    have h' := integrate_scale_test d _ e s
    rw [positive] at h'
    simp only [Option.some_bind, eq]
    rw [integrate_test_add d _ _ ⟨_, h⟩ ⟨_, h'⟩, h, h']
    simp only [Value.add, Value.mul]
    congr 1; ring

/-- Cancel a null summand against total tests. The other summand may
itself be undefined or give a divergent integral on that test. -/
theorem add_null_right {a b c : Option (D α)}
    (ha : TotalEq a c) (hb : TotalEq b zeroValue) : TotalEq (addValue a b) c := by
  intro f
  rw [integrate_addValue, ha f, hb f]
  change Value.add _ (some 0) = _
  cases c.bind (fun d => integrate d (fun x => some (f x))) <;> simp [Value.add]

theorem add_null_left {a b c : Option (D α)}
    (ha : TotalEq a zeroValue) (hb : TotalEq b c) : TotalEq (addValue a b) c := by
  intro f
  rw [integrate_addValue, ha f, hb f]
  change Value.add (some 0) _ = _
  cases c.bind (fun d => integrate d (fun x => some (f x))) <;> simp [Value.add]

end QSym.Distribution
