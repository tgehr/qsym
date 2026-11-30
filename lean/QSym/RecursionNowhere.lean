import QSym.SetFixed

/-! Recursions that can never complete a value. -/
namespace QSym.Recursion

variable {α β : Type}

/-- If the first approximation is undefined at every input, the undefined
function is already a fixed point, hence the least one. No input completes
a value, however far the recursion would explore. -/
theorem fixed_nowhere (p : Program α β β) (f : (α → Option β) → Option (α → Option β))
    (h : ∀ g, f g = some (fun x => p.eval g x)) (first : f (fun _ => none) = some (fun _ => none)) :
    fixedValue (some f) = some (fun _ => none) := by
  classical
  have missing (x : α) : p.eval (fun _ => none) x = none :=
    congrFun (Option.some.inj ((h _).symm.trans first)) x
  have empty (x : α) : ((⊥ : α → Part β) x).toOption = none :=
    Part.toOption_eq_none_iff.mpr (fun h => h.elim)
  have bottom : p.functional ⊥ = ⊥ := by
    funext x
    have e := p.toOption_continuous x (⊥ : α → Part β)
    simp only [empty, missing] at e
    exact (Part.of_toOption _).symm.trans (congrArg Part.ofOption e)
  have least : FixedPoint.least p.functional = ⊥ :=
    le_antisymm (FixedPoint.least_le p.functional bottom.le) bot_le
  rw [fixed_program p f h]
  apply congrArg some
  funext x
  unfold FixedPoint.value
  simpa only [least] using empty x

end QSym.Recursion

namespace QSym.Binding

/-- A term whose definedness reduces to `false` is undefined. With the
definedness of a recursive call reduced through the inferred domain of its
recursion, this replaces a call that would only unfold forever. -/
theorem Reduction.undefined {x : Expr Γ a} (h : Reduction (.defined x) (.scalar (.bool false))) :
    Reduction x (.constant none) := .ofEq (by
  intro ξ ρ
  have e := h.sound ξ ρ
  cases hx : x.eval ξ ρ with
  | none => rfl
  | some v => simp [Expr.eval, QSym.Expr.eval, definedValue, hx] at e)

end QSym.Binding

namespace QSym.SetFixed

/-- If one more round of the domain predicate cannot leave the domain of the
first approximation, that is the domain of the recursion. The least fixed
point extends the first approximation, so the two agree: a call outside the
base cases never completes a value. -/
theorem fixed_first_closed (p : Recursion.Program α β β) (f : (α → Option β) → Option (α → Option β))
    (h : ∀ g, f g = some (fun x => p.eval g x)) (d : Predicate α)
    (hd : ∀ g x, Value.Defined (p.eval g x) ↔ d.eval {y | Value.Defined (g y)} x)
    (c : α → Option Bool)
    (first : ∀ x, c x = some true ↔ d.eval {y | (some false : Option Bool) = some true} x)
    (closed : ∀ x, d.eval {y | c y = some true} x → c x = some true) :
    Recursion.fixedValue (some f) = f (fun _ => none) := by
  classical
  have empty : {y : α | Value.Defined ((fun _ : α => (none : Option β)) y)} =
      {y | (some false : Option Bool) = some true} :=
    Set.ext (fun y => by simp [Value.Defined])
  have defined (x : α) : Value.Defined (p.eval (fun _ => none) x) ↔ c x = some true := by
    rw [hd, empty]
    exact (first x).symm
  have hb : (⊥ : Part β).toOption = none := @Part.none_toOption β (Classical.propDecidable _)
  have grow (x : α) (v : β) (hv : p.eval (fun _ => none) x = some v) :
      FixedPoint.value p.functional x = some v := by
    apply (FixedPoint.value_eq_some_iff p.functional x v).mpr
    refine ⟨1, ?_⟩
    have e : (p.functional ⊥ x).toOption = p.eval (fun _ => none) x := by
      simpa only [Recursion.Program.functional, OmegaCompletePartialOrder.ContinuousHom.flip_apply,
        Pi.bot_apply, hb] using
        p.toOption_continuous x ⊥
    rw [hv] at e
    exact Part.toOption_eq_some_iff.mp e
  have inside : {x | Value.Defined (FixedPoint.value p.functional x)} ⊆ {y | c y = some true} := by
    rw [least_domain p d hd]
    exact d.hom.lfp_le closed
  rw [Recursion.fixed_program p f h, h]
  apply congrArg some
  funext x
  cases hv : FixedPoint.value p.functional x with
  | none =>
    cases hf : p.eval (fun _ => none) x with
    | none => rfl
    | some w =>
      rw [grow x w hf] at hv
      cases hv
  | some v =>
    obtain ⟨w, hw⟩ := (defined x).mpr (inside ⟨v, hv⟩)
    rw [grow x w hw] at hv
    rw [hw, hv]

theorem excludes_test {p q : Option Bool} {a b : Prop} (hp : Test p a) (hq : Test q b) :
    Test (Value.and p (Value.not q)) (a ∧ ¬b) := by
  obtain ⟨u, rfl⟩ := hp.2
  obtain ⟨v, rfl⟩ := hq.2
  cases u <;> cases v <;> simp_all [Test, Value.and, Value.not, Value.Defined]

theorem rank_false {b : Option Bool} {p : Prop} (h : Test b p) (hr : Value.Refines b (some false)) : ¬p := by
  intro hp
  have e := hr.eq_of_defined h.2
  have t := h.1.mpr hp
  rw [e] at t
  cases t

/-- A candidate set that one more round of the domain predicate cannot leave
contains the domain of the recursion. A call whose argument the candidate
rejects is undefined: from there the recursion can only unfold forever. -/
theorem app_outside (p : Recursion.Program α β β) (d : Predicate α) (f : Option (α → Option β))
    (hf : f = some (FixedPoint.value p.functional))
    (hd : ∀ g x, Value.Defined (p.eval g x) ↔ d.eval {y | Value.Defined (g y)} x)
    (c : α → Option Bool) (hu : ∀ x, d.eval {y | c y = some true} x → c x = some true)
    (a : Option α) (x : α) (ha : a = some x) (hc : c x = some false) :
    f.bind (fun g => a.bind g) = none := by
  subst hf ha
  have hl : d.least ⊆ {y | c y = some true} := d.hom.lfp_le hu
  rw [← least_domain p d hd] at hl
  change FixedPoint.value p.functional x = none
  cases hv : FixedPoint.value p.functional x with
  | none => rfl
  | some v =>
    have hx : c x = some true := hl (show Value.Defined (FixedPoint.value p.functional x) from ⟨v, hv⟩)
    rw [hx] at hc
    cases hc

/-- One more application of the recursive body stays below the least fixed
point: the body is monotone, and the least fixed point is its own image. -/
theorem below_step (p : Recursion.Program α β β) (g : α → Option β)
    (below : ∀ x v, g x = some v → FixedPoint.value p.functional x = some v) :
    ∀ x v, p.eval g x = some v → FixedPoint.value p.functional x = some v := by
  classical
  intro x v hv
  have hG : (fun y => Part.ofOption (g y)) ≤ FixedPoint.least p.functional := by
    intro y w hw
    have hy : g y = some w := Part.mem_ofOption.mp hw
    have e := below y w hy
    unfold FixedPoint.value at e
    exact Part.toOption_eq_some_iff.mp e
  have step : p.functional (fun y => Part.ofOption (g y)) ≤ FixedPoint.least p.functional :=
    (p.functional.monotone hG).trans (FixedPoint.unfold p.functional).le
  have e : (p.functional (fun y => Part.ofOption (g y)) x).toOption = p.eval g x := by
    have c := p.toOption_continuous x (fun y => Part.ofOption (g y))
    simp only [Recursion.toOption_ofOption] at c
    simpa only [Recursion.Program.functional, OmegaCompletePartialOrder.ContinuousHom.flip_apply] using c
  rw [hv] at e
  have hl : v ∈ FixedPoint.least p.functional x := step x v (Part.toOption_eq_some_iff.mp e)
  unfold FixedPoint.value
  exact Part.toOption_eq_some_iff.mpr hl

/-- A function below the least fixed point whose domain one more round of
the domain predicate cannot extend is the least fixed point itself. -/
theorem fixed_below_closed (p : Recursion.Program α β β) (f : (α → Option β) → Option (α → Option β))
    (h : ∀ g, f g = some (fun x => p.eval g x)) (d : Predicate α)
    (hd : ∀ g x, Value.Defined (p.eval g x) ↔ d.eval {y | Value.Defined (g y)} x)
    (g : α → Option β) (below : ∀ x v, g x = some v → FixedPoint.value p.functional x = some v)
    (closed : ∀ x, d.eval {y | Value.Defined (g y)} x → Value.Defined (g x)) :
    Recursion.fixedValue (some f) = some g := by
  have inside : {x | Value.Defined (FixedPoint.value p.functional x)} ⊆ {y | Value.Defined (g y)} := by
    rw [least_domain p d hd]
    exact d.hom.lfp_le closed
  rw [Recursion.fixed_program p f h]
  apply congrArg some
  funext x
  cases hv : FixedPoint.value p.functional x with
  | none =>
    cases hg : g x with
    | none => rfl
    | some w =>
      rw [below x w hg] at hv
      cases hv
  | some v =>
    obtain ⟨w, hw⟩ := inside (show Value.Defined (FixedPoint.value p.functional x) from ⟨v, hv⟩)
    rw [below x w hw] at hv
    rw [hw, hv]

end QSym.SetFixed
