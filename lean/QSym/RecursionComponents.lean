import QSym.Recursion
import QSym.Tensor

/-! A recursion on tuples whose components read each other in one direction
only, component by component: each component, or group of components that read
each other, solves the rows of a recursion on it alone, with the components
that it reads besides as they are known. The value of a recursion is below
every solution of its rows, so where that value is there everywhere it is the
component. -/

namespace QSym.Recursion
variable {α β γ δ : Type}

/-- The value of a recursion is below every solution of its rows. -/
theorem value_below (p : Program α β β) {h : α → Option β} (hs : ∀ x, h x = p.eval h x) :
    ∀ x v, FixedPoint.value p.functional x = some v → h x = some v := by
  classical
  have e (x : α) : (p.functional (fun y => Part.ofOption (h y)) x).toOption = h x := by
    have c := p.toOption_continuous x (fun y => Part.ofOption (h y))
    simp only [toOption_ofOption] at c
    rw [← hs] at c
    simpa only [Program.functional, OmegaCompletePartialOrder.ContinuousHom.flip_apply] using c
  have le : FixedPoint.least p.functional ≤ fun y => Part.ofOption (h y) :=
    FixedPoint.least_le p.functional (fun x v hv => by
      have hx := e x
      rw [Part.toOption_eq_some_iff.mpr hv] at hx
      exact Part.mem_ofOption.mpr hx.symm)
  intro x v hv
  unfold FixedPoint.value at hv
  exact Part.mem_ofOption.mp (le x v (Part.toOption_eq_some_iff.mp hv))

/-- Where the value of a recursion is there everywhere, it is every solution
of its rows. -/
theorem value_known (p : Program α β β) {t : Option (α → Option β)} {s h : α → Option β}
    (hv : t = some (FixedPoint.value p.functional)) (hs : t = some s) (ht : ∀ x, Value.Defined (s x))
    (hp : ∀ x, h x = p.eval h x) : t = some h := by
  have e : FixedPoint.value p.functional = s := Option.some.inj (hv.symm.trans hs)
  rw [hs]
  refine congrArg some (funext fun x => ?_)
  obtain ⟨v, hx⟩ := ht x
  rw [hx]
  exact (value_below p hp x v (by rw [e, hx])).symm

theorem total_of_domain {f : α → Option β} {s : Set α} (h : Binding.inputDomain (some f) = some s) (hs : ∀ x, x ∈ s) :
    ∀ x, Value.Defined (f x) := fun x => by
  have e : {x | ((some f).bind (fun g => g x)).isSome} = s := Option.some.inj h
  have hx : x ∈ {x | ((some f).bind (fun g => g x)).isSome} := by rw [e]; exact hs x
  exact Option.isSome_iff_exists.mp hx

theorem defined_everywhere {C : α → Option β}
    (h : (some fun x => Binding.definedValue (C x) : Option (α → Option Bool)) = some fun _ => some true) :
    ∀ x, Value.Defined (C x) := fun x => by
  have hx : Binding.definedValue (C x) = some true := congrFun (Option.some.inj h) x
  exact Option.isSome_iff_exists.mp (Option.some.inj hx)

/-- The rows of a component of a choice between tuples: a choice between
those of the component. -/
theorem component_choice {q : Option β → Option γ} (hq : q none = none) {t t' : Option Bool} (ht : t = t')
    {a b : Option β} {a' b' : Option γ} (ha : Value.Defined a → q a = a') (hb : Value.Defined b → q b = b')
    (h : Value.Defined (Binding.conditionalValue t a b)) :
    q (Binding.conditionalValue t a b) = Binding.conditionalValue t' a' b' := by
  subst ht
  cases t with
  | none => exact hq
  | some t =>
    cases t
    · exact hb h
    · exact ha h

/-- A choice between Booleans as a formula. -/
theorem choice_formula (p x y : Option Bool) :
    Binding.conditionalValue p x y = Value.or (Value.and p x) (Value.and (Value.not p) y) := by
  cases p with
  | none => simp [Binding.conditionalValue, Value.or, Value.and, Value.not]
  | some b => cases b <;> cases x with
    | none => simp [Binding.conditionalValue, Value.or, Value.and, Value.not]
    | some c => cases c <;> simp [Binding.conditionalValue, Value.or, Value.and, Value.not]

theorem component_first {x r : Option β} {y : Option γ} (hx : x = r) (h : Value.Defined (Tensor.pairValue x y)) :
    (Tensor.pairValue x y).map Prod.fst = r := by
  subst hx
  obtain ⟨v, hv⟩ := h
  cases x <;> cases y <;> simp [Tensor.pairValue] at hv ⊢

theorem component_rest {q : Option γ → Option δ} {x : Option β} {y : Option γ} {r : Option δ}
    (hy : Value.Defined y → q y = r) (h : Value.Defined (Tensor.pairValue x y)) :
    q ((Tensor.pairValue x y).map Prod.snd) = r := by
  obtain ⟨v, hv⟩ := h
  cases x with
  | none => simp [Tensor.pairValue] at hv
  | some x =>
    cases y with
    | none => simp [Tensor.pairValue] at hv
    | some y => exact hy ⟨y, rfl⟩

theorem component_head {n : ℕ} {x r : Option β} {y : Option (Fin n → β)} (hx : x = r)
    (h : Value.Defined (Tensor.consValue x y)) : Tensor.getValue (Tensor.consValue x y) (some 0) = r := by
  subst hx
  obtain ⟨v, hv⟩ := h
  rw [Tensor.get_cons_zero]
  cases x <;> cases y <;> simp [Tensor.consValue] at hv ⊢

theorem component_tail {n k : ℕ} {x : Option β} {y : Option (Fin n → β)} {r : Option β}
    (hy : Value.Defined y → Tensor.getValue y (some k) = r) (h : Value.Defined (Tensor.consValue x y)) :
    Tensor.getValue (Tensor.consValue x y) (some (k+1)) = r := by
  obtain ⟨v, hv⟩ := h
  rw [Tensor.get_cons_succ]
  cases x with
  | none => simp [Tensor.consValue] at hv
  | some x =>
    cases y with
    | none => simp [Tensor.consValue] at hv
    | some y => exact hy ⟨y, rfl⟩

/-- A component of a call is the call of the component. -/
theorem read_component {q : Option β → Option γ} (hq : q none = none) (F : α → Option β) (a : Option α) :
    q (a.bind F) = a.bind (fun x => q (F x)) := by
  cases a with
  | none => exact hq
  | some a => rfl

/-- A component of a group of them, read in the group. -/
theorem group_component {q : Option β → Option γ} {c : Option β → Option δ} {d : Option γ → Option δ}
    (hq : q none = none) (hc : c none = none) (hd : d none = none) (h : ∀ v, d (q (some v)) = c (some v)) (x : Option β) :
    d (q x) = c x := by
  cases x with
  | none => rw [hq, hc, hd]
  | some v => exact h v

theorem read_group {q : Option β → Option γ} {c : Option β → Option δ} {d : Option γ → Option δ}
    (hq : q none = none) (hc : c none = none) (hd : d none = none) (h : ∀ v, d (q (some v)) = c (some v))
    (F : α → Option β) (a : Option α) : c (a.bind F) = d (a.bind (fun x => q (F x))) := by
  cases a with
  | none => exact hc.trans hd.symm
  | some a => exact (group_component hq hc hd h (F a)).symm

/-- A pair of a component and of the others put together again. -/
theorem pair_again {x : Option (β × γ)} {y : Option γ} (hy : y = x.map Prod.snd) :
    Tensor.pairValue (x.map Prod.fst) y = x := by
  subst hy; exact Tensor.pair_eta x

end QSym.Recursion
