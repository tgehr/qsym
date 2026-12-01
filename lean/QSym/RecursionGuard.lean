import QSym.Binding

namespace QSym.Recursion
open OmegaCompletePartialOrder
attribute [local instance] Classical.propDecidable

variable {α β γ δ ε : Type}

/-- At an input satisfying `P`, the program consults the recursive function
only at inputs satisfying `P`. -/
def Program.Local (P : α → Prop) (p : Program α β γ) : Prop :=
  ∀ g k x, P x → (∀ y, P y → g y = k y) → p.eval g x = p.eval k x

theorem Program.Local.constant {P : α → Prop} {v : α → Option γ} :
    (Program.constant (β := β) v).Local P :=
  fun _ _ _ _ _ => rfl

theorem Program.Local.call {P : α → Prop} {a : Program α β α} (ha : a.Local P)
    (hin : ∀ g x y, P x → a.eval g x = some y → P y) : (Program.call a).Local P := by
  intro g k x hx hk
  change (a.eval g x).bind g = (a.eval k x).bind k
  rw [← ha g k x hx hk]
  cases h : a.eval g x with
  | none => rfl
  | some y => exact hk y (hin g x y hx h)

theorem Program.Local.unary {P : α → Prop} {op : Option γ → Option δ} {strict} {a : Program α β γ}
    (ha : a.Local P) : (Program.unary op strict a).Local P :=
  fun g k x hx hk => congrArg op (ha g k x hx hk)

theorem Program.Local.binary {P : α → Prop} {op : Option γ → Option δ → Option ε} {left right}
    {a : Program α β γ} {b : Program α β δ} (ha : a.Local P) (hb : b.Local P) :
    (Program.binary op left right a b).Local P :=
  fun g k x hx hk => congrArg₂ op (ha g k x hx hk) (hb g k x hx hk)

theorem Program.Local.branch {P : α → Prop} {p : Program α β Bool} {a b : Program α β γ}
    (hp : p.Local P) (ha : a.Local P) (hb : b.Local P) : (Program.branch p a b).Local P := by
  intro g k x hx hk
  simp only [Program.eval, hp g k x hx hk, ha g k x hx hk, hb g k x hx hk]

/-- A countdown below a strict bound stays below it. -/
theorem lt_sub_local (c k : Option ℕ) (x y : ℕ) (hx : Functions.ltN.apply (some x) c = some true)
    (hy : Functions.subN.apply (some x) k = some y) :
    Functions.ltN.apply (some y) c = some true := by
  cases c <;> cases k <;> simp [Function2.apply, Functions.ltN, Functions.subN] at hx hy ⊢
  omega

theorem le_sub_local (c k : Option ℕ) (x y : ℕ) (hx : Functions.leN.apply (some x) c = some true)
    (hy : Functions.subN.apply (some x) k = some y) :
    Functions.leN.apply (some y) c = some true := by
  cases c <;> cases k <;> simp [Function2.apply, Functions.leN, Functions.subN] at hx hy ⊢
  omega

private theorem functional_apply (p : Program α β β) (h : α → Part β) (x : α) :
    p.functional h x = Part.ofOption (p.eval (fun y => (h y).toOption) x) := by
  change p.continuous x h = _
  rw [← p.toOption_continuous x h, Part.of_toOption]

private theorem fixed_guard_branch (t : α → Option Bool) (b q : Program α β β)
    (hq : ∀ g x, q.eval g x = b.eval g x)
    (hl : b.Local (fun x => t x = some true)) (x : α) :
    FixedPoint.value (Program.branch (.constant t) b (.constant (fun _ => none))).functional x =
      Binding.guardValue (t x) (FixedPoint.value q.functional x) := by
  classical
  let p : Program α β β := .branch (.constant t) b (.constant (fun _ => none))
  let F := p.functional
  let G := q.functional
  let T : α → Prop := fun x => t x = some true
  let P := FixedPoint.least F
  let Q := FixedPoint.least G
  -- The guarded functional is the unguarded one under the guard.
  have hF : ∀ h y, F h y = if T y then G h y else Part.none := by
    intro h y
    change p.functional h y = _
    rw [functional_apply]
    change _ = if T y then q.functional h y else Part.none
    rw [functional_apply, hq]
    change Part.ofOption ((t y).bind (fun c => if c then b.eval _ y else none)) = _
    by_cases hy : t y = some true
    · simp [T, hy]
    · have : (t y).bind (fun c => if c then b.eval (fun z => (h z).toOption) y else none) = none := by
        cases ht : t y with
        | none => rfl
        | some c => cases c <;> simp_all
      simp [T, hy, this]
  -- The unguarded functional only reads its argument under the guard.
  have hG : ∀ h k y, T y → (∀ z, T z → h z = k z) → G h y = G k y := by
    intro h k y hy hk
    change q.functional h y = q.functional k y
    rw [functional_apply, functional_apply, hq, hq]
    congr 1
    exact hl _ _ y hy (fun z hz => by rw [hk z hz])
  -- The least fixed point is at most the unguarded one under the guard.
  let H : α → Part β := fun y => if T y then Q y else Part.none
  have hPH : P ≤ H := by
    apply FixedPoint.least_le
    intro y
    rw [hF]
    by_cases hy : T y
    · simp only [hy, if_true, H]
      rw [hG H Q y hy (fun z hz => by simp [H, hz])]
      exact le_of_eq (congrFun (FixedPoint.unfold G) y)
    · simp only [hy, if_false, H]; exact le_rfl
  -- The unguarded least fixed point is at most the guarded one under the guard.
  let K : α → Part β := fun y => if T y then P y else Q y
  have hKQ : K ≤ Q := by
    intro y
    by_cases hy : T y
    · have := hPH y
      simp only [H, hy, if_true] at this
      simpa [K, hy] using this
    · simp [K, hy]
  have hQK : Q ≤ K := by
    apply FixedPoint.least_le
    intro y
    by_cases hy : T y
    · simp only [K, hy, if_true]
      rw [hG K P y hy (fun z hz => by simp [K, hz])]
      have hp := congrFun (FixedPoint.unfold F) y
      rw [hF] at hp
      simp only [hy, if_true] at hp
      exact le_of_eq hp
    · simp only [K, hy, if_false]
      exact (G.monotone hKQ y).trans (le_of_eq (congrFun (FixedPoint.unfold G) y))
  have hval : P x = if T x then Q x else Part.none := by
    by_cases hx : T x
    · simp only [hx, if_true]
      apply le_antisymm
      · have := hPH x; simpa [H, hx] using this
      · have := hQK x; simpa [K, hx] using this
    · simp only [hx, if_false]
      have := hPH x
      simp only [H, hx, if_false] at this
      exact le_antisymm this bot_le
  change (P x).toOption = _
  rw [hval]
  unfold Binding.guardValue
  by_cases hx : T x
  · simp only [hx, if_true]
    have : (t x == some true) = true := by simp [T] at hx; simp [hx]
    simp [this]
    rfl
  · simp only [hx, if_false]
    have : (t x == some true) = false := by simp [T] at hx; simp [hx]
    simp [this]

/-- A recursion under a guard that its calls preserve is the recursion without
the guard, read under the guard. -/
theorem fixed_guard (p : Program α β β) (t : α → Option Bool) (b q : Program α β β)
    (hp : p = .branch (.constant t) b (.constant (fun _ => none)))
    (hq : ∀ g x, q.eval g x = b.eval g x)
    (hl : b.Local (fun x => t x = some true)) (x : α) :
    FixedPoint.value p.functional x = Binding.guardValue (t x) (FixedPoint.value q.functional x) := by
  subst hp
  exact fixed_guard_branch t b q hq hl x

end QSym.Recursion
